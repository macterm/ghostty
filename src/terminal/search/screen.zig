const std = @import("std");
const assert = @import("../../quirks.zig").inlineAssert;
const testing = std.testing;
const tripwire = @import("../../tripwire.zig");
const Allocator = std.mem.Allocator;
const point = @import("../point.zig");
const highlight = @import("../highlight.zig");
const size = @import("../size.zig");
const FlattenedHighlight = highlight.Flattened;
const TrackedHighlight = highlight.Tracked;
const PageList = @import("../PageList.zig");
const Pin = PageList.Pin;
const Screen = @import("../Screen.zig");
const Terminal = @import("../Terminal.zig");
const ActiveSearch = @import("active.zig").ActiveSearch;
const PageListSearch = @import("pagelist.zig").PageListSearch;
const SlidingWindow = @import("sliding_window.zig").SlidingWindow;

const log = std.log.scoped(.search_screen);

const reloadActive_tw = tripwire.module(enum {
    history_append_new,
    history_append_existing,
}, ScreenSearch.reloadActive);

/// Searches for a needle within a Screen, handling active area updates,
/// pages being pruned from the screen (e.g. scrollback limits), and more.
///
/// Unlike our lower-level searchers (like ActiveSearch and PageListSearch),
/// this will cache and store all search results so the caller can re-access
/// them as needed. This structure does this because it is intended to help
/// the caller handle the case where the Screen is changing while the user
/// is searching.
///
/// An inactive screen can continue to be searched in the background, and when
/// screen state changes, the renderer/caller can access the existing search
/// results without needing to re-search everything. This prevents a particularly
/// nasty UX where going to alt screen (e.g. neovim) and then back would
/// restart the full scrollback search.
pub const ScreenSearch = struct {
    /// The screen being searched.
    screen: *Screen,

    /// The active area search state
    active: ActiveSearch,

    /// The history (scrollback) search state. May be null if there is
    /// no history yet.
    history: ?HistorySearch,

    /// Current state of the search, a state machine.
    state: State,

    /// The currently selected match, if any. As the screen contents
    /// change or get pruned, the screen search will do its best to keep
    /// this accurate.
    selected: ?SelectedMatch = null,

    /// The results found so far. These are stored separately because history
    /// is mostly immutable once found, while active area results may
    /// change. This lets us easily reset the active area results for a
    /// re-search scenario.
    ///
    /// The memory of each history result belongs to its run in
    /// `history_runs`, so never deinit a history result by itself.
    history_results: std.ArrayList(FlattenedHighlight),
    history_runs: std.ArrayList(HistoryRun),
    active_results: std.ArrayList(FlattenedHighlight),

    /// The dimensions of the screen. When this changes we need to
    /// restart the whole search, currently.
    rows: size.CellCountInt,
    cols: size.CellCountInt,

    pub const SelectedMatch = struct {
        /// Index from the end of the match list (0 = most recent match)
        idx: usize,

        /// Tracked highlight so we can detect movement.
        highlight: TrackedHighlight,

        pub fn deinit(self: *SelectedMatch, screen: *Screen) void {
            self.highlight.deinit(screen);
        }
    };

    /// Consecutive history results that are valid or stale together. A run
    /// is either all the consecutive results on one page or one result that
    /// covers several pages.
    ///
    /// There can be millions of history results but there are only a few
    /// runs per page. Work done with the terminal lock held must be per run,
    /// not per result: this is why validation looks at one result of the
    /// run, and why a run frees all its results at once.
    const HistoryRun = struct {
        /// The number of results in the run.
        len: usize,

        /// Owns the memory of the results.
        arena: std.heap.ArenaAllocator.State,

        fn deinit(self: *HistoryRun, alloc: Allocator) void {
            self.arena.promote(alloc).deinit();
        }

        /// Append a clone of the result to the results and to the last run,
        /// or to a new run if the result isn't on the page of the last run.
        fn append(
            alloc: Allocator,
            results: *std.ArrayList(FlattenedHighlight),
            runs: *std.ArrayList(HistoryRun),
            hl: *const FlattenedHighlight,
        ) Allocator.Error!void {
            try results.ensureUnusedCapacity(alloc, 1);

            const extend = extend: {
                const prev = results.getLastOrNull() orelse break :extend false;
                if (prev.chunks.len != 1 or hl.chunks.len != 1) break :extend false;
                const a = prev.chunks.get(0);
                const b = hl.chunks.get(0);
                break :extend a.node == b.node and a.serial == b.serial;
            };
            if (!extend) try runs.append(alloc, .{ .len = 0, .arena = .init });
            const run = &runs.items[runs.items.len - 1];
            errdefer if (!extend) {
                run.deinit(alloc);
                _ = runs.pop();
            };

            var arena = run.arena.promote(alloc);
            defer run.arena = arena.state;
            results.appendAssumeCapacity(try hl.clone(arena.allocator()));
            run.len += 1;
        }
    };

    /// Validates page references against the live page list. This is cheap
    /// for a sequence of references that goes from newer to older pages, as
    /// the history results do: the sequence costs one pass over the pages.
    /// Any other order is still correct, but costs a full scan.
    const NodeValidator = struct {
        pages: *const PageList,

        /// Where the next scan starts, and the screen row of its first row.
        node: ?*PageList.List.Node,
        top: usize,

        fn init(pages: *const PageList) NodeValidator {
            const last = pages.pages.last;
            return .{
                .pages = pages,
                .node = last,
                .top = pages.total_rows - if (last) |node| node.rows() else 0,
            };
        }

        /// True if every page of the highlight is live and unchanged.
        fn highlightIsValid(
            self: *NodeValidator,
            hl: *const FlattenedHighlight,
        ) bool {
            return self.highlightTop(hl) != null;
        }

        /// The screen row of the first row of the page that the highlight
        /// starts on. Null if a page of the highlight is gone or changed.
        fn highlightTop(
            self: *NodeValidator,
            hl: *const FlattenedHighlight,
        ) ?usize {
            const chunks = hl.chunks.slice();
            const nodes = chunks.items(.node);
            const serials = chunks.items(.serial);

            // Chunks are ordered oldest to newest.
            var i = nodes.len - 1;
            if (!self.seek(nodes[i], serials[i])) return null;

            // The next result can start on an older page and still end on the
            // newest page of this one, so only a copy goes to the older pages.
            var older = self.*;
            while (i > 0) {
                i -= 1;
                if (!older.seek(nodes[i], serials[i])) return null;
            }

            return older.top;
        }

        /// Go to the page. False if it is gone or changed.
        fn seek(
            self: *NodeValidator,
            target: *PageList.List.Node,
            serial: u64,
        ) bool {
            if (serial < self.pages.page_serial_epoch) return false;
            return self.seekOlder(target, serial) orelse {
                // The page is newer than the last one, or it is gone.
                var all: NodeValidator = .init(self.pages);
                if (!(all.seekOlder(target, serial) orelse false)) return false;
                self.* = all;
                return true;
            };
        }

        /// Seek from the current page to older pages. Null if the page is
        /// not there.
        fn seekOlder(
            self: *NodeValidator,
            target: *PageList.List.Node,
            serial: u64,
        ) ?bool {
            var top = self.top;
            var it = self.node;
            while (it) |node| {
                if (node == target) {
                    if (node.serial != serial) return false;
                    self.node = node;
                    self.top = top;
                    return true;
                }
                it = node.prev;
                if (it) |prev| top -= prev.rows();
            }

            return null;
        }
    };

    /// The rows of the matches, for the marks on a scrollbar. Row 0 is the
    /// oldest row, and the rows count as in `PageList.scrollbar`.
    pub const MatchRows = struct {
        /// The number of rows written.
        len: usize,

        /// The number of rows that the scrollbar covers.
        total: usize,

        /// The row where the selected match starts.
        selected: ?usize,
    };

    /// Get the rows where matches start, in ascending order. If `out` has
    /// less space than the scrollbar has rows, the rows are split into
    /// `out.len` steps of the same size, and each step with a match gives
    /// the row of its newest match.
    ///
    /// This looks at each active match but not at each history match: the
    /// cost depends on the number of pages and on `out.len`. A match on a page that is gone or
    /// changed since the last feed is left out.
    ///
    /// The caller must hold the necessary locks to access the screen state,
    /// and nothing may change this search during the call.
    pub fn matchRows(self: *const ScreenSearch, out: []u64) MatchRows {
        const pages = &self.screen.pages;
        const total = if (pages.limits.bytes.explicit == 0)
            pages.rows
        else
            pages.total_rows;

        var marks: MatchMarks = .init(
            out[0..@min(out.len, total)],
            total,
            pages.total_rows - total,
        );
        var validator: NodeValidator = .init(pages);

        // Look at each active result: they are all on the few pages of the
        // active area, and the ones of one page aren't always together.
        for (self.active_results.items) |*hl| {
            const top = validator.highlightTop(hl) orelse continue;
            marks.add(top, hl[0..1]);
        }

        var i: usize = 0;
        for (self.history_runs.items) |run| {
            const results = self.history_results.items[i..][0..run.len];
            i += run.len;
            const top = validator.highlightTop(&results[0]) orelse continue;
            marks.add(top, results);
        }

        return .{
            .len = marks.finish(),
            .total = total,
            .selected = selected: {
                const m = self.selected orelse break :selected null;
                const pin = m.highlight.start;
                if (pin.garbage) break :selected null;
                const pt = pages.pointFromPin(.screen, pin.*) orelse
                    break :selected null;
                break :selected std.math.sub(
                    usize,
                    pt.screen.y,
                    marks.hidden,
                ) catch null;
            },
        };
    }

    /// Collects the rows for `matchRows`: the newest row of each step.
    const MatchMarks = struct {
        /// One item per step.
        steps: []u64,
        total: usize,

        /// The rows before the first row of the scrollbar.
        hidden: usize,

        const none = std.math.maxInt(u64);

        fn init(steps: []u64, total: usize, hidden: usize) MatchMarks {
            @memset(steps, none);
            return .{ .steps = steps, .total = total, .hidden = hidden };
        }

        /// Add results that start on the same page, newest first. `top` is
        /// the screen row of the first row of the page.
        fn add(
            self: *MatchMarks,
            top: usize,
            results: []const FlattenedHighlight,
        ) void {
            if (self.steps.len == 0) return;

            var rest = results;
            while (rest.len > 0) {
                const row = std.math.sub(
                    usize,
                    top + startRow(rest[0]),
                    self.hidden,
                ) catch return;
                const step = row * self.steps.len / self.total;
                const mark = &self.steps[step];
                if (mark.* == none or mark.* < row) mark.* = row;

                // Skip the other results of this step. A page can have
                // thousands of them, so this is a binary search.
                const first = self.hidden + (std.math.divCeil(
                    usize,
                    step * self.total,
                    self.steps.len,
                ) catch unreachable);
                if (first <= top) return;
                rest = rest[std.sort.partitionPoint(
                    FlattenedHighlight,
                    rest,
                    first - top,
                    isAtOrAfter,
                )..];
            }
        }

        /// Move the rows to the start of the steps. Returns their number.
        fn finish(self: *MatchMarks) usize {
            var len: usize = 0;
            for (self.steps) |row| {
                if (row == none) continue;
                self.steps[len] = row;
                len += 1;
            }
            return len;
        }

        fn startRow(hl: FlattenedHighlight) usize {
            return hl.chunks.items(.start)[0];
        }

        fn isAtOrAfter(page_row: usize, hl: FlattenedHighlight) bool {
            return startRow(hl) >= page_row;
        }
    };

    /// History search state.
    const HistorySearch = struct {
        /// The actual searcher state.
        searcher: PageListSearch,

        /// The pin for the first node that this searcher is searching from.
        /// We use this when the active area changes to find the diff between
        /// the top of the new active area and the previous start point
        /// to determine if we need to search more history.
        start_pin: *Pin,

        pub fn deinit(self: *HistorySearch, screen: *Screen) void {
            self.searcher.deinit();
            screen.pages.untrackPin(self.start_pin);
        }
    };

    /// Search state machine
    const State = enum {
        /// Currently searching the active area
        active,

        /// Currently searching the history area
        history,

        /// History search is waiting for more data to be fed before
        /// it can progress.
        history_feed,

        /// Search is complete given the current terminal state.
        complete,

        pub fn isComplete(self: State) bool {
            return switch (self) {
                .complete => true,
                else => false,
            };
        }

        pub fn needsFeed(self: State) bool {
            return switch (self) {
                .history_feed => true,

                // Not obvious but complete search states will prune
                // stale history results on feed, and pick up pages
                // prepended below the searched frontier since the last
                // feed (incremental snapshot history restore).
                .complete => true,

                else => false,
            };
        }
    };

    // Initialize a screen search for the given screen and needle.
    pub fn init(
        alloc: Allocator,
        screen: *Screen,
        needle_unowned: []const u8,
    ) Allocator.Error!ScreenSearch {
        var result: ScreenSearch = .{
            .screen = screen,
            .rows = screen.pages.rows,
            .cols = screen.pages.cols,
            .active = try .init(alloc, needle_unowned),
            .history = null,
            .state = .active,
            .active_results = .empty,
            .history_results = .empty,
            .history_runs = .empty,
        };
        errdefer result.deinit();

        // Update our initial active area state
        try result.reloadActive();

        return result;
    }

    pub fn deinit(self: *ScreenSearch) void {
        self.deinitInternal(true);
    }

    /// Release owned search state after the underlying Screen has already
    /// been destroyed. Tracked pins belonged to that Screen's PageList pool
    /// and were freed with it, so only independently owned memory is freed.
    pub fn deinitScreenInvalid(self: *ScreenSearch) void {
        self.deinitInternal(false);
    }

    fn deinitInternal(self: *ScreenSearch, screen_valid: bool) void {
        const alloc = self.allocator();
        self.active.deinit();
        if (self.history) |*h| {
            if (screen_valid) {
                h.deinit(self.screen);
            } else {
                h.searcher.deinitListInvalid();
            }
        }
        if (screen_valid) {
            if (self.selected) |*m| m.deinit(self.screen);
        }
        for (self.active_results.items) |*hl| hl.deinit(alloc);
        self.active_results.deinit(alloc);
        self.clearHistoryResults();
        self.history_results.deinit(alloc);
        self.history_runs.deinit(alloc);
    }

    /// Free all history results. This keeps the capacity of the lists.
    fn clearHistoryResults(self: *ScreenSearch) void {
        const alloc = self.allocator();
        for (self.history_runs.items) |*run| run.deinit(alloc);
        self.history_runs.clearRetainingCapacity();
        self.history_results.clearRetainingCapacity();
    }

    fn allocator(self: *ScreenSearch) Allocator {
        return self.active.window.alloc;
    }

    /// The needle that this search is using.
    pub fn needle(self: *const ScreenSearch) []const u8 {
        assert(self.active.window.direction == .forward);
        return self.active.window.needle;
    }

    /// Returns the total number of matches found so far.
    pub fn matchesLen(self: *const ScreenSearch) usize {
        return self.active_results.items.len + self.history_results.items.len;
    }

    /// Reinitialize cached search state after a screen resize. Reflow can
    /// replace every PageList node, so even flattened highlights that weren't
    /// selected contain invalid node pointers once either dimension changes.
    ///
    /// Returns true when the reset occurred. The replacement search has
    /// already loaded its active area through `init` in that case.
    fn resetIfDimensionsChanged(self: *ScreenSearch) Allocator.Error!bool {
        if (self.screen.pages.rows == self.rows and
            self.screen.pages.cols == self.cols)
        {
            return false;
        }

        const new: ScreenSearch = try .init(
            self.allocator(),
            self.screen,
            self.needle(),
        );

        self.deinit();
        self.* = new;

        assert(self.screen.pages.rows == self.rows);
        assert(self.screen.pages.cols == self.cols);
        return true;
    }

    /// Returns all matches as an owned slice (caller must free).
    /// The matches are ordered from most recent to oldest (e.g. bottom
    /// of the screen to top of the screen).
    pub fn matches(
        self: *ScreenSearch,
        alloc: Allocator,
    ) Allocator.Error![]FlattenedHighlight {
        const active_results = self.active_results.items;
        const history_results = self.history_results.items;
        const results = try alloc.alloc(
            FlattenedHighlight,
            active_results.len + history_results.len,
        );
        errdefer alloc.free(results);

        // Active does a forward search, so we add the active results then
        // reverse them. There are usually not many active results so this
        // is fast enough compared to adding them in reverse order.
        assert(self.active.window.direction == .forward);
        @memcpy(
            results[0..active_results.len],
            active_results,
        );
        std.mem.reverse(FlattenedHighlight, results[0..active_results.len]);

        // History does a backward search, so we can just append them
        // after.
        @memcpy(
            results[active_results.len..],
            history_results,
        );

        return results;
    }

    /// Search the full screen state. This will block until the search
    /// is complete. For performance, it is recommended to use `tick` and
    /// `feed` to incrementally make progress on the search instead.
    pub fn searchAll(self: *ScreenSearch) Allocator.Error!void {
        while (true) {
            self.tick() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.FeedRequired => try self.feed(),
                error.SearchComplete => return,
            };
        }
    }

    pub const TickError = Allocator.Error || error{
        FeedRequired,
        SearchComplete,
    };

    /// Make incremental progress on the search without accessing any
    /// screen state (so no lock is required).
    ///
    /// This will return error.FeedRequired if the search cannot make progress
    /// without being fed more data. In this case, the caller should call
    /// the `feed` function to provide more data to the searcher.
    ///
    /// This will return error.SearchComplete if the search is fully complete.
    /// This is to signal to the caller that it can move to a more efficient
    /// sleep/wait state until there is more work to do (e.g. new data to feed).
    pub fn tick(self: *ScreenSearch) TickError!void {
        switch (self.state) {
            .active => try self.tickActive(),
            .history => try self.tickHistory(),
            .history_feed => return error.FeedRequired,
            .complete => return error.SearchComplete,
        }
    }

    /// Feed more data to the searcher so it can continue searching. This
    /// accesses the screen state, so the caller must hold the necessary locks.
    ///
    /// Feed on a complete screen search will perform some cleanup of
    /// potentially stale history results (pruned) and reclaim some memory.
    ///
    /// If pages were prepended to the PageList since the search completed
    /// (incremental snapshot history restore), the feed picks them up and
    /// the search resumes, since "complete" only ever means caught up with
    /// the PageList as of the last feed.
    pub fn feed(self: *ScreenSearch) Allocator.Error!void {
        // Resize/reflow invalidates every flattened result, not just search
        // state that needs another history feed.
        _ = try self.resetIfDimensionsChanged();

        const history: *PageListSearch = if (self.history) |*h| &h.searcher else {
            // No history to feed, search is complete.
            self.state = .complete;
            return;
        };

        // Future: we may want to feed multiple pages at once here to
        // lower the frequency of lock acquisitions.
        if (!try history.feed()) {
            // No more data to feed, search is complete.
            self.state = .complete;

            // We use this opportunity to also clean up older history
            // results that may be gone due to scrollback pruning, though.
            self.pruneHistory();

            return;
        }

        // Depending on our state handle where feed goes
        switch (self.state) {
            // If we're searching active or history, then feeding doesn't
            // change the state.
            .active, .history => {},

            // Feed goes back to searching history.
            .history_feed => self.state = .history,

            // A complete search had exhausted the PageList as of its last
            // feed, but pages can still be prepended below that afterward
            // (incremental snapshot history restore). The history searcher's
            // tracked pin keeps its node identity through a prepend, so it
            // just discovered those older pages and loaded them. Resume
            // searching history.
            .complete => self.state = .history,
        }
    }

    /// Clear a selected history match if its flattened page coordinates are
    /// stale. reloadActive only inspects the selected history result, so this
    /// avoids validating every cached result on each active-area refresh.
    fn validateSelectedHistory(self: *ScreenSearch) void {
        const m = if (self.selected) |*m| m else return;
        const active_len = self.active_results.items.len;
        if (m.idx < active_len) return;

        const history_idx = m.idx - active_len;
        if (history_idx < self.history_results.items.len) {
            var validator: NodeValidator = .init(&self.screen.pages);
            if (validator.highlightIsValid(
                &self.history_results.items[history_idx],
            )) return;
        }

        m.deinit(self.screen);
        self.selected = null;
    }

    /// Remove the history results on pages that are gone or changed.
    ///
    /// The caller holds the terminal lock and this runs on every feed of a
    /// complete search, so the cost must depend on the number of pages and
    /// not on the number of results. Results only move if an older valid
    /// result follows a stale one.
    fn pruneHistory(self: *ScreenSearch) void {
        const alloc = self.allocator();
        const results = self.history_results.items;
        const runs = self.history_runs.items;

        // The history index of the selection before any removal.
        const selected: ?usize = if (self.selected) |m|
            std.math.sub(usize, m.idx, self.active_results.items.len) catch null
        else
            null;

        var validator: NodeValidator = .init(&self.screen.pages);
        var read: usize = 0;
        var write: usize = 0;
        var runs_len: usize = 0;
        for (runs) |*run| {
            const start = read;
            read += run.len;

            // The results of a run are on the same page, so one is enough.
            if (validator.highlightIsValid(&results[start])) {
                if (write != start) @memmove(
                    results[write..][0..run.len],
                    results[start..read],
                );
                write += run.len;
                runs[runs_len] = run.*;
                runs_len += 1;
                continue;
            }

            if (selected) |idx| {
                if (idx >= read) {
                    self.selected.?.idx -= run.len;
                } else if (idx >= start) {
                    self.selected.?.deinit(self.screen);
                    self.selected = null;
                }
            }

            run.deinit(alloc);
        }
        assert(read == results.len);

        self.history_runs.shrinkRetainingCapacity(runs_len);
        if (write == 0) {
            // Usually a reset or a cleared scrollback.
            self.history_results.clearAndFree(alloc);
        } else {
            self.history_results.shrinkRetainingCapacity(write);
        }
    }

    fn tickActive(self: *ScreenSearch) Allocator.Error!void {
        // For the active area, we consume the entire search in one go
        // because the active area is generally small.
        const alloc = self.allocator();
        while (self.active.next()) |hl| {
            // If this fails, then we miss a result since `active.next()`
            // moves forward and prunes data. In the future, we may want
            // to have some more robust error handling but the only
            // scenario this would fail is OOM and we're probably in
            // deeper trouble at that point anyways.
            var hl_cloned = try hl.clone(alloc);
            errdefer hl_cloned.deinit(alloc);
            try self.active_results.append(alloc, hl_cloned);
        }

        // We've consumed the entire active area, move to history.
        self.state = .history;
    }

    fn tickHistory(self: *ScreenSearch) Allocator.Error!void {
        const history: *HistorySearch = if (self.history) |*h| h else {
            // No history to search, we're done.
            self.state = .complete;
            return;
        };

        // Try to consume all the loaded matches in one go, because
        // the search is generally fast for loaded data.
        const alloc = self.allocator();
        while (history.searcher.next()) |hl| {
            // Ignore selections that are found within the starting
            // node since those are covered by the active area search.
            if (hl.chunks.items(.node)[0] == history.start_pin.node) continue;

            // Same note as tickActive for error handling.
            try HistoryRun.append(
                alloc,
                &self.history_results,
                &self.history_runs,
                &hl,
            );

            // Since history only appends to our results in reverse order,
            // we don't need to update any selected match state. The index
            // and prior results are unaffected.
        }

        // We need to be fed more data.
        self.state = .history_feed;
    }

    /// Reload the active area because it has changed.
    ///
    /// Since it is very fast, this will also do the full active area
    /// search again, too. This avoids any complexity around the search
    /// state machine.
    ///
    /// The caller must hold the necessary locks to access the screen state.
    pub fn reloadActive(self: *ScreenSearch) Allocator.Error!void {
        // This check must precede all inspection of cached highlights and
        // searchers: column reflow may have freed every node they reference.
        if (try self.resetIfDimensionsChanged()) return;

        // reloadActive only inspects the selected history result, so validate
        // that result without scanning every cached match on this hot path.
        self.validateSelectedHistory();

        const tw = reloadActive_tw;

        // If our selection pin became garbage it means we scrolled off
        // the end. Clear our selection and on exit of this function,
        // try to select the last match.
        const select_prev: bool = select_prev: {
            const m = if (self.selected) |*m| m else break :select_prev false;
            if (!m.highlight.start.garbage and
                !m.highlight.end.garbage) break :select_prev false;

            m.deinit(self.screen);
            self.selected = null;
            break :select_prev true;
        };
        defer if (select_prev) {
            _ = self.select(.prev) catch |err| {
                log.info("reload failed to reset search selection err={}", .{err});
            };
        };

        const alloc = self.allocator();
        const list: *PageList = &self.screen.pages;
        if (try self.active.update(list)) |history_node| history: {
            // We need to account for any active area growth that would
            // cause new pages to move into our history. If there are new
            // pages then we need to re-search the pages and add it to
            // our history results.

            // If our screen has no scrollback then we have no history.
            if (self.screen.no_scrollback) {
                assert(self.history == null);
                break :history;
            }

            const history_: ?*HistorySearch = if (self.history) |*h| state: {
                // If our start pin became garbage, it means we pruned all
                // the way up through it, so we have no history anymore.
                // Reset our history state.
                if (h.start_pin.garbage) {
                    h.deinit(self.screen);
                    self.history = null;
                    self.clearHistoryResults();
                    break :state null;
                }

                break :state h;
            } else null;

            const history = history_ orelse {
                // No history search yet, but we now have history. So let's
                // initialize.

                var search: PageListSearch = try .init(
                    alloc,
                    self.needle(),
                    list,
                    history_node,
                );
                errdefer search.deinit();

                const pin = try list.trackPin(.{ .node = history_node });
                errdefer list.untrackPin(pin);

                self.history = .{
                    .searcher = search,
                    .start_pin = pin,
                };

                // We don't need to update any history since we had no history
                // before, so we can break out of the whole conditional.
                break :history;
            };

            if (history.start_pin.node == history_node) {
                // No change in the starting node, we're done.
                break :history;
            }

            // Do a forward search from our prior node to this one. We
            // collect all the results into a new list. We ASSUME that
            // reloadActive is being called frequently enough that there isn't
            // a massive amount of history to search here.
            var window: SlidingWindow = try .init(
                alloc,
                .forward,
                self.needle(),
            );
            defer window.deinit();
            while (true) {
                _ = try window.append(history.start_pin.node);
                if (history.start_pin.node == history_node) break;
                const next = history.start_pin.node.next orelse break;
                history.start_pin.node = next;
            }
            assert(history.start_pin.node == history_node);

            var results: std.ArrayList(FlattenedHighlight) = .empty;
            defer results.deinit(alloc);
            var runs: std.ArrayList(HistoryRun) = .empty;
            defer runs.deinit(alloc);
            errdefer for (runs.items) |*run| run.deinit(alloc);
            while (window.next()) |hl| {
                if (hl.chunks.items(.node)[0] == history_node) continue;
                try tw.check(.history_append_new);
                try HistoryRun.append(alloc, &results, &runs, &hl);
            }

            // If we have no matches then there is nothing to change
            // in our history (fast path)
            if (results.items.len == 0) break :history;

            // The number added to our history. Needed for updating
            // our selection if we have one.
            const added_len = results.items.len;

            // Matches! Reverse our list then put it before the history
            // items that we have. This moves those in place, because a copy
            // of the whole list on each new history page is slow when there
            // are many matches.
            std.mem.reverse(FlattenedHighlight, results.items);
            std.mem.reverse(HistoryRun, runs.items);
            try tw.check(.history_append_existing);
            try self.history_results.ensureUnusedCapacity(alloc, results.items.len);
            try self.history_runs.ensureUnusedCapacity(alloc, runs.items.len);
            self.history_results.insertSlice(alloc, 0, results.items) catch unreachable;
            self.history_runs.insertSlice(alloc, 0, runs.items) catch unreachable;

            // If our prior selection was in the history area, update
            // the offset.
            if (self.selected) |*m| selected: {
                const active_len = self.active_results.items.len;
                if (m.idx < active_len) break :selected;
                m.idx += added_len;

                // Moving the idx should not change our targeted result
                // since the history is immutable.
                if (comptime std.debug.runtime_safety) {
                    const hl = self.history_results.items[m.idx - active_len];
                    assert(m.highlight.start.eql(hl.startPin()));
                }
            }
        } else {
            // No history node means we have no history
            if (self.history) |*h| {
                h.deinit(self.screen);
                self.history = null;
                self.clearHistoryResults();
            }

            // If we have a selection in the history area, we need to
            // move it to the end of the active area.
            if (self.selected) |*m| selected: {
                const active_len = self.active_results.items.len;
                if (m.idx < active_len) break :selected;
                m.deinit(self.screen);
                self.selected = null;
                _ = self.select(.prev) catch |err| {
                    log.info("reload failed to reset search selection err={}", .{err});
                };
            }
        }

        // Figure out if we need to fixup our selection later because
        // it was in the active area.
        const old_active_len = self.active_results.items.len;
        const old_selection_idx: ?usize = if (self.selected) |m| m.idx else null;
        errdefer if (old_selection_idx != null and
            old_selection_idx.? < old_active_len)
        {
            // This is the error scenario. If something fails below,
            // our active area is probably gone, so we just go back
            // to the first result because our selection can't be trusted.
            if (self.selected) |*m| {
                m.deinit(self.screen);
                self.selected = null;
                _ = self.select(.next) catch |err| {
                    log.info("reload failed to reset search selection err={}", .{err});
                };
            }
        };

        // Reset our active search results and search again.
        for (self.active_results.items) |*hl| hl.deinit(alloc);
        self.active_results.clearRetainingCapacity();
        switch (self.state) {
            // If we're in the active state we run a normal tick so
            // we can move into a better state.
            .active => try self.tickActive(),

            // Otherwise, just tick it and move back to whatever state
            // we were in.
            else => {
                const old_state = self.state;
                defer self.state = old_state;
                try self.tickActive();
            },
        }

        // If we have no scrollback, we need to prune any active results
        // that aren't in the actual active area. We only do this for the
        // no scrollback scenario because with scrollback we actually
        // rely on our active search searching by page to find history
        // items as well. This is all related to the fact that PageList
        // scrollback limits are discrete by page size except we special
        // case zero.
        if (self.screen.no_scrollback and
            self.active_results.items.len > 0)
        active_prune: {
            const items = self.active_results.items;
            const tl = self.screen.pages.getTopLeft(.active);
            for (0.., items) |i, *hl| {
                if (!tl.before(hl.endPin())) {
                    // Deinit because its going to be pruned no matter
                    // what at some point for not being in the active area.
                    hl.deinit(alloc);
                    continue;
                }

                // In the active area! Since our results are sorted
                // that means everything after this is also in the active
                // area, so we prune up to this i.
                if (i > 0) self.active_results.replaceRangeAssumeCapacity(
                    0,
                    i,
                    &.{},
                );

                break :active_prune;
            }

            // None are in the active area...
            self.active_results.clearRetainingCapacity();
        }

        // Now we have to fixup our selection if we had one.
        fixup: {
            const old_idx = old_selection_idx orelse break :fixup;
            const m = if (self.selected) |*m| m else break :fixup;

            // If our old selection wasn't in the active area, then we
            // need to fix up our offsets.
            if (old_idx >= old_active_len) {
                m.idx -= old_active_len;
                m.idx += self.active_results.items.len;
                break :fixup;
            }

            // We search for the matching highlight in the new active results.
            for (0.., self.active_results.items) |i, hl| {
                const untracked = hl.untracked();
                if (m.highlight.start.eql(untracked.start) and
                    m.highlight.end.eql(untracked.end))
                {
                    // Found it! Update our index.
                    m.idx = self.active_results.items.len - 1 - i;
                    break :fixup;
                }
            }

            // No match, just go back to the first match.
            m.deinit(self.screen);
            self.selected = null;
            _ = self.select(.next) catch |err| {
                log.info("reload failed to reset search selection err={}", .{err});
            };
        }
    }

    /// Return the match at the given index in newest-to-oldest order
    /// (0 = most recent match). Returns null if the index is out of
    /// range.
    ///
    /// This does not require read/write access to the underlying screen.
    pub fn matchAt(self: *const ScreenSearch, idx: usize) ?FlattenedHighlight {
        const active_len = self.active_results.items.len;
        if (idx < active_len) {
            return self.active_results.items[active_len - 1 - idx];
        }

        const history_len = self.history_results.items.len;
        if (idx < active_len + history_len) {
            return self.history_results.items[idx - active_len];
        }

        return null;
    }

    /// Return the selected match.
    ///
    /// This does not require read/write access to the underlying screen.
    pub fn selectedMatch(self: *const ScreenSearch) ?FlattenedHighlight {
        const sel = self.selected orelse return null;
        return self.matchAt(sel.idx);
    }

    pub const Select = enum {
        /// Next selection, in reverse order (newest to oldest),
        /// non-wrapping.
        next,

        /// Prev selection, in forward order (oldest to newest),
        /// non-wrapping.
        prev,
    };

    /// Select the next or previous search result. This requires read/write
    /// access to the underlying screen, since we utilize tracked pins to
    /// ensure our selection sticks with contents changing.
    pub fn select(self: *ScreenSearch, to: Select) Allocator.Error!bool {
        // A resize can replace any page node, including nodes retained by
        // flattened history results. Reset before reloadActive or tracking a
        // selected result so no pre-resize pointer is ever dereferenced.
        _ = try self.resetIfDimensionsChanged();

        // Reload validates the selected history result before inspecting its
        // cached coordinates. Prune the remaining results afterward so every
        // candidate is valid before selection tracks it.
        try self.reloadActive();
        self.pruneHistory();

        return switch (to) {
            .next => try self.selectNext(),
            .prev => try self.selectPrev(),
        };
    }

    fn selectNext(self: *ScreenSearch) Allocator.Error!bool {
        // Get our previous match so we can change it. If we have no
        // prior match, we have the easy task of getting the first.
        var prev = if (self.selected) |*m| m else {
            // Get our highlight
            const hl: FlattenedHighlight = hl: {
                if (self.active_results.items.len > 0) {
                    // Active is in forward order
                    const len = self.active_results.items.len;
                    break :hl self.active_results.items[len - 1];
                } else if (self.history_results.items.len > 0) {
                    // History is in reverse order
                    break :hl self.history_results.items[0];
                } else {
                    // No matches at all. Can't select anything.
                    return false;
                }
            };

            // Pin it so we can track any movement
            const tracked = try hl.untracked().track(self.screen);
            errdefer tracked.deinit(self.screen);

            // Our selection is index zero since we just started and
            // we store our selection.
            self.selected = .{
                .idx = 0,
                .highlight = tracked,
            };
            return true;
        };

        const active_len = self.active_results.items.len;
        const history_len = self.history_results.items.len;
        const next_idx = if (prev.idx + 1 >= active_len + history_len) 0 else prev.idx + 1;
        const hl: FlattenedHighlight = if (next_idx < active_len)
            self.active_results.items[active_len - 1 - next_idx]
        else
            self.history_results.items[next_idx - active_len];

        // Pin it so we can track any movement
        const tracked = try hl.untracked().track(self.screen);
        errdefer tracked.deinit(self.screen);

        // Free our previous match and setup our new selection
        prev.deinit(self.screen);
        self.selected = .{
            .idx = next_idx,
            .highlight = tracked,
        };

        return true;
    }

    fn selectPrev(self: *ScreenSearch) Allocator.Error!bool {
        // Get our previous match so we can change it. If we have no
        // prior match, we have the easy task of getting the last.
        var prev = if (self.selected) |*m| m else {
            // Get our highlight (oldest match)
            const hl: FlattenedHighlight = hl: {
                if (self.history_results.items.len > 0) {
                    // History is in reverse order, so last item is oldest
                    const len = self.history_results.items.len;
                    break :hl self.history_results.items[len - 1];
                } else if (self.active_results.items.len > 0) {
                    // Active is in forward order, so first item is oldest
                    break :hl self.active_results.items[0];
                } else {
                    // No matches at all. Can't select anything.
                    return false;
                }
            };

            // Pin it so we can track any movement
            const tracked = try hl.untracked().track(self.screen);
            errdefer tracked.deinit(self.screen);

            // Our selection is the last index since we just started
            // and we store our selection.
            const active_len = self.active_results.items.len;
            const history_len = self.history_results.items.len;
            self.selected = .{
                .idx = active_len + history_len - 1,
                .highlight = tracked,
            };
            return true;
        };

        const active_len = self.active_results.items.len;
        const history_len = self.history_results.items.len;
        const next_idx = if (prev.idx != 0) prev.idx - 1 else active_len + history_len - 1;

        const hl: FlattenedHighlight = if (next_idx < active_len)
            self.active_results.items[active_len - 1 - next_idx]
        else
            self.history_results.items[next_idx - active_len];

        // Pin it so we can track any movement
        const tracked = try hl.untracked().track(self.screen);
        errdefer tracked.deinit(self.screen);

        // Free our previous match and setup our new selection
        prev.deinit(self.screen);
        self.selected = .{
            .idx = next_idx,
            .highlight = tracked,
        };

        return true;
    }
};

test "simple search" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 2 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(2, search.active_results.items.len);
    // We don't test history results since there is overlap

    // Get all matches
    const matches = try search.matches(alloc);
    defer alloc.free(matches);
    try testing.expectEqual(2, matches.len);

    {
        const sel = matches[0].untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
    {
        const sel = matches[1].untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "simple search with history" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    s.nextSlice("Fizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("hello.");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(0, search.active_results.items.len);

    // Get all matches
    const matches = try search.matches(alloc);
    defer alloc.free(matches);
    try testing.expectEqual(1, matches.len);

    {
        const sel = matches[0].untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "reload active with history change" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\n");

    // Start up our search which will populate our initial active area.
    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    {
        const matches = try search.matches(alloc);
        defer alloc.free(matches);
        try testing.expectEqual(1, matches.len);
    }

    // Grow into two pages so our history pin will move.
    while (list.totalPages() < 2) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("2Fizz");

    // Active area changed so reload
    try search.reloadActive();
    try search.searchAll();

    // Get all matches
    {
        const matches = try search.matches(alloc);
        defer alloc.free(matches);
        try testing.expectEqual(2, matches.len);
        {
            const sel = matches[1].untracked();
            try testing.expectEqual(point.Point{ .screen = .{
                .x = 0,
                .y = 0,
            } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
            try testing.expectEqual(point.Point{ .screen = .{
                .x = 3,
                .y = 0,
            } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
        }
        {
            const sel = matches[0].untracked();
            try testing.expectEqual(point.Point{ .active = .{
                .x = 1,
                .y = 1,
            } }, t.screens.active.pages.pointFromPin(.active, sel.start).?);
            try testing.expectEqual(point.Point{ .active = .{
                .x = 4,
                .y = 1,
            } }, t.screens.active.pages.pointFromPin(.active, sel.end).?);
        }
    }

    // Reset the screen which will make our pin garbage.
    t.fullReset();
    s.nextSlice("WeFizzing");
    try search.reloadActive();
    try search.searchAll();

    {
        const matches = try search.matches(alloc);
        defer alloc.free(matches);
        try testing.expectEqual(1, matches.len);
        {
            const sel = matches[0].untracked();
            try testing.expectEqual(point.Point{ .active = .{
                .x = 2,
                .y = 0,
            } }, t.screens.active.pages.pointFromPin(.active, sel.start).?);
            try testing.expectEqual(point.Point{ .active = .{
                .x = 5,
                .y = 0,
            } }, t.screens.active.pages.pointFromPin(.active, sel.end).?);
        }
    }
}

test "active change contents" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 5 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fuzz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(1, search.active_results.items.len);

    // Erase the screen, move our cursor to the top, and change contents.
    s.nextSlice("\x1b[2J\x1b[H"); // Clear screen and move home
    s.nextSlice("Bang\r\nFizz\r\nHello!");

    try search.reloadActive();
    try search.searchAll();
    try testing.expectEqual(1, search.active_results.items.len);

    // Get all matches
    const matches = try search.matches(alloc);
    defer alloc.free(matches);
    try testing.expectEqual(1, matches.len);

    {
        const sel = matches[0].untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "select next" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 2 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();

    // Initially no selection
    try testing.expect(search.selectedMatch() == null);

    // Select our next match (first)
    try search.searchAll();
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Next match
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Next match (wrap)
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "select after resize resets stale flattened results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 3,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);

    var stream = t.vtStream();
    defer stream.deinit();
    stream.nextSlice("Fizz\r\nBuzz");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expect(try search.select(.next));
    try testing.expect(search.selectedMatch() != null);
    try testing.expectEqual(@as(size.CellCountInt, 10), search.cols);

    // Column reflow replaces the nodes referenced by the cached flattened
    // active result. select() calls reloadActive(), so dimension invalidation
    // must run before either path dereferences those old nodes.
    try t.screens.active.pages.resize(.{ .cols = 5 });
    try testing.expectEqual(@as(size.CellCountInt, 10), search.cols);

    try testing.expect(try search.select(.next));
    try testing.expectEqual(@as(size.CellCountInt, 5), search.cols);

    const selected = search.selectedMatch().?.untracked();
    try testing.expectEqual(@as(size.CellCountInt, 5), selected.start.node.cols());
    try testing.expectEqual(@as(size.CellCountInt, 5), selected.end.node.cols());
}

test "select in active changes contents completely" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 5 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    _ = try search.select(.next);
    _ = try search.select(.next);
    {
        // Initial selection is the first fizz
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Erase the screen, move our cursor to the top, and change contents.
    s.nextSlice("\x1b[2J\x1b[H"); // Clear screen and move home
    s.nextSlice("Fuzz\r\nFizz\r\nHello!");

    try search.reloadActive();
    {
        // Our selection should move to the first
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Erase the screen, redraw with same contents.
    s.nextSlice("\x1b[2J\x1b[H"); // Clear screen and move home
    s.nextSlice("Fuzz\r\nFizz\r\nFizz");

    try search.reloadActive();
    {
        // Our selection should not move to the first
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "select into history" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    s.nextSlice("Fizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("hello.");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();

    // Get all matches
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Erase the screen, redraw with same contents.
    s.nextSlice("\x1b[2J\x1b[H"); // Clear screen and move home
    s.nextSlice("yo yo");

    try search.reloadActive();
    {
        // Our selection should not move since the history is still active.
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Create some new history by adding more lines.
    s.nextSlice("\r\nfizz\r\nfizz\r\nfizz"); // Clear screen and move home
    try search.reloadActive();
    {
        // Our selection should not move since the history is still not
        // pruned.
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "select prev" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 2 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();

    // Initially no selection
    try testing.expect(search.selectedMatch() == null);

    // Select prev (oldest first)
    try search.searchAll();
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Prev match (towards newest)
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Prev match (wrap)
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }
}

test "select prev then next" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 2 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz\r\nBuzz\r\nFizz\r\nBang");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();

    // Select next (newest first)
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
    }

    // Select next (older)
    _ = try search.select(.next);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
    }

    // Select prev (back to newer)
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 2,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
    }
}

test "select prev with history" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    s.nextSlice("Fizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("Fizz.");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();

    // Select prev (oldest first, should be in history)
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 0,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.start).?);
        try testing.expectEqual(point.Point{ .screen = .{
            .x = 3,
            .y = 0,
        } }, t.screens.active.pages.pointFromPin(.screen, sel.end).?);
    }

    // Select prev (towards newer, should move to active area)
    _ = try search.select(.prev);
    {
        const sel = search.selectedMatch().?.untracked();
        try testing.expectEqual(point.Point{ .active = .{
            .x = 0,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.active, sel.start).?);
        try testing.expectEqual(point.Point{ .active = .{
            .x = 3,
            .y = 1,
        } }, t.screens.active.pages.pointFromPin(.active, sel.end).?);
    }
}

test "select prev wraps when all matches are in history" {
    // Regression test: when every match is in scrollback (the active area
    // has none, so active_len == 0), selecting prev from index 0 must wrap
    // to the last result without underflowing `active_len - 1`.
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    // Put the only match in scrollback, then scroll the active area to all
    // blank lines so it contains no match (active_len == 0, history_len == 1).
    s.nextSlice("Fizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(0, search.active_results.items.len);

    // Select the first match (idx 0), then wrap backwards. This must not
    // panic and must keep a valid selection.
    _ = try search.select(.next);
    _ = try search.select(.prev);
    try testing.expect(search.selectedMatch() != null);
}

test "select after all matches disappear drops the selection" {
    // The wrap arithmetic in selectPrev (active_len + history_len - 1) would
    // underflow if a selection were ever live while both result lists are
    // empty. This guards the invariant that makes that unreachable: when a
    // reload/prune empties the results, the selection is dropped, so the next
    // select() hits the "no matches" guard instead of the wrap arithmetic.
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{ .cols = 10, .rows = 2 });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    s.nextSlice("Fizz");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(1, search.active_results.items.len);

    // Take a selection, then overwrite the only match so a reload finds none
    // (active and history both empty).
    _ = try search.select(.next);
    try testing.expect(search.selectedMatch() != null);
    s.nextSlice("\x1b[1;1H    ");

    // Must not underflow; the selection is dropped and nothing is selected.
    _ = try search.select(.prev);
    try testing.expect(search.selectedMatch() == null);
    try testing.expectEqual(0, search.active_results.items.len);
    try testing.expectEqual(0, search.history_results.items.len);
}

test "select after partial history erase drops a pruned selection" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    stream.nextSlice("error\r\n");
    const first = list.pages.first.?;
    while (list.totalPages() < 3) stream.nextSlice("\r\n");
    const first_rows = first.rows();

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(0, search.active_results.items.len);
    try testing.expectEqual(1, search.history_results.items.len);
    try testing.expect(try search.select(.next));

    list.eraseHistory(.{ .history = .{ .y = first_rows - 1 } });
    try testing.expect(search.selected.?.highlight.start.garbage);

    try testing.expect(!try search.select(.next));
    try testing.expect(search.selected == null);
}

test "select after history compaction ignores replaced results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    stream.nextSlice("error\r\n");
    const first = list.pages.first.?;
    while (list.totalPages() < 3) stream.nextSlice("\r\n");
    try list.split(.{
        .node = first,
        .y = first.rows() / 2,
        .x = 0,
    });

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(1, search.history_results.items.len);

    const replacement = (try list.compact(first)).?;
    try testing.expect(replacement != first);

    try testing.expect(!try search.select(.next));
    try testing.expect(search.selected == null);
}

test "select after partial history page erase ignores shifted results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    const first = list.pages.first.?;
    while (first.rows() < first.capacity().rows) stream.nextSlice("\r\n");
    stream.nextSlice("error");
    for (0..list.rows + 1) |_| stream.nextSlice("\r\n");
    try testing.expect(first != list.pages.last.?);

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(0, search.active_results.items.len);
    try testing.expectEqual(1, search.history_results.items.len);

    const old_rows = first.rows();
    list.eraseHistory(.{ .history = .{ .y = 0 } });
    try testing.expectEqual(old_rows - 1, first.rows());

    try testing.expect(!try search.select(.next));
    try testing.expect(search.selected == null);
}

test "reload defers pruning unselected history results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    const first = list.pages.first.?;
    while (first.rows() < first.capacity().rows) stream.nextSlice("\r\n");
    stream.nextSlice("error");
    for (0..list.rows + 1) |_| stream.nextSlice("\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(1, search.history_results.items.len);

    list.eraseHistory(.{ .history = .{ .y = 0 } });

    // Routine active refreshes don't inspect unselected history results.
    try search.reloadActive();
    try testing.expectEqual(1, search.history_results.items.len);

    // Selection prunes every candidate before attempting to track it.
    try testing.expect(!try search.select(.next));
    try testing.expectEqual(0, search.history_results.items.len);
}

test "reload after partial history page erase drops shifted selection first" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    const first = list.pages.first.?;
    while (first.rows() < first.capacity().rows) stream.nextSlice("\r\n");
    stream.nextSlice("error");
    for (0..list.rows + 1) |_| stream.nextSlice("\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expect(try search.select(.next));
    try testing.expect(search.selected != null);

    list.eraseHistory(.{ .history = .{ .y = 0 } });

    // Advance the active boundary into another node and add matches so
    // reloadActive updates the history result offsets. It must discard the
    // stale selected result before comparing any of its captured coordinates.
    const active_node = list.getTopLeft(.active).node;
    while (list.getTopLeft(.active).node == active_node) {
        stream.nextSlice("error\r\n");
    }

    try search.reloadActive();
    try testing.expect(search.selected == null);
}

test "select after history page split ignores moved results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var stream = t.vtStream();
    defer stream.deinit();

    const first = list.pages.first.?;
    while (first.rows() < first.capacity().rows) stream.nextSlice("\r\n");
    stream.nextSlice("error");
    for (0..list.rows + 1) |_| stream.nextSlice("\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(1, search.history_results.items.len);

    try list.split(.{
        .node = first,
        .y = first.rows() / 2,
        .x = 0,
    });

    try testing.expect(!try search.select(.next));
    try testing.expect(search.selected == null);
}

test "screen search no scrollback has no history" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = 0,
    });
    defer t.deinit(alloc);

    // Alt screen has no scrollback
    _ = try t.switchScreen(.alternate);

    var s = t.vtStream();
    defer s.deinit();

    // This will probably stop working at some point and we'll have
    // no way to test it using public APIs, but at the time of writing
    // this test, CSI 22 J (scroll complete) pushes into scrollback
    // with alt screen.
    s.nextSlice("Fizz\r\n");
    s.nextSlice("\x1b[22J");
    s.nextSlice("hello.");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();
    try testing.expectEqual(0, search.active_results.items.len);

    // Get all matches
    const matches = try search.matches(alloc);
    defer alloc.free(matches);
    try testing.expectEqual(0, matches.len);
}

test "reloadActive partial history cleanup on appendSlice error" {
    // This test verifies that when reloadActive fails at appendSlice (after
    // the loop), all FlattenedHighlight items are properly cleaned up.
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    // Write multiple "Fizz" matches that will end up in history.
    // We need enough content to push "Fizz" entries into scrollback.
    s.nextSlice("Fizz\r\nFizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("Fizz.");

    // Complete initial search
    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();

    // Now trigger reloadActive by adding more content that changes the
    // active/history boundary. First add more "Fizz" entries to history.
    s.nextSlice("\r\nFizz\r\nFizz\r\n");
    while (list.totalPages() < 4) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");

    // Arm the tripwire to fail at appendSlice (after the loop completes).
    // At this point, there are FlattenedHighlight items in the results list
    // that need cleanup.
    const tw = reloadActive_tw;
    defer tw.end(.reset) catch unreachable;
    tw.errorAlways(.history_append_existing, error.OutOfMemory);

    // reloadActive is called by select(), which should trigger the error path.
    // If the bug exists, testing.allocator will report a memory leak
    // because FlattenedHighlight items weren't cleaned up.
    try testing.expectError(error.OutOfMemory, search.select(.next));
}

test "reloadActive partial history cleanup on loop append error" {
    // This test verifies that when reloadActive fails inside the loop
    // (after some items have been appended), all FlattenedHighlight items
    // are properly cleaned up.
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    // Write multiple "Fizz" matches that will end up in history.
    // We need enough content to push "Fizz" entries into scrollback.
    s.nextSlice("Fizz\r\nFizz\r\n");
    while (list.totalPages() < 3) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("Fizz.");

    // Complete initial search
    var search: ScreenSearch = try .init(alloc, t.screens.active, "Fizz");
    defer search.deinit();
    try search.searchAll();

    // Now trigger reloadActive by adding more content that changes the
    // active/history boundary. First add more "Fizz" entries to history.
    s.nextSlice("\r\nFizz\r\nFizz\r\n");
    while (list.totalPages() < 4) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");

    // Arm the tripwire to fail after the first loop append succeeds.
    // This leaves at least one FlattenedHighlight in the results list
    // that needs cleanup.
    const tw = reloadActive_tw;
    defer tw.end(.reset) catch unreachable;
    tw.errorAfter(.history_append_new, error.OutOfMemory, 1);

    // reloadActive is called by select(), which should trigger the error path.
    // If the bug exists, testing.allocator will report a memory leak
    // because FlattenedHighlight items weren't cleaned up.
    try testing.expectError(error.OutOfMemory, search.select(.next));
}

test "select after clearing scrollback" {
    // Regression test for: https://github.com/ghostty-org/ghostty/issues/11957
    // After clearing scrollback (CSI 3J), selecting next/prev should not crash.
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    // Write enough content to push matches into scrollback history.
    s.nextSlice("error\r\n");
    while (list.totalPages() < 3) s.nextSlice("error\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("error.");

    // Start search and find all matches.
    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();

    // Should have matches in both history and active areas.
    try testing.expect(search.history_results.items.len > 0);
    try testing.expect(search.active_results.items.len > 0);

    // Select a match first (so we have a selection).
    _ = try search.select(.next);
    try testing.expect(search.selected != null);

    // Clear scrollback (equivalent to CSI 3J / Cmd+K erasing scrollback).
    t.eraseDisplay(.scrollback, false);

    // Selecting next/prev after clearing scrollback should not crash.
    // Before the fix, this would hit an assertion in trackPin because
    // the FlattenedHighlight contained dangling node pointers.
    _ = try search.select(.next);
    _ = try search.select(.prev);
}

test "feed after complete discovers prepended history pages" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();

    // The screen begins with the tail of the needle so a restored page which
    // soft-wraps into it can complete a match across the restore boundary.
    s.nextSlice("st\r\nTest\r\n");
    while (list.totalPages() < 2) s.nextSlice("\r\n");
    for (0..list.rows) |_| s.nextSlice("\r\n");
    s.nextSlice("Test");
    const old_first = list.pages.first.?;

    // Search to completion, then select the oldest match so we can verify
    // that restored (older) results never move an existing selection.
    var search: ScreenSearch = try .init(alloc, t.screens.active, "Test");
    defer search.deinit();
    try search.searchAll();
    try testing.expect(search.state.isComplete());
    try testing.expectEqual(1, search.active_results.items.len);
    try testing.expectEqual(1, search.history_results.items.len);
    try testing.expect(try search.select(.prev));
    const selected_idx = search.selected.?.idx;
    try testing.expectEqual(1, selected_idx);
    const selected_before = search.selectedMatch().?.untracked();
    try testing.expectEqual(old_first, selected_before.start.node);

    // Restore the newest history page: a full match on its first row and a
    // soft-wrapped last row ending in "Te" which joins the screen's "st".
    {
        var allocation = try list.allocatePage(.{ .cols = 10, .rows = 2 });
        defer allocation.deinit();
        const page = allocation.page();
        page.size.rows = 2;
        for ("Test", 0..) |c, x| page.getRowAndCell(x, 0).cell.* = .init(c);
        for ("xxxxxxxxTe", 0..) |c, x| page.getRowAndCell(x, 1).cell.* = .init(c);
        page.getRow(1).wrap = true;
        old_first.page().getRow(0).wrap_continuation = true;
        try allocation.finalize(.prepend, .{});
    }
    const newest = list.pages.first.?;

    // The completed search is fed like any periodic refresh. It must pick
    // the page up and go back to searching rather than staying complete.
    try search.feed();
    try testing.expect(!search.state.isComplete());
    try search.searchAll();
    try testing.expectEqual(1, search.active_results.items.len);
    try testing.expectEqual(3, search.history_results.items.len);

    // New results are older than everything cached, so they append in
    // newest-to-oldest order: the boundary match first, then the row above.
    {
        const boundary = search.history_results.items[1].untracked();
        try testing.expectEqual(newest, boundary.start.node);
        try testing.expectEqual(old_first, boundary.end.node);
        try testing.expectEqual(@as(size.CellCountInt, 1), boundary.start.y);
        try testing.expectEqual(@as(size.CellCountInt, 8), boundary.start.x);
        try testing.expectEqual(@as(size.CellCountInt, 0), boundary.end.y);
        try testing.expectEqual(@as(size.CellCountInt, 1), boundary.end.x);
        const str = try t.screens.active.selectionString(alloc, .{
            .sel = .init(boundary.start, boundary.end, false),
        });
        defer alloc.free(str);
        try testing.expectEqualStrings("Test", str);
    }
    {
        const oldest = search.history_results.items[2].untracked();
        try testing.expectEqual(newest, oldest.start.node);
        try testing.expectEqual(@as(size.CellCountInt, 0), oldest.start.y);
        try testing.expectEqual(@as(size.CellCountInt, 0), oldest.start.x);
    }

    // The selection kept both its index and its target.
    try testing.expectEqual(selected_idx, search.selected.?.idx);
    {
        const selected_after = search.selectedMatch().?.untracked();
        try testing.expect(selected_before.start.eql(selected_after.start));
        try testing.expect(selected_before.end.eql(selected_after.end));
    }

    // Restore an even older page. Each incremental step is discovered from
    // the frontier left behind by the previous one.
    {
        var allocation = try list.allocatePage(.{ .cols = 10, .rows = 2 });
        defer allocation.deinit();
        const page = allocation.page();
        page.size.rows = 2;
        for ("Test", 0..) |c, x| page.getRowAndCell(x, 0).cell.* = .init(c);
        try allocation.finalize(.prepend, .{});
    }
    const oldest_node = list.pages.first.?;
    try search.feed();
    try search.searchAll();
    try testing.expectEqual(4, search.history_results.items.len);
    try testing.expectEqual(
        oldest_node,
        search.history_results.items[3].untracked().start.node,
    );
    try testing.expectEqual(selected_idx, search.selected.?.idx);
    {
        const selected_after = search.selectedMatch().?.untracked();
        try testing.expect(selected_before.start.eql(selected_after.start));
        try testing.expect(selected_before.end.eql(selected_after.end));
    }

    // With nothing new, a feed on the complete search stays complete.
    try search.feed();
    try testing.expect(search.state.isComplete());
    try testing.expectEqual(5, search.matchesLen());
}

/// Every history result must be in exactly one run, and the results of a run
/// with several results must all be on the page of its first result.
fn expectHistoryRunsForTest(search: *const ScreenSearch) !void {
    var i: usize = 0;
    for (search.history_runs.items) |run| {
        try testing.expect(run.len > 0);
        const results = search.history_results.items[i..][0..run.len];
        const first = results[0].chunks.get(0);
        if (run.len > 1) for (results) |hl| {
            try testing.expectEqual(1, hl.chunks.len);
            try testing.expectEqual(first.node, hl.chunks.get(0).node);
            try testing.expectEqual(first.serial, hl.chunks.get(0).serial);
        };
        i += run.len;
    }
    try testing.expectEqual(search.history_results.items.len, i);
}

/// The history results must be the valid ones of `before`, in their order.
fn expectPrunedForTest(
    search: *const ScreenSearch,
    before: []const FlattenedHighlight.Chunk,
) !void {
    var i: usize = 0;
    for (before) |chunk| {
        if (!search.screen.pages.nodeIsValid(chunk.node, chunk.serial)) continue;
        const actual = search.history_results.items[i].chunks.get(0);
        try testing.expectEqual(chunk.node, actual.node);
        try testing.expectEqual(chunk.start, actual.start);
        i += 1;
    }
    try testing.expectEqual(i, search.history_results.items.len);
    try expectHistoryRunsForTest(search);
}

test "search history run append frees all on allocation failure" {
    const S = struct {
        fn run(alloc: Allocator) !void {
            var results: std.ArrayList(FlattenedHighlight) = .empty;
            defer results.deinit(alloc);
            var runs: std.ArrayList(ScreenSearch.HistoryRun) = .empty;
            defer runs.deinit(alloc);
            defer for (runs.items) |*r| r.deinit(alloc);

            // The nodes are only compared. The needle covers two pages in
            // the middle, so this makes three runs.
            var nodes: [2]PageList.List.Node = undefined;
            for ([_][]const usize{ &.{1}, &.{1}, &.{ 0, 1 }, &.{0} }) |idxs| {
                var hl: FlattenedHighlight = .empty;
                defer hl.deinit(testing.allocator);
                for (idxs) |i| try hl.chunks.append(testing.allocator, .{
                    .node = &nodes[i],
                    .serial = i,
                    .start = 0,
                    .end = 1,
                });

                const len = results.items.len;
                errdefer std.debug.assert(results.items.len == len);
                try ScreenSearch.HistoryRun.append(alloc, &results, &runs, &hl);
            }
            try testing.expectEqual(4, results.items.len);
            try testing.expectEqual(3, runs.items.len);
        }
    };
    try testing.checkAllAllocationFailures(testing.allocator, S.run, .{});
}

test "search prune many history results" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();
    while (list.totalPages() < 8) s.nextSlice("error\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "error");
    defer search.deinit();
    try search.searchAll();
    try expectHistoryRunsForTest(&search);

    // The runs are per page. This is what makes the prune cheap.
    const pages = list.totalPages();
    try testing.expect(search.history_results.items.len > 100 * pages);
    try testing.expect(search.history_runs.items.len <= pages);

    // Select the oldest match, which stays valid until the end.
    try testing.expect(try search.select(.prev));
    const oldest = search.selectedMatch().?.untracked();

    const before = try alloc.alloc(
        FlattenedHighlight.Chunk,
        search.history_results.items.len,
    );
    defer alloc.free(before);
    for (before, search.history_results.items) |*chunk, hl| chunk.* = hl.chunks.get(0);

    // Nothing is stale.
    try search.feed();
    try testing.expectEqual(before.len, search.history_results.items.len);

    // Make two pages in the middle stale, with valid pages around them.
    list.invalidateNodeLayout(list.pages.first.?.next.?.next.?);
    list.invalidateNodeLayout(list.pages.first.?.next.?.next.?.next.?.next.?);
    try search.feed();
    try testing.expect(search.history_results.items.len < before.len);
    try expectPrunedForTest(&search, before);
    try testing.expectEqual(search.matchesLen() - 1, search.selected.?.idx);
    try testing.expect(search.selectedMatch().?.untracked().eql(oldest));

    // The page of the selection goes stale.
    list.invalidateNodeLayout(list.pages.first.?);
    try search.feed();
    try expectPrunedForTest(&search, before);
    try testing.expect(search.selected == null);

    // New history goes before the results that are left.
    const left = search.history_results.items.len;
    const total = list.totalPages();
    while (list.totalPages() < total + 3) s.nextSlice("error\r\n");
    try search.reloadActive();
    try testing.expect(search.history_results.items.len > left);
    try expectHistoryRunsForTest(&search);

    // A reset makes all the results stale.
    t.fullReset();
    try search.feed();
    try testing.expectEqual(0, search.history_results.items.len);
    try testing.expectEqual(0, search.history_runs.items.len);
}

test "search prune history results across pages" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    // One line that wraps over all the pages, so that a match is at or on
    // each page boundary.
    var s = t.vtStream();
    defer s.deinit();
    while (list.totalPages() < 5) s.nextSlice("abcdefg");
    s.nextSlice("\r\n\r\n\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "abcdefg");
    defer search.deinit();
    try search.searchAll();
    try expectHistoryRunsForTest(&search);

    var crossing: usize = 0;
    for (search.history_results.items) |hl| {
        if (hl.chunks.len > 1) crossing += 1;
    }
    try testing.expect(crossing > 0);

    // The prune keeps every result, those across pages too.
    const before = search.history_results.items.len;
    try search.feed();
    try testing.expectEqual(before, search.history_results.items.len);

    // A result across pages is stale as soon as one of its pages is.
    const stale = list.pages.first.?.next.?;
    list.invalidateNodeLayout(stale);
    try search.feed();
    try testing.expect(search.history_results.items.len < before);
    try expectHistoryRunsForTest(&search);
    for (search.history_results.items) |hl| {
        for (hl.chunks.items(.node)) |node| try testing.expect(node != stale);
    }
}

/// The rows of all matches, one entry per row, by a look at each match.
fn allMatchRowsForTest(
    search: *ScreenSearch,
    alloc: Allocator,
    rows: *std.ArrayList(u64),
) !void {
    const pages = &search.screen.pages;
    const matches = try search.matches(alloc);
    defer alloc.free(matches);
    var i = matches.len;
    while (i > 0) {
        i -= 1;
        const chunks = matches[i].chunks.slice();
        const valid = for (chunks.items(.node), chunks.items(.serial)) |node, serial| {
            if (!pages.nodeIsValid(node, serial)) break false;
        } else true;
        if (!valid) continue;
        const y = pages.pointFromPin(.screen, matches[i].startPin()).?.screen.y;
        try rows.append(alloc, y);
    }

    std.mem.sort(u64, rows.items, {}, std.sort.asc(u64));
    var len: usize = 0;
    for (rows.items) |y| {
        if (len > 0 and rows.items[len - 1] == y) continue;
        rows.items[len] = y;
        len += 1;
    }
    rows.shrinkRetainingCapacity(len);
}

/// `matchRows` must give the last row of each step of `all`.
fn expectMatchRowsForTest(
    search: *const ScreenSearch,
    alloc: Allocator,
    all: []const u64,
    steps: usize,
) !void {
    const out = try alloc.alloc(u64, steps);
    defer alloc.free(out);
    const result = search.matchRows(out);
    const total = search.screen.pages.total_rows;
    try testing.expectEqual(total, result.total);
    if (steps == 0) return testing.expectEqual(0, result.len);

    var len: usize = 0;
    for (all, 0..) |row, i| {
        const last = i + 1 == all.len or
            (steps < total and row * steps / total != all[i + 1] * steps / total);
        if (steps >= total or last) {
            try testing.expect(len < result.len);
            try testing.expectEqual(row, out[len]);
            len += 1;
        }
    }
    try testing.expectEqual(len, result.len);
}

test "search match rows" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 5,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    // Rows with two matches, one match and no match, with a long part of
    // the scrollback with none, and a match in the active area.
    var s = t.vtStream();
    defer s.deinit();
    var n: usize = 0;
    while (list.totalPages() < 6) : (n += 1) {
        if (list.totalPages() == 3) {
            s.nextSlice("\r\n");
        } else switch (n % 7) {
            0 => s.nextSlice("ab ab\r\n"),
            3 => s.nextSlice("ab\r\n"),
            else => s.nextSlice("\r\n"),
        }
    }
    s.nextSlice("ab\r\n");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "ab");
    defer search.deinit();
    try search.searchAll();

    var all: std.ArrayList(u64) = .empty;
    defer all.deinit(alloc);
    try allMatchRowsForTest(&search, alloc, &all);
    try testing.expect(all.items.len > 100);

    const total = list.total_rows;
    for ([_]usize{ 0, 1, 2, 3, 97, 500, total - 1, total, total + 9 }) |steps| {
        try expectMatchRowsForTest(&search, alloc, all.items, steps);
    }

    // The selected match.
    var none: [0]u64 = undefined;
    try testing.expectEqual(null, search.matchRows(&none).selected);
    for ([_]ScreenSearch.Select{ .next, .next, .next, .prev, .prev, .prev }) |to| {
        _ = try search.select(to);
        const pin = search.selectedMatch().?.startPin();
        try testing.expectEqual(
            list.pointFromPin(.screen, pin).?.screen.y,
            search.matchRows(&none).selected.?,
        );
    }
    // The selection went past the newest match, to the oldest one.
    try testing.expectEqual(all.items[0], search.matchRows(&none).selected.?);

    // A stale page before the prune: its matches are left out, and the rows
    // of the other pages stay.
    list.invalidateNodeLayout(list.pages.first.?.next.?);
    const before = all.items.len;
    all.clearRetainingCapacity();
    try allMatchRowsForTest(&search, alloc, &all);
    try testing.expect(all.items.len < before);
    for ([_]usize{ 1, 97, 500, total }) |steps| {
        try expectMatchRowsForTest(&search, alloc, all.items, steps);
    }

    // The oldest page is gone: all rows move up.
    list.eraseHistory(.{ .history = .{ .y = list.pages.first.?.rows() - 1 } });
    try testing.expect(list.total_rows < total);
    all.clearRetainingCapacity();
    try allMatchRowsForTest(&search, alloc, &all);
    for ([_]usize{ 1, 97, 500, list.total_rows }) |steps| {
        try expectMatchRowsForTest(&search, alloc, all.items, steps);
    }
}

test "search match rows across pages" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 2,
        .max_scrollback_bytes = std.math.maxInt(usize),
    });
    defer t.deinit(alloc);
    const list: *PageList = &t.screens.active.pages;

    var s = t.vtStream();
    defer s.deinit();
    while (list.totalPages() < 4) s.nextSlice("abcdefg");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "abcdefg");
    defer search.deinit();
    try search.searchAll();

    // The active area is on two pages here. The marks must not depend on the
    // order of the active results.
    try testing.expect(list.getTopLeft(.active).node != list.pages.last.?);
    var all: std.ArrayList(u64) = .empty;
    defer all.deinit(alloc);
    try allMatchRowsForTest(&search, alloc, &all);
    for ([_]usize{ 10, list.total_rows }) |steps| {
        try expectMatchRowsForTest(&search, alloc, all.items, steps);
    }

    // One page is stale: a match that is also on the page before it is left
    // out, though the page that it starts on is valid.
    const stale = list.pages.first.?.next.?;
    const last_row = stale.prev.?.rows() - 1;
    try testing.expect(std.mem.indexOfScalar(u64, all.items, last_row) != null);
    list.invalidateNodeLayout(stale);
    all.clearRetainingCapacity();
    try allMatchRowsForTest(&search, alloc, &all);
    for ([_]usize{ 10, list.total_rows }) |steps| {
        try expectMatchRowsForTest(&search, alloc, all.items, steps);
    }
}

test "search match rows without scrollback" {
    const alloc = testing.allocator;
    const io = testing.io;
    var t: Terminal = try .init(io, alloc, .{
        .cols = 10,
        .rows = 3,
        .max_scrollback_bytes = 0,
    });
    defer t.deinit(alloc);

    var s = t.vtStream();
    defer s.deinit();
    for (0..20) |_| s.nextSlice("ab\r\n");
    s.nextSlice("x\r\nab");

    var search: ScreenSearch = try .init(alloc, t.screens.active, "ab");
    defer search.deinit();
    try search.searchAll();

    // The rows count from the top of the active area, as the scrollbar does.
    var out: [8]u64 = undefined;
    const result = search.matchRows(&out);
    try testing.expectEqual(3, result.total);
    try testing.expectEqualSlices(u64, &.{ 0, 2 }, out[0..result.len]);
}

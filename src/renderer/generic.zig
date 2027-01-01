const std = @import("std");
const builtin = @import("builtin");
const global = @import("../global.zig");
const xev = global.xev;
const wuffs = @import("wuffs");
const apprt = @import("../apprt.zig");
const configpkg = @import("../config.zig");
const font = @import("../font/main.zig");
const inputpkg = @import("../input.zig");
const os = @import("../os/main.zig");
const terminal = @import("../terminal/main.zig");
const renderer = @import("../renderer.zig");
const Surface = @import("../Surface.zig");
const link = @import("link.zig");
const cellpkg = @import("cell.zig");
const noMinContrast = cellpkg.noMinContrast;
const constraintWidth = cellpkg.constraintWidth;
const isCovering = cellpkg.isCovering;
const rowNeverExtendBg = @import("row.zig").neverExtendBg;
const Overlay = @import("Overlay.zig");
const imagepkg = @import("image.zig");
const ImageState = imagepkg.State;
const shadertoy = @import("shadertoy.zig");
const assert = @import("../quirks.zig").inlineAssert;
const Allocator = std.mem.Allocator;
const ArenaAllocator = std.heap.ArenaAllocator;
const Terminal = terminal.Terminal;
const Health = renderer.Health;
const compat_file = @import("../lib/compat/file.zig");

const getConstraint = @import("../font/nerd_font_attributes.zig").getConstraint;

const FileType = @import("../file_type.zig").FileType;

const macos = switch (builtin.target.os.tag) {
    .macos => @import("macos"),
    else => void,
};

/// The display link used to pace drawing to the display's refresh
/// rate. Only macOS has one. Everywhere else this is void and the
/// display link code paths compile away.
const DisplayLink = switch (builtin.target.os.tag) {
    .macos => @import("DisplayLink.zig"),
    else => void,
};

const log = std.log.scoped(.generic_renderer);

/// Where the frame on screen draws each animating region, for the surface
/// to undo when it turns a pointer into a row: the offsets each frame in
/// the swap chain was drawn with, and those of the frame presented last,
/// each with the region scrolls the terminal has done since the frame was
/// drawn folded in — they moved the terminal's rows, not the frame's.
///
/// A frame's offsets apply once it is on screen, not when it is drawn:
/// until the GPU has finished it the previous frame is what is shown, and
/// at the start of an ease one frame moves a region most of a row. Where
/// the graphics API can say which target it is showing (`shownTarget`),
/// that decides; otherwise the frame it last reported presented
/// (`framePresented`) does. An API that does neither (OpenGL, today)
/// publishes nothing, and its hit tests don't undo region offsets.
///
/// It also keeps the zoom each frame was drawn with (`renderer.Zoom.View`),
/// for the host to place a layer transform from the frame on screen
/// (`zoomShown`). The same rules decide which frame that is.
///
/// Guarded by its own mutex rather than the renderer state mutex, which
/// drawFrame can't take: it holds `draw_mutex` and runs on the main thread
/// too, while updateFrame takes the state mutex and then `draw_mutex`. This
/// one is taken last everywhere (inside `draw_mutex` by drawFrame, inside
/// the state mutex by updateFrame and the surface) and nothing is taken
/// while it is held, so it can't be part of a deadlock.
/// The focused cursor under `smooth-cursor`: the rectangle the cursor
/// sprite would fill, in grid pixels, moving to where the terminal's
/// cursor is rather than appearing there. The cell background shader
/// fills it (`Uniforms.cursor_rect` / `cursor_fill`) and, for a block
/// cursor, the text shader colors every glyph as cursor text by how much
/// of each pixel the rect covers (`cursor_glide_text`), which is what a
/// cursor halfway across a glyph looks like. Under `cursor-morph` a block
/// cursor is a comet while it glides (`Comet`), and both shaders fill and
/// color by the comet's coverage in place of the rect's. The sprite is
/// still added at alpha 0 so the custom shader uniforms keep describing
/// the cursor's cell.
const CursorGlide = struct {
    /// The grid cell aimed at, for the region scroll shift.
    cell: [2]u16,
    /// Where the rect is going: left, top, width, height.
    to: [4]f32,
    /// Where it set out from and when; null once it has arrived.
    from: [4]f32,
    start: ?std.Io.Timestamp,
    /// The rect last drawn, which a retarget mid-glide sets out from.
    current: [4]f32,
    /// Whether the cursor is a block, the one shape `cursor-morph`
    /// changes.
    block: bool = false,
    /// `cursor-morph`: the comet last drawn, or null, and what a retarget
    /// mid-glide carries from it into the next glide.
    comet: ?Comet = null,
    carry: Comet.Carry = .{},
    /// Frames drawn since the glide began, for the log line when it lands.
    frames: u32 = 0,
    /// How far along the glide is, 0 to 1; 1 at rest.
    progress: f64 = 1,

    /// How long a glide takes.
    pub const duration_s: f64 = 0.14;

    /// The trail (`cursor-trail`): the fraction of the move the streak's
    /// tail waits before following its head, the streak's peak opacity,
    /// and the move, in cell heights, below which there is no streak
    /// (typing moves one cell at a time; a streak there is noise).
    pub const trail_tail_lag: f64 = 0.5;
    pub const trail_opacity: f32 = 0.6;
    pub const trail_min_move_cells: f32 = 1.5;

    /// The streak behind a moving cursor: an axis-aligned box of
    /// `half_size` swept along `from` → `to` (centers, grid pixels), at
    /// `opacity`. The box slides rather than rotates, so a diagonal move
    /// leaves a slanted streak with square ends, the shape a sliding
    /// cursor would paint.
    pub const Trail = struct {
        from: [2]f32,
        to: [2]f32,
        half_size: [2]f32,
        opacity: f32,
    };

    /// A cursor placed with nothing to glide from: drawn at `rect` at once.
    fn resting(cell: [2]u16, rect: [4]f32) CursorGlide {
        return .{ .cell = cell, .to = rect, .from = rect, .start = null, .current = rect };
    }

    /// The streak this moment of the glide leaves, or null at rest or for
    /// a move too short to streak. The head is where the cursor is drawn
    /// (`current`); the tail sets out `trail_tail_lag` of the way in and
    /// the whole streak fades as the glide completes.
    fn trail(self: *const CursorGlide, cell_height: f32) ?Trail {
        if (self.start == null) return null;
        const from = center(self.from);
        const to = center(self.to);
        const dx = to[0] - from[0];
        const dy = to[1] - from[1];
        if (@sqrt(dx * dx + dy * dy) < cell_height * trail_min_move_cells) return null;
        const t = self.progress;
        const tail: f32 = @floatCast(ease(std.math.clamp(
            (t - trail_tail_lag) / (1.0 - trail_tail_lag),
            0.0,
            1.0,
        )));
        return .{
            .from = .{ from[0] + dx * tail, from[1] + dy * tail },
            .to = center(self.current),
            .half_size = .{ self.current[2] * 0.5, self.current[3] * 0.5 },
            .opacity = trail_opacity * @as(f32, @floatCast(1.0 - t)),
        };
    }

    fn center(rect: [4]f32) [2]f32 {
        return .{ rect[0] + rect[2] * 0.5, rect[1] + rect[3] * 0.5 };
    }

    /// Ease-out cubic: most of the distance goes early, the landing is soft.
    fn ease(t: f64) f64 {
        return 1.0 - std.math.pow(f64, 1.0 - t, 3.0);
    }

    /// Aim at `rect`. The rect already aimed at changes nothing; any
    /// other starts a glide from wherever the rect is drawn now, so a
    /// cursor retargeted mid-glide turns toward the new place instead of
    /// jumping back to where the last glide began. A comet drawn now goes
    /// on into the new glide (`Comet.Carry`), so a held key bends the
    /// comet instead of making it a block again at each repeat.
    fn retarget(self: *CursorGlide, cell: [2]u16, rect: [4]f32, now: std.Io.Timestamp) void {
        self.cell = cell;
        if (std.meta.eql(rect, self.to)) return;
        self.carry = if (self.comet) |comet| comet.carry() else .{};
        self.from = self.current;
        self.to = rect;
        self.start = now;
        self.frames = 0;
        self.progress = 0;
    }

    fn inFlight(self: *const CursorGlide) bool {
        return self.start != null;
    }

    /// Advance to `now` and return the rect to draw. With `comet_cell_h`,
    /// the cell height under `cursor-morph`, it also sets `comet` to the
    /// shape a block cursor turns into; without it, or for a cursor that
    /// is not a block, `comet` is null.
    fn step(self: *CursorGlide, now: std.Io.Timestamp, comet_cell_h: ?f32) [4]f32 {
        const start = self.start orelse {
            self.comet = null;
            return self.to;
        };
        const elapsed_ns: f64 = @floatFromInt(@max(start.durationTo(now).nanoseconds, 0));
        return self.advance(elapsed_ns / std.time.ns_per_s, comet_cell_h);
    }

    /// `step` with the time since the glide began.
    fn advance(self: *CursorGlide, elapsed_s: f64, comet_cell_h: ?f32) [4]f32 {
        self.current = rectAt(self.from, self.to, elapsed_s);
        self.comet = if (comet_cell_h) |cell_h|
            if (self.block) Comet.at(self.from, self.to, elapsed_s, cell_h, self.carry) else null
        else
            null;
        self.progress = std.math.clamp(elapsed_s / duration_s, 0.0, 1.0);
        self.frames += 1;
        if (elapsed_s >= duration_s) {
            self.start = null;
            log.debug(
                "smooth cursor landed after {} frames in {d:.0}ms",
                .{ self.frames, elapsed_s * std.time.ms_per_s },
            );
        }
        return self.current;
    }

    /// The rect `elapsed_s` into a glide from `from` to `to`, eased. Each
    /// edge is interpolated, so a bar growing into a block morphs.
    fn rectAt(from: [4]f32, to: [4]f32, elapsed_s: f64) [4]f32 {
        const t = std.math.clamp(elapsed_s / duration_s, 0.0, 1.0);
        const e: f32 = @floatCast(ease(t));
        var rect: [4]f32 = undefined;
        for (&rect, from, to) |*out, a, b| out.* = a + (b - a) * e;
        return rect;
    }

    /// `cursor-morph`: the shape of a block cursor while it glides, a
    /// comet. Its round head is on the glide's rect and has the rect's
    /// area. Its body gets thinner back to a round tail of half the
    /// head's radius: two discs and the lines that touch both. The
    /// tail is where the head was `lag` of the glide ago, so the comet
    /// is long while the cursor is fast, and points the way it really
    /// moves, also on a diagonal. The shaders fill the comet mixed with
    /// the rect by `weight` (`Uniforms.cursor_comet`), so the block turns
    /// into the comet as it sets out and back into the block before it
    /// lands. A move of one row or less, such as typing or a new line,
    /// has no comet; a move of two rows or more has the full comet.
    pub const Comet = struct {
        /// The centers of the head and the tail, in grid pixels.
        head: [2]f32,
        tail: [2]f32,
        head_radius: f32,
        tail_radius: f32,
        /// 0 is the rect and 1 the comet.
        weight: f32,
        /// Where the tail is from the head at full weight.
        body: [2]f32,

        /// The fraction of the glide that the tail is behind the head.
        pub const lag: f64 = 0.3;
        /// The longest the body gets, head center to tail center, in
        /// cell heights.
        pub const max_length: f32 = 2.5;
        /// The tail's radius over the head's.
        pub const tail_ratio: f32 = 0.5;
        /// The fraction of the glide in which the rect turns into the
        /// comet, and the fraction from which it turns back.
        pub const grow_until: f64 = 0.1;
        pub const settle_from: f64 = 0.7;

        /// What a retarget carries into the next glide: where the tail is
        /// from the head at full weight, and the weight. The new glide
        /// sets out from the head, so the comet goes on with no jump.
        pub const Carry = struct {
            tail: [2]f32 = .{ 0, 0 },
            weight: f32 = 0,
        };

        fn carry(self: Comet) Carry {
            return .{ .tail = self.body, .weight = self.weight };
        }

        /// The comet `elapsed_s` into a glide from `from` to `to`, or null
        /// where the cursor is its rect: at rest, as it sets out and lands,
        /// and for a short move. `carried` is what the glide before it left.
        fn at(from: [4]f32, to: [4]f32, elapsed_s: f64, cell_h: f32, carried: Carry) ?Comet {
            const t = std.math.clamp(elapsed_s / duration_s, 0.0, 1.0);
            if (t >= 1 or cell_h <= 0) return null;

            const from_c = center(from);
            const to_c = center(to);
            const d: [2]f32 = .{ to_c[0] - from_c[0], to_c[1] - from_c[1] };
            const amount = std.math.clamp(@sqrt(d[0] * d[0] + d[1] * d[1]) / cell_h - 1.0, 0.0, 1.0);
            const grow: f32 = @floatCast(smoothstep(0, grow_until, t));
            const settle: f32 = @floatCast(1.0 - smoothstep(settle_from, 1, t));
            const weight = (carried.weight + (amount - carried.weight) * grow) * settle;
            if (weight <= 0) return null;

            // The head is on the glide's rect, the tail where the head was
            // `lag` ago. A carried tail joins that path within `lag`. The
            // body gets shorter with the cube of the weight, so the body
            // is gone before the comet turns back into the block. A body
            // mixed with the block draws a sharp point.
            const rect = rectAt(from, to, elapsed_s);
            const head = center(rect);
            const behind: f32 = @floatCast(ease(@max(t - lag, 0)));
            const fade: f32 = @floatCast(1.0 - ease(@min(t / lag, 1)));
            var v: [2]f32 = undefined;
            for (&v, from_c, d, carried.tail, head) |*out, c, step_d, off, h| {
                out.* = c + step_d * behind + off * fade - h;
            }
            const len = @sqrt(v[0] * v[0] + v[1] * v[1]);
            const max_len = max_length * cell_h;
            const scale = if (len > max_len) max_len / len else 1;
            const body: [2]f32 = .{ v[0] * scale, v[1] * scale };
            const shown = weight * weight * weight;

            const head_radius = @sqrt(rect[2] * rect[3] / std.math.pi);
            return .{
                .head = head,
                .tail = .{ head[0] + body[0] * shown, head[1] + body[1] * shown },
                .head_radius = head_radius,
                .tail_radius = head_radius * tail_ratio,
                .weight = weight,
                .body = body,
            };
        }

        fn smoothstep(edge0: f64, edge1: f64, x: f64) f64 {
            const s = std.math.clamp((x - edge0) / (edge1 - edge0), 0.0, 1.0);
            return s * s * (3.0 - 2.0 * s);
        }
    };
};

test "CursorGlide comet flies a long move head first and lands as the block" {
    const testing = std.testing;
    const h: f32 = 20;
    const from: [4]f32 = .{ 0, 0, 10, 20 };
    const to: [4]f32 = .{ 400, 0, 10, 20 };
    const d = CursorGlide.duration_s;

    // It sets out as the block and lands as the block.
    try testing.expect(CursorGlide.Comet.at(from, to, 0, h, .{}) == null);
    try testing.expect(CursorGlide.Comet.at(from, to, d, h, .{}) == null);
    try testing.expect(CursorGlide.Comet.at(from, to, 10, h, .{}) == null);

    // On the way the head is on the glide's rect, with the block's
    // area, and the tail is behind it on the row, smaller, never past
    // the start and never more than the longest body. As the comet turns
    // back into the block, its body gets shorter.
    var longest: f32 = 0;
    var i: usize = 1;
    while (i < 20) : (i += 1) {
        const t = d * @as(f64, @floatFromInt(i)) / 20.0;
        const c = CursorGlide.Comet.at(from, to, t, h, .{}).?;
        const rect = CursorGlide.rectAt(from, to, t);
        try testing.expectApproxEqAbs(rect[0] + 5, c.head[0], 0.001);
        try testing.expectEqual(@as(f32, 10), c.head[1]);
        try testing.expectEqual(@as(f32, 10), c.tail[1]);
        try testing.expectApproxEqAbs(@as(f32, 200), std.math.pi * c.head_radius * c.head_radius, 0.01);
        try testing.expectApproxEqAbs(c.head_radius / 2, c.tail_radius, 0.001);
        try testing.expect(c.tail[0] <= c.head[0] and c.tail[0] >= 5);
        try testing.expect(c.head[0] - c.tail[0] <= CursorGlide.Comet.max_length * h + 0.001);
        try testing.expect(c.weight > 0 and c.weight <= 1);
        longest = @max(longest, c.head[0] - c.tail[0]);
    }
    try testing.expectApproxEqAbs(CursorGlide.Comet.max_length * h, longest, 0.001);

    // Full from a tenth of the glide to seven tenths, then it goes back.
    try testing.expectApproxEqAbs(@as(f32, 1), CursorGlide.Comet.at(from, to, d * 0.1, h, .{}).?.weight, 0.0001);
    try testing.expectApproxEqAbs(@as(f32, 1), CursorGlide.Comet.at(from, to, d * 0.7, h, .{}).?.weight, 0.0001);
    const late = CursorGlide.Comet.at(from, to, d * 0.95, h, .{}).?;
    try testing.expect(late.weight < 0.1);
    try testing.expect(late.head[0] - late.tail[0] < 0.1 * CursorGlide.Comet.max_length * h);

    // Moving the other way is the mirror image.
    const ahead = CursorGlide.Comet.at(from, to, d * 0.3, h, .{}).?;
    const back = CursorGlide.Comet.at(to, from, d * 0.3, h, .{}).?;
    try testing.expectApproxEqAbs(ahead.head[0] - ahead.tail[0], back.tail[0] - back.head[0], 0.001);
}

test "CursorGlide comet is long enough to see and points the way it moves" {
    const testing = std.testing;
    const h: f32 = 20;
    const from: [4]f32 = .{ 0, 0, 10, 20 };
    const d = CursorGlide.duration_s;

    // A jump of three rows: at a 60 fps frame a third of the way in,
    // the body is more than a row and a half.
    const rows3 = CursorGlide.Comet.at(from, .{ 0, 60, 10, 20 }, d * 0.3, h, .{}).?;
    try testing.expect(rows3.head[1] - rows3.tail[1] > 1.5 * h);
    try testing.expectEqual(rows3.head[0], rows3.tail[0]);

    // A long diagonal jump (27 rows, 95 columns) is a comet along the
    // diagonal, at its longest for most of the glide.
    const to: [4]f32 = .{ 950, 540, 10, 20 };
    var i: usize = 1;
    while (i <= 5) : (i += 1) {
        const t = d * @as(f64, @floatFromInt(i)) / 8.0;
        const c = CursorGlide.Comet.at(from, to, t, h, .{}).?;
        const vx = c.head[0] - c.tail[0];
        const vy = c.head[1] - c.tail[1];
        try testing.expectApproxEqAbs(CursorGlide.Comet.max_length * h, @sqrt(vx * vx + vy * vy), 0.001);
        try testing.expectApproxEqAbs(@as(f32, 950.0 / 540.0), vx / vy, 0.001);
    }

    // Typing, two columns and a new line: no comet at all.
    for ([_][4]f32{ .{ 10, 0, 10, 20 }, .{ 20, 0, 10, 20 }, .{ 0, 20, 10, 20 } }) |near| {
        i = 0;
        while (i <= 10) : (i += 1) {
            const t = d * @as(f64, @floatFromInt(i)) / 10.0;
            try testing.expect(CursorGlide.Comet.at(from, near, t, h, .{}) == null);
        }
    }

    // A move of one and a half rows has half the weight.
    const half = CursorGlide.Comet.at(from, .{ 0, 30, 10, 20 }, d * 0.5, h, .{}).?;
    try testing.expectApproxEqAbs(@as(f32, 0.5), half.weight, 0.001);
}

test "CursorGlide comet goes on through a retarget with no jump" {
    const testing = std.testing;
    const h: f32 = 20;
    const t0: std.Io.Timestamp = .now(testing.io, .awake);

    // A held key: a new target every 33 ms, each one 100 px on.
    var glide: CursorGlide = .resting(.{ 0, 0 }, .{ 0, 0, 10, 20 });
    glide.block = true;
    var x: f32 = 0;
    var last: ?CursorGlide.Comet = null;
    var repeats: usize = 0;
    while (repeats < 20) : (repeats += 1) {
        x += 100;
        glide.retarget(.{ 0, 0 }, .{ x, 0, 10, 20 }, t0);
        // The first frame of the new glide is the last frame of the old.
        if (last) |before| {
            _ = glide.advance(0, h);
            const now = glide.comet.?;
            for (0..2) |k| {
                try testing.expectApproxEqAbs(before.head[k], now.head[k], 0.001);
                try testing.expectApproxEqAbs(before.tail[k], now.tail[k], 0.001);
            }
            try testing.expectApproxEqAbs(before.weight, now.weight, 0.001);
        }
        _ = glide.advance(0.033, h);
        last = glide.comet.?;
        try testing.expect(last.?.head[0] - last.?.tail[0] <= CursorGlide.Comet.max_length * h + 0.001);
    }

    // It lands on the last target as the block.
    try testing.expectEqual([4]f32{ x, 0, 10, 20 }, glide.advance(1, h));
    try testing.expect(glide.comet == null);
    try testing.expect(!glide.inFlight());

    // Typing right after a jump: the comet goes on into the short move
    // with no jump, and is the block when it lands.
    glide.retarget(.{ 0, 0 }, .{ 0, 0, 10, 20 }, t0);
    _ = glide.advance(0.033, h);
    const before = glide.comet.?;
    const typed: [4]f32 = .{ glide.current[0] - 10, 0, 10, 20 };
    glide.retarget(.{ 0, 0 }, typed, t0);
    _ = glide.advance(0, h);
    const now = glide.comet.?;
    for (0..2) |k| {
        try testing.expectApproxEqAbs(before.head[k], now.head[k], 0.001);
        try testing.expectApproxEqAbs(before.tail[k], now.tail[k], 0.001);
    }
    try testing.expectApproxEqAbs(before.weight, now.weight, 0.001);
    _ = glide.advance(CursorGlide.duration_s * 0.5, h);
    try testing.expect(glide.comet == null);
    try testing.expectEqual(typed, glide.advance(1, h));
    try testing.expect(glide.comet == null);
}

test "CursorGlide comet is for a block cursor only and needs cursor-morph" {
    const testing = std.testing;
    const h: f32 = 20;
    const t0: std.Io.Timestamp = .now(testing.io, .awake);

    // A bar and an underline glide as their rect, with no comet.
    for ([_][4]f32{ .{ 0, 0, 2, 20 }, .{ 0, 18, 10, 2 } }) |rect| {
        var glide: CursorGlide = .resting(.{ 0, 0 }, rect);
        glide.retarget(.{ 0, 0 }, .{ rect[0] + 400, rect[1] + 200, rect[2], rect[3] }, t0);
        _ = glide.advance(CursorGlide.duration_s * 0.3, h);
        try testing.expect(glide.comet == null);
    }

    // A block has one, but not without `cursor-morph`.
    var glide: CursorGlide = .resting(.{ 0, 0 }, .{ 0, 0, 10, 20 });
    glide.block = true;
    glide.retarget(.{ 0, 0 }, .{ 400, 200, 10, 20 }, t0);
    _ = glide.advance(CursorGlide.duration_s * 0.3, null);
    try testing.expect(glide.comet == null);
    _ = glide.advance(CursorGlide.duration_s * 0.3, h);
    try testing.expect(glide.comet != null);
}

test "CursorGlide eases out from where it is and lands exactly" {
    const testing = std.testing;
    const from: [4]f32 = .{ 0, 0, 10, 20 };
    const to: [4]f32 = .{ 100, 40, 10, 20 };

    // Nothing moved yet; everything moved at the end; exact landing.
    try testing.expectEqual(from, CursorGlide.rectAt(from, to, 0));
    try testing.expectEqual(to, CursorGlide.rectAt(from, to, CursorGlide.duration_s));
    try testing.expectEqual(to, CursorGlide.rectAt(from, to, 10));

    // Ease-out: past half the time it is well past half the distance.
    const mid = CursorGlide.rectAt(from, to, CursorGlide.duration_s / 2);
    try testing.expect(mid[0] > 80 and mid[0] < 100);
    try testing.expect(mid[1] > 32 and mid[1] < 40);

    // A resting cursor retargeted to the same rect stays at rest.
    var glide: CursorGlide = .resting(.{ 0, 0 }, from);
    const t0: std.Io.Timestamp = .now(testing.io, .awake);
    glide.retarget(.{ 0, 0 }, from, t0);
    try testing.expect(!glide.inFlight());

    // Retargeted elsewhere it sets out from the rect it was drawing, so a
    // second retarget mid-glide starts from the eased position.
    glide.retarget(.{ 10, 2 }, to, t0);
    try testing.expect(glide.inFlight());
    try testing.expectEqual(from, glide.from);
    glide.current = mid;
    glide.retarget(.{ 0, 0 }, from, t0);
    try testing.expectEqual(mid, glide.from);
    try testing.expectEqual(from, glide.to);
}

test "CursorGlide trails a long move from its tail to the drawn head" {
    const testing = std.testing;
    const cell_h: f32 = 20;
    const from: [4]f32 = .{ 0, 0, 10, cell_h };
    const t0: std.Io.Timestamp = .now(testing.io, .awake);

    // At rest there is no streak; nor for a move of a cell or two.
    var glide: CursorGlide = .resting(.{ 0, 0 }, from);
    try testing.expect(glide.trail(cell_h) == null);
    glide.retarget(.{ 2, 0 }, .{ 20, 0, 10, cell_h }, t0);
    glide.progress = 0.25;
    try testing.expect(glide.trail(cell_h) == null);

    // A long move: early on the tail is still at the start and the head
    // is wherever the cursor is drawn, at near-full opacity.
    glide = .resting(.{ 0, 0 }, from);
    glide.retarget(.{ 10, 2 }, .{ 100, 40, 10, cell_h }, t0);
    glide.progress = 0.25;
    glide.current = .{ 50, 20, 10, cell_h };
    const early = glide.trail(cell_h).?;
    try testing.expectEqual([2]f32{ 5, 10 }, early.from);
    try testing.expectEqual([2]f32{ 55, 30 }, early.to);
    try testing.expectEqual([2]f32{ 5, 10 }, early.half_size);
    try testing.expect(early.opacity > 0.4 and early.opacity < 0.5);

    // Past the lag the tail follows, and at the end everything has faded.
    glide.progress = 0.75;
    const late = glide.trail(cell_h).?;
    try testing.expect(late.from[0] > 5 and late.from[0] < 105);
    glide.progress = 1;
    try testing.expect(glide.trail(cell_h).?.opacity == 0);
}

fn PresentedRegions(comptime slots: usize) type {
    return struct {
        const Self = @This();
        const RegionShifts = terminal.RenderState.RegionShifts;

        mutex: std.Io.Mutex = .init,
        presented: RegionShifts = .{},
        presented_zoom: renderer.Zoom.View = .identity,
        frames: [slots]Frame = @splat(.{}),

        const Frame = struct {
            /// The target it was drawn to, as the graphics API names it
            /// (`targetIdentity`), or 0 where the API can't say.
            target: usize = 0,
            shifts: RegionShifts = .{},
            zoom: renderer.Zoom.View = .identity,
        };

        /// A frame was drawn to `target` in swap chain slot `slot` with
        /// these offsets and this zoom.
        pub fn drew(
            self: *Self,
            io: std.Io,
            slot: usize,
            target: usize,
            shifts: RegionShifts,
            zoom: renderer.Zoom.View,
        ) void {
            self.mutex.lockUncancelable(io);
            defer self.mutex.unlock(io);
            // A rebuilt swap chain can reuse a released target's name; only
            // the frame drawn last answers to it.
            if (target != 0) for (&self.frames) |*frame| {
                if (frame.target == target) frame.target = 0;
            };
            self.frames[slot] = .{ .target = target, .shifts = shifts, .zoom = zoom };
        }

        /// The terminal scrolled these regions after every frame drawn so
        /// far, the one on screen included.
        pub fn scrolled(
            self: *Self,
            io: std.Io,
            scrolls: []const terminal.Screen.RegionScroll,
            cell_height: f64,
        ) void {
            self.mutex.lockUncancelable(io);
            defer self.mutex.unlock(io);
            for (scrolls) |scroll| {
                self.presented.addScroll(scroll, cell_height);
                for (&self.frames) |*frame| frame.shifts.addScroll(scroll, cell_height);
            }
        }

        /// The frame last drawn into `slot` has been presented.
        pub fn present(self: *Self, io: std.Io, slot: usize) void {
            self.mutex.lockUncancelable(io);
            defer self.mutex.unlock(io);
            self.presented = self.frames[slot].shifts;
            self.presented_zoom = self.frames[slot].zoom;
        }

        /// The offsets of the frame on screen: the one drawn to `shown`,
        /// the target the graphics API says it is showing, when that is
        /// known, and otherwise the frame presented last.
        ///
        /// On macOS the layer's contents change on the main thread while a
        /// frame is presented from the GPU's completion thread, so the
        /// frame presented last can be a frame ahead of the one a
        /// main-thread hit test sees, or a frame behind; the layer itself
        /// never is.
        pub fn get(self: *Self, io: std.Io, shown: usize) RegionShifts {
            self.mutex.lockUncancelable(io);
            defer self.mutex.unlock(io);
            if (shown != 0) for (self.frames) |frame| {
                if (frame.target == shown) return frame.shifts;
            };
            return self.presented;
        }

        /// The zoom of the frame on screen, found as `get` finds its
        /// offsets.
        pub fn getZoom(self: *Self, io: std.Io, shown: usize) renderer.Zoom.View {
            self.mutex.lockUncancelable(io);
            defer self.mutex.unlock(io);
            if (shown != 0) for (self.frames) |frame| {
                if (frame.target == shown) return frame.zoom;
            };
            return self.presented_zoom;
        }
    };
}

/// The render targets of the swap chain that hold no frame that anything
/// reads, so the system can take their memory (on macOS, a volatile
/// IOSurface). Each target is a full-size frame: on a 6K display a
/// full-screen surface keeps three targets of 68 MB each. While the
/// surface is idle, only the target on screen holds a frame that
/// something reads (Core Animation, and an embedder that reads the layer).
///
/// A target is idle when it drew no frame for `idle_ns`, it is not the
/// target of the newest frame, the GPU completed its frame, and the layer
/// does not show it. A frame clears its target before it draws, so a draw
/// to an idle target only has to make it nonvolatile again (`draw`).
///
/// A blinking cursor draws a frame about each 600 ms, round the slots, so
/// each slot draws each 1.8 s: one or two slots stay idle between draws.
fn IdleTargets(comptime slots: usize) type {
    return struct {
        const Self = @This();

        /// A target that drew no frame for this long can be idle.
        pub const idle_ns: u64 = std.time.ns_per_s;

        /// When each slot last drew a frame, in nanoseconds on the awake
        /// clock, or null when it drew no frame.
        drawn_at: [slots]?u64 = @splat(null),
        /// The slots that are idle (volatile) now.
        idle: [slots]bool = @splat(false),
        /// The slot of the newest frame, or null before the first frame.
        last: ?usize = null,

        pub const Mark = struct {
            /// The slots to make volatile now.
            idle: [slots]bool = @splat(false),
            /// Nanoseconds until `mark` can find another idle slot, or null
            /// when no slot can become idle until a frame draws.
            next_ns: ?u64 = null,
        };

        /// A frame draws to `slot` at `now`. Returns true when the slot was
        /// idle: make its target nonvolatile before the frame draws.
        pub fn draw(self: *Self, slot: usize, now: u64) bool {
            const was_idle = self.idle[slot];
            self.idle[slot] = false;
            self.drawn_at[slot] = now;
            self.last = slot;
            return was_idle;
        }

        /// Find the slots that become idle at `now` and record them as idle.
        /// `shown` is the slot of the target that the layer shows, or null
        /// when the layer shows no target of this swap chain. `in_flight` is
        /// the count of frames that the GPU did not complete. Frames complete
        /// in the order they draw, so these are the newest frames.
        pub fn mark(self: *Self, now: u64, shown: ?usize, in_flight: usize) Mark {
            var result: Mark = .{};
            const last = self.last orelse return result;
            for (0..slots) |slot| {
                if (self.idle[slot]) continue;
                if (shown == slot) continue;
                const drawn_at = self.drawn_at[slot] orelse continue;

                // How many frames drew after the frame of this slot. The
                // newest frame is 0. Slots draw in turn.
                const age = (last + slots - slot) % slots;
                if (age == 0) continue;

                const deadline = drawn_at + idle_ns;
                const wait: u64 = if (now < deadline)
                    // Not idle for long enough yet.
                    deadline - now
                else if (age < in_flight)
                    // The GPU still draws this frame. This is not
                    // expected after `idle_ns`; try again later.
                    idle_ns
                else {
                    self.idle[slot] = true;
                    result.idle[slot] = true;
                    continue;
                };
                result.next_ns = @min(result.next_ns orelse wait, wait);
            }
            return result;
        }
    };
}

/// Keeps a frame from a target that is still on screen.
///
/// The GPU completes a frame before the target of that frame is on screen,
/// and the swap chain then takes the slot as free. When the main thread or the
/// window server is late, the turn can come to the target that the screen
/// shows. A frame that draws to it changes the picture on screen before its
/// own time, apart from all that an embedder shows with the old picture. So
/// the frame waits, and a later draw has it.
///
/// The wait has an end, because a target can stay on the layer for good: the
/// layer refuses a frame of another size.
const TargetWait = struct {
    /// The longest time that a frame waits.
    pub const limit_ns: u64 = 100 * std.time.ns_per_ms;

    /// When the frame began to wait, in nanoseconds on the awake clock, or
    /// null when no frame waits.
    since: ?u64 = null,

    /// Whether the frame must wait at `now`. `on_screen` tells whether the
    /// screen can show its target.
    pub fn wait(self: *TargetWait, on_screen: bool, now: u64) bool {
        if (on_screen) {
            const since = self.since orelse now;
            if (now -| since < limit_ns) {
                self.since = since;
                return true;
            }
        }
        self.since = null;
        return false;
    }
};

/// Create a renderer type with the provided graphics API wrapper.
///
/// The graphics API wrapper must provide the interface outlined below.
/// Specific details for the interfaces are documented on the existing
/// implementations (`Metal` and `OpenGL`).
///
/// Hierarchy of graphics abstractions:
///
/// [ GraphicsAPI ] - Responsible for configuring the runtime surface
///    |     |        and providing render `Target`s that draw to it,
///    |     |        as well as `Frame`s and `Pipeline`s.
///    |     V
///    | [ Target ] - Represents an abstract target for rendering, which
///    |              could be a surface directly but is also used as an
///    |              abstraction for off-screen frame buffers.
///    V
/// [ Frame ] - Represents the context for drawing a given frame,
///    |        provides `RenderPass`es for issuing draw commands
///    |        to, and reports the frame health when complete.
///    V
/// [ RenderPass ] - Represents a render pass in a frame, consisting of
///   :              one or more `Step`s applied to the same target(s),
/// [ Step ] - - - - each describing the input buffers and textures and
///   :              the vertex/fragment functions and geometry to use.
///   :_ _ _ _ _ _ _ _ _ _/
///   v
/// [ Pipeline ] - Describes a vertex and fragment function to be used
///                for a `Step`; the `GraphicsAPI` is responsible for
///                these and they should be constructed and cached
///                ahead of time.
///
/// [ Buffer ] - An abstraction over a GPU buffer.
///
/// [ Texture ] - An abstraction over a GPU texture.
///
/// [ ExportedFrame ] - A finished frame ready to be consumed by the apprt
///                     in case that the frame needs to be composited with
///                     UI elements by the graphical toolkit manually.
///
pub fn Renderer(comptime GraphicsAPI: type) type {
    return struct {
        const Self = @This();

        pub const API = GraphicsAPI;

        pub const ExportedFrame = if (@hasDecl(GraphicsAPI, "ExportedFrame")) GraphicsAPI.ExportedFrame else void;

        /// Whether +Y is down in the coordinate space of exported
        /// frames. Apprts use this to orient frames when presenting.
        pub const custom_shader_y_is_down = GraphicsAPI.custom_shader_y_is_down;

        const Target = GraphicsAPI.Target;
        const Buffer = GraphicsAPI.Buffer;
        const Sampler = GraphicsAPI.Sampler;
        const Texture = GraphicsAPI.Texture;
        const RenderPass = GraphicsAPI.RenderPass;

        const shaderpkg = GraphicsAPI.shaders;
        const Shaders = shaderpkg.Shaders;

        /// Allocator that can be used
        alloc: std.mem.Allocator,

        /// This mutex must be held whenever any state used in `drawFrame` is
        /// being modified, and also when it's being accessed in `drawFrame`.
        draw_mutex: std.Io.Mutex = .init,

        /// The configuration we need derived from the main config.
        config: DerivedConfig,

        /// The mailbox for communicating with the window.
        surface_mailbox: apprt.surface.Mailbox,

        /// The latest exported frame ready to be consumed by an apprt
        /// who needs to manually composite the frame with UI elements.
        /// Previously exported frames are released when a new frame is
        /// exported and pushed onto the queue.
        ///
        /// Unused if the renderer does not need to export frames to
        /// present its rendered frame.
        latest_frame: LatestFrame = .{},

        /// Current font metrics defining our grid.
        grid_metrics: font.Metrics,

        /// The size of everything.
        size: renderer.Size,

        /// True if the window is focused
        focused: bool,

        /// True if the window is visible.
        visible: bool,

        /// Flag to indicate that our focus state changed for custom
        /// shaders to update their state.
        custom_shader_focused_changed: bool = false,

        /// The most recent scrollbar state. We use this as a cache to
        /// determine if we need to notify the apprt that there was a
        /// scrollbar change.
        scrollbar: terminal.Scrollbar,
        scrollbar_dirty: bool,

        /// Tracks the last bottom-right pin of the screen to detect new output.
        /// When the final line changes (node or y differs), new content was added.
        /// Used for scroll-to-bottom on output feature.
        last_bottom_node: ?usize,
        last_bottom_y: terminal.size.CellCountInt,

        /// The most recent viewport matches so that we can render search
        /// matches in the visible frame. This is provided asynchronously
        /// from the search thread so we have the dirty flag to also note
        /// if we need to rebuild our cells to include search highlights.
        ///
        /// Note that the selections MAY BE INVALID (point to PageList nodes
        /// that do not exist anymore). These must be validated prior to use.
        search_matches: ?renderer.Message.SearchMatches,
        search_selected_match: ?renderer.Message.SearchMatch,
        search_matches_dirty: bool,

        /// The current set of cells to render. This is rebuilt on every frame
        /// but we keep this around so that we don't reallocate. Each set of
        /// cells goes into a separate shader.
        cells: cellpkg.Contents,

        /// Set to true after rebuildCells is called. This can be used
        /// to determine if any possible changes have been made to the
        /// cells for the draw call.
        cells_rebuilt: bool = false,

        /// Set to true after the Kitty image placements are rebuilt. Like
        /// `cells_rebuilt`, this means the next frame must be drawn. This
        /// matters when the images change but no cell does, for example
        /// when a program places an image.
        images_rebuilt: bool = false,

        /// Region scroll animations in flight (see `RegionAnim`), the
        /// scrolls drained from the terminal that they have yet to take
        /// in, and the clock the shifts decay against. `region_anim_screen`
        /// is the screen they were recorded on; a switch drops them.
        region_anims: std.ArrayListUnmanaged(RegionAnim) = .empty,
        pending_region_scrolls: std.ArrayListUnmanaged(terminal.Screen.RegionScroll) = .empty,
        region_anim_tick: ?std.Io.Timestamp = null,
        region_anim_screen: ?terminal.ScreenSet.Key = null,

        /// The clock a `smooth-scroll-rows` viewport move eases against
        /// (`decayViewportScroll`); null while none is in flight.
        viewport_anim_tick: ?std.Io.Timestamp = null,

        /// The region scroll animations of the frame on screen, for the
        /// surface to undo when it turns a pointer into a row (see
        /// `regionShifts`).
        presented_regions: PresentedRegions(SwapChain.buf_count) = .{},

        /// The render targets that the system can take the memory of
        /// while the surface is idle (see `IdleTargets`). Used only where
        /// the graphics API has volatile targets (`purgeable_targets`).
        idle_targets: IdleTargets(SwapChain.buf_count) = .{},

        /// The frame that waits for its target to leave the screen. Used
        /// only where the graphics API can tell that (`tracks_screen`).
        target_wait: TargetWait = .{},

        /// The focused cursor's motion under `smooth-cursor` or
        /// `cursor-trail` (see `CursorGlide`): null until a cursor has been
        /// placed, and whether this frame's cells put a cursor there for
        /// the shaders to draw from it. The rect and the trail are written
        /// into the uniforms every drawn frame (`tickCursorGlide`).
        cursor_glide: ?CursorGlide = null,
        cursor_glide_shown: bool = false,

        /// What is uploaded to the GPU while ghost rows exist: the live
        /// background cells followed by one row per ghost, and the ghost
        /// glyphs re-addressed to grid rows past the live grid. Rebuilt
        /// whenever the animations change; empty otherwise.
        ghost_bg_upload: std.ArrayListUnmanaged(shaderpkg.CellBg) = .empty,
        ghost_fg_upload: std.ArrayListUnmanaged(shaderpkg.CellText) = .empty,
        fg_upload_lists: std.ArrayListUnmanaged(std.ArrayListUnmanaged(shaderpkg.CellText)) = .empty,

        /// The current GPU uniform values.
        uniforms: shaderpkg.Uniforms,

        /// Custom shader uniform values.
        custom_shader_uniforms: shadertoy.Uniforms,

        /// Timestamp we rendered out first frame.
        ///
        /// This is used when updating custom shader uniforms.
        first_frame_time: ?std.Io.Timestamp = null,

        /// Timestamp when we rendered out more recent frame.
        ///
        /// This is used when updating custom shader uniforms.
        last_frame_time: ?std.Io.Timestamp = null,

        /// The font structures.
        font_grid: *font.SharedGrid,
        font_shaper: font.Shaper,
        font_shaper_cache: font.ShaperCache,

        /// The zoom of the picture as drawn (`renderer.Zoom.view`), from
        /// the request in the render state at each frame. Layout, shaping
        /// and every position in the cells stay on `font_grid`; the
        /// shaders apply the zoom last.
        zoom_view: renderer.Zoom.View = .identity,

        /// The glyphs of a zoomed picture: a grid at the font size times
        /// the zoom, with whole-pixel cells, that renders the glyphs that
        /// `font_grid` shaped. Null at 1x. Null while zoomed too, if it
        /// could not be built: the base glyphs are then drawn scaled and
        /// soft.
        zoom_glyphs: ?*ZoomGlyphs = null,

        /// The scale at which `zoom_glyphs` could not be built, so that it
        /// is not tried again at each frame.
        zoom_glyphs_failed: f64 = 1,

        /// The number of frames that must still copy the atlas textures,
        /// after the grid that renders glyphs changed (`resetAtlasStamps`).
        /// The next draws copy them even when the atlas did not change, so
        /// that each frame texture takes the size of the new atlas. While
        /// this is not zero, `animationWake` asks for draws, so that an
        /// idle frame does not keep a zoomed texture.
        atlas_resync_frames: u8 = 0,

        /// The images that we may render.
        images: ImageState = .empty,

        /// Background image, if we have one.
        bg_image: ?imagepkg.Image = null,
        /// Set whenever the background image changes, signalling
        /// that the new background image needs to be uploaded to
        /// the GPU.
        ///
        /// This is initialized as true so that we load the image
        /// on renderer initialization, not just on config change.
        bg_image_changed: bool = true,
        /// Background image vertex buffer.
        bg_image_buffer: shaderpkg.BgImage,
        /// This value is used to force-update the swap chain copy
        /// of the background image buffer whenever we change it.
        bg_image_buffer_modified: usize = 0,

        /// Graphics API state.
        api: GraphicsAPI,

        /// The display link that paces drawing to the display's refresh
        /// rate. It is created lazily on the render thread the first
        /// time `syncDisplayLink` runs, and stays null if vsync is
        /// disabled or creation failed. This is void on platforms
        /// without a display link.
        ///
        /// The link is only ever started and stopped on the main thread.
        /// See `renderer/DisplayLink.zig` for why that matters.
        display_link: if (DisplayLink != void) ?*DisplayLink else void =
            if (DisplayLink != void) null else {},

        /// Health of the most recently completed frame.
        health: std.atomic.Value(Health) = .{ .raw = .healthy },

        /// Health of how well the apprt can present our frames.
        ///
        /// This is separate from `health` because a renderer
        /// can produce healthy frames that the apprt can't present.
        presentation_health: std.atomic.Value(Health) = .{ .raw = .healthy },

        /// True when we have a graphics context that can create GPU
        /// resources. Creating any GPU resource while this is false is invalid.
        display_realized: bool = true,

        /// Our swap chain (multiple buffering). Null when it has
        /// been released, either because the surface is hidden
        /// (`releaseGpuResources`) or because the display is
        /// unrealized. Rebuilt on the next `drawFrame`.
        swap_chain: ?SwapChain,

        /// This value is used to force-update swap chain targets in the
        /// event of a config change that requires it (such as blending mode).
        target_config_modified: usize = 0,

        /// If something happened that requires us to reinitialize our shaders,
        /// this is set to true so that we can do that whenever possible.
        reinitialize_shaders: bool = false,

        /// Whether or not we have custom shaders.
        has_custom_shaders: bool = false,

        /// Our shader pipelines.
        shaders: Shaders,

        /// The render state we update per loop.
        terminal_state: terminal.RenderState = .empty,

        /// The number of frames since the last terminal state reset.
        /// We reset the terminal state after ~100,000 frames (about 10 to
        /// 15 minutes at 120Hz) to prevent wasted memory buildup from
        /// a large screen.
        terminal_state_frame_count: usize = 0,

        /// Our overlay state, if any.
        overlay: ?Overlay = null,

        /// The base timestamp for the Kitty graphics animation clock.
        /// Animation frame timing is expressed as milliseconds since
        /// this instant. Set on the first frame update that observes
        /// Kitty images.
        kitty_animation_clock: ?std.Io.Timestamp = null,

        /// When the next Kitty animation frame is due, in
        /// milliseconds on the animation clock, from the most recent
        /// frame update. Null when no running animation needs a
        /// wakeup.
        kitty_animation_next_ms: ?u64 = null,

        const HighlightTag = enum(u8) {
            search_match,
            search_match_selected,
        };
        /// Swap chain which maintains multiple copies of the state needed to
        /// render a frame, so that we can start building the next frame while
        /// the previous frame is still being processed on the GPU.
        const SwapChain = struct {
            // The count of buffers we use for double/triple buffering.
            // If this is one then we don't do any double+ buffering at all.
            // This is comptime because there isn't a good reason to change
            // this at runtime and there is a lot of complexity to support it.
            const buf_count = GraphicsAPI.swap_chain_count;

            /// `buf_count` structs that can hold the
            /// data needed by the GPU to draw a frame.
            frames: [buf_count]FrameState,
            /// Index of the most recently used frame state struct.
            frame_index: std.math.IntFittingRange(0, buf_count) = 0,
            /// Semaphore that we wait on to make sure we have an available
            /// frame state struct so we can start working on a new frame.
            frame_sema: std.Io.Semaphore = .{ .permits = buf_count },
            /// The count of frames that are drawing: from `nextFrame` to
            /// `releaseFrame`. The GPU completion handler releases frames,
            /// so this is atomic.
            in_flight: std.atomic.Value(usize) = .init(0),

            pub fn init(api: GraphicsAPI, custom_shaders: bool) !SwapChain {
                var result: SwapChain = .{ .frames = undefined };

                // Initialize all of our frame state.
                for (&result.frames) |*frame| {
                    frame.* = try FrameState.init(api, custom_shaders);
                }

                return result;
            }

            pub fn deinit(self: *SwapChain) void {
                // Wait for all of our inflight draws to complete
                // so that we can cleanly deinit our GPU state.
                for (0..buf_count) |_| self.frame_sema.waitUncancelable(
                    global.io(),
                );
                for (&self.frames) |*frame| frame.deinit();
            }

            /// The frame state that `nextFrame` gives next. The GPU can
            /// still draw to it.
            pub fn peekFrame(self: *SwapChain) *FrameState {
                return &self.frames[(self.frame_index + 1) % buf_count];
            }

            /// Get the next frame state to draw to. This will wait on the
            /// semaphore to ensure that the frame is available. This must
            /// always be paired with a call to releaseFrame.
            pub fn nextFrame(self: *SwapChain) *FrameState {
                self.frame_sema.waitUncancelable(global.io());
                _ = self.in_flight.fetchAdd(1, .acq_rel);
                self.frame_index = (self.frame_index + 1) % buf_count;
                return &self.frames[self.frame_index];
            }

            /// This should be called when the frame has completed drawing.
            pub fn releaseFrame(self: *SwapChain) void {
                _ = self.in_flight.fetchSub(1, .acq_rel);
                self.frame_sema.post(global.io());
            }
        };

        /// State we need duplicated for every frame. Any state that could be
        /// in a data race between the GPU and CPU while a frame is being drawn
        /// should be in this struct.
        ///
        /// While a draw is in-process, we "lock" the state (via a semaphore)
        /// and prevent the CPU from updating the state until our graphics API
        /// reports that the frame is complete.
        ///
        /// This is used to implement double/triple buffering.
        const FrameState = struct {
            uniforms: UniformBuffer,
            cells: CellTextBuffer,
            cells_bg: CellBgBuffer,

            grayscale: Texture,
            grayscale_modified: usize = 0,
            color: Texture,
            color_modified: usize = 0,

            target: Target,
            /// See property of same name on Renderer for explanation.
            target_config_modified: usize = 0,

            /// Buffer with the vertex data for our background image.
            ///
            /// TODO: Make this an optional and only create it
            ///       if we actually have a background image.
            bg_image_buffer: BgImageBuffer,
            /// See property of same name on Renderer for explanation.
            bg_image_buffer_modified: usize = 0,

            /// Custom shader state, this is null if we have no custom shaders.
            custom_shader_state: ?CustomShaderState = null,

            const UniformBuffer = Buffer(shaderpkg.Uniforms);
            const CellBgBuffer = Buffer(shaderpkg.CellBg);
            const CellTextBuffer = Buffer(shaderpkg.CellText);
            const BgImageBuffer = Buffer(shaderpkg.BgImage);

            pub fn init(api: GraphicsAPI, custom_shaders: bool) !FrameState {
                // Uniform buffer contains exactly 1 uniform struct. The
                // uniform data will be undefined so this must be set before
                // a frame is drawn.
                var uniforms = try UniformBuffer.init(api.uniformBufferOptions(), 1);
                errdefer uniforms.deinit();

                // Create GPU buffers for our cells.
                //
                // We start them off with a size of 1, which will of course be
                // too small, but they will be resized as needed. This is a bit
                // wasteful but since it's a one-time thing it's not really a
                // huge concern.
                var cells = try CellTextBuffer.init(api.fgBufferOptions(), 1);
                errdefer cells.deinit();
                var cells_bg = try CellBgBuffer.init(api.bgBufferOptions(), 1);
                errdefer cells_bg.deinit();

                // Create a GPU buffer for our background image info.
                var bg_image_buffer = try BgImageBuffer.init(
                    api.bgImageBufferOptions(),
                    1,
                );
                errdefer bg_image_buffer.deinit();

                // Initialize our textures for our font atlas.
                //
                // As with the buffers above, we start these off as small
                // as possible since they'll inevitably be resized anyway.
                const grayscale = try api.initAtlasTexture(&.{
                    .data = undefined,
                    .size = 1,
                    .format = .grayscale,
                });
                errdefer grayscale.deinit();
                const color = try api.initAtlasTexture(&.{
                    .data = undefined,
                    .size = 1,
                    .format = .bgra,
                });
                errdefer color.deinit();

                var custom_shader_state =
                    if (custom_shaders)
                        try CustomShaderState.init(api)
                    else
                        null;
                errdefer if (custom_shader_state) |*state| state.deinit();

                // Initialize the target. Just as with the other resources,
                // start it off as small as we can since it'll be resized.
                const target = try api.initTarget(1, 1);

                return .{
                    .uniforms = uniforms,
                    .cells = cells,
                    .cells_bg = cells_bg,
                    .bg_image_buffer = bg_image_buffer,
                    .grayscale = grayscale,
                    .color = color,
                    .target = target,
                    .custom_shader_state = custom_shader_state,
                };
            }

            pub fn deinit(self: *FrameState) void {
                self.target.deinit();
                self.uniforms.deinit();
                self.cells.deinit();
                self.cells_bg.deinit();
                self.grayscale.deinit();
                self.color.deinit();
                self.bg_image_buffer.deinit();
                if (self.custom_shader_state) |*state| state.deinit();
            }

            pub fn resize(
                self: *FrameState,
                api: GraphicsAPI,
                width: usize,
                height: usize,
            ) !void {
                if (self.custom_shader_state) |*state| {
                    try state.resize(api, width, height);
                }
                const target = try api.initTarget(width, height);
                self.target.deinit();
                self.target = target;
            }
        };

        /// State relevant to our custom shaders if we have any.
        const CustomShaderState = struct {
            /// When we have a custom shader state, we maintain a front
            /// and back texture which we use as a swap chain to render
            /// between when multiple custom shaders are defined.
            front_texture: Texture,
            back_texture: Texture,

            /// Shadertoy uses a sampler for accessing the various channel
            /// textures. In Metal, we need to explicitly create these since
            /// the glslang-to-msl compiler doesn't do it for us (as we
            /// normally would in hand-written MSL). To keep it clean and
            /// consistent, we just force all rendering APIs to provide an
            /// explicit sampler.
            ///
            /// Samplers are immutable and describe sampling properties so
            /// we can share the sampler across front/back textures (although
            /// we only need it for the source texture at a time, we don't
            /// need to "swap" it).
            sampler: Sampler,

            uniforms: UniformBuffer,

            const UniformBuffer = Buffer(shadertoy.Uniforms);

            /// Swap the front and back textures.
            pub fn swap(self: *CustomShaderState) void {
                std.mem.swap(Texture, &self.front_texture, &self.back_texture);
            }

            pub fn init(api: GraphicsAPI) !CustomShaderState {
                // Create a GPU buffer to hold our uniforms.
                var uniforms = try UniformBuffer.init(api.uniformBufferOptions(), 1);
                errdefer uniforms.deinit();

                // Initialize the front and back textures at 1x1 px, this
                // is slightly wasteful but it's only done once so whatever.
                const front_texture = try Texture.init(
                    api.textureOptions(),
                    1,
                    1,
                    null,
                );
                errdefer front_texture.deinit();
                const back_texture = try Texture.init(
                    api.textureOptions(),
                    1,
                    1,
                    null,
                );
                errdefer back_texture.deinit();

                const sampler = try Sampler.init(api.samplerOptions());
                errdefer sampler.deinit();

                return .{
                    .front_texture = front_texture,
                    .back_texture = back_texture,
                    .sampler = sampler,
                    .uniforms = uniforms,
                };
            }

            pub fn deinit(self: *CustomShaderState) void {
                self.front_texture.deinit();
                self.back_texture.deinit();
                self.sampler.deinit();
                self.uniforms.deinit();
            }

            pub fn resize(
                self: *CustomShaderState,
                api: GraphicsAPI,
                width: usize,
                height: usize,
            ) !void {
                const front_texture = try Texture.init(
                    api.textureOptions(),
                    @intCast(width),
                    @intCast(height),
                    null,
                );
                errdefer front_texture.deinit();
                const back_texture = try Texture.init(
                    api.textureOptions(),
                    @intCast(width),
                    @intCast(height),
                    null,
                );
                errdefer back_texture.deinit();

                self.front_texture.deinit();
                self.back_texture.deinit();

                self.front_texture = front_texture;
                self.back_texture = back_texture;
            }
        };

        /// The configuration for this renderer that is derived from the main
        /// configuration. This must be exported so that we don't need to
        /// pass around Config pointers which makes memory management a pain.
        pub const DerivedConfig = struct {
            arena: ArenaAllocator,

            font_thicken: bool,
            font_thicken_strength: u8,
            font_features: std.ArrayList([:0]const u8),
            font_styles: font.CodepointResolver.StyleStatus,
            font_shaping_break: configpkg.FontShapingBreak,
            cursor_color: ?configpkg.Config.TerminalColor,
            cursor_opacity: f64,
            cursor_text: ?configpkg.Config.TerminalColor,
            background: terminal.color.RGB,
            background_opacity: f64,
            background_opacity_cells: bool,
            background_default_transparent: bool,
            foreground: terminal.color.RGB,
            selection_background: ?configpkg.Config.TerminalColor,
            selection_foreground: ?configpkg.Config.TerminalColor,
            search_background: configpkg.Config.TerminalColor,
            search_foreground: configpkg.Config.TerminalColor,
            search_selected_background: configpkg.Config.TerminalColor,
            search_selected_foreground: configpkg.Config.TerminalColor,
            bold_color: ?terminal.Style.BoldColor,
            faint_opacity: u8,
            min_contrast: f32,
            padding_color: configpkg.WindowPaddingColor,
            custom_shaders: configpkg.RepeatablePath,
            bg_image: ?configpkg.Path,
            bg_image_opacity: f32,
            bg_image_position: configpkg.BackgroundImagePosition,
            bg_image_fit: configpkg.BackgroundImageFit,
            bg_image_repeat: bool,
            links: link.Set,
            vsync: bool,
            colorspace: configpkg.Config.WindowColorspace,
            blending: configpkg.Config.AlphaBlending,
            background_blur: configpkg.Config.BackgroundBlur,
            scroll_to_bottom_on_output: bool,
            smooth_scroll: bool,
            smooth_scroll_rows: bool,
            smooth_cursor: bool,
            cursor_trail: bool,
            cursor_morph: bool,
            custom_shader_animation: configpkg.CustomShaderAnimation,

            pub fn init(
                alloc_gpa: Allocator,
                config: *const configpkg.Config,
            ) !DerivedConfig {
                var arena = ArenaAllocator.init(alloc_gpa);
                errdefer arena.deinit();
                const alloc = arena.allocator();

                // Copy our shaders
                const custom_shaders = try config.@"custom-shader".clone(alloc);

                // Copy our background image
                const bg_image =
                    if (config.@"background-image") |bg|
                        try bg.clone(alloc)
                    else
                        null;

                // Copy our font features
                const font_features = try config.@"font-feature".clone(alloc);

                // Get our font styles
                var font_styles = font.CodepointResolver.StyleStatus.initFill(true);
                font_styles.set(.bold, config.@"font-style-bold" != .false);
                font_styles.set(.italic, config.@"font-style-italic" != .false);
                font_styles.set(.bold_italic, config.@"font-style-bold-italic" != .false);

                // Our link configs
                const links = try link.Set.fromConfig(
                    alloc,
                    config.link.links.items,
                );

                return .{
                    .background_opacity = @max(0, @min(1, config.@"background-opacity")),
                    .background_opacity_cells = config.@"background-opacity-cells",
                    .background_default_transparent = config.@"background-default-transparent",
                    .font_thicken = config.@"font-thicken",
                    .font_thicken_strength = config.@"font-thicken-strength",
                    .font_features = font_features.list,
                    .font_styles = font_styles,
                    .font_shaping_break = config.@"font-shaping-break",

                    .cursor_color = config.@"cursor-color",
                    .cursor_text = config.@"cursor-text",
                    .cursor_opacity = @max(0, @min(1, config.@"cursor-opacity")),

                    .background = config.background.toTerminalRGB(),
                    .foreground = config.foreground.toTerminalRGB(),
                    .bold_color = if (config.@"bold-color") |b| b.toTerminal() else null,
                    .faint_opacity = @intFromFloat(@ceil(config.@"faint-opacity" * 255)),

                    .min_contrast = @floatCast(config.@"minimum-contrast"),
                    .padding_color = config.@"window-padding-color",

                    .selection_background = config.@"selection-background",
                    .selection_foreground = config.@"selection-foreground",
                    .search_background = config.@"search-background",
                    .search_foreground = config.@"search-foreground",
                    .search_selected_background = config.@"search-selected-background",
                    .search_selected_foreground = config.@"search-selected-foreground",

                    .custom_shaders = custom_shaders,
                    .bg_image = bg_image,
                    .bg_image_opacity = config.@"background-image-opacity",
                    .bg_image_position = config.@"background-image-position",
                    .bg_image_fit = config.@"background-image-fit",
                    .bg_image_repeat = config.@"background-image-repeat",
                    .links = links,
                    .vsync = config.@"window-vsync",
                    .colorspace = config.@"window-colorspace",
                    .blending = config.@"alpha-blending",
                    .background_blur = config.@"background-blur",
                    .scroll_to_bottom_on_output = config.@"scroll-to-bottom".output,
                    .smooth_scroll = config.@"smooth-scroll",
                    .smooth_scroll_rows = config.@"smooth-scroll-rows",
                    .smooth_cursor = config.@"smooth-cursor",
                    .cursor_trail = config.@"cursor-trail",
                    .cursor_morph = config.@"cursor-morph",
                    .custom_shader_animation = config.@"custom-shader-animation",
                    .arena = arena,
                };
            }

            pub fn deinit(self: *DerivedConfig) void {
                const alloc = self.arena.allocator();
                self.links.deinit(alloc);
                self.arena.deinit();
            }
        };

        pub fn init(alloc: Allocator, options: renderer.Options) !Self {
            // Initialize our graphics API wrapper, this will prepare the
            // surface provided by the apprt and set up any API- and surface-
            // specific GPU resources.
            var api = try GraphicsAPI.init(
                alloc,
                options.device,
                options,
            );
            errdefer api.deinit();

            const has_custom_shaders = options.config.custom_shaders.value.items.len > 0;

            // Create the font shaper.
            var font_shaper = try font.Shaper.init(alloc, .{
                .features = options.config.font_features.items,
            });
            errdefer font_shaper.deinit();

            // Initialize all the data that requires a critical font section.
            const font_critical: struct {
                metrics: font.Metrics,
            } = font_critical: {
                const grid: *font.SharedGrid = options.font_grid;
                grid.lock.lockSharedUncancelable(global.io());
                defer grid.lock.unlockShared(global.io());
                break :font_critical .{
                    .metrics = grid.metrics,
                };
            };

            var result: Self = .{
                .alloc = alloc,
                .config = options.config,
                .surface_mailbox = options.surface_mailbox,
                .grid_metrics = font_critical.metrics,
                .size = options.size,
                .focused = true,
                .visible = true,
                .scrollbar = .zero,
                .scrollbar_dirty = false,
                .last_bottom_node = null,
                .last_bottom_y = 0,
                .search_matches = null,
                .search_selected_match = null,
                .search_matches_dirty = false,

                // Render state
                .cells = .{},
                .uniforms = .{
                    .scroll_offset = .{ 0, 0, 0, 0 },
                    .projection_matrix = undefined,
                    .cell_size = undefined,
                    .grid_size = undefined,
                    .grid_padding = undefined,
                    .screen_size = undefined,
                    .padding_extend = .{},
                    .min_contrast = options.config.min_contrast,
                    .cursor_pos = .{ std.math.maxInt(u16), std.math.maxInt(u16) },
                    .cursor_color = undefined,
                    .bg_color = .{
                        options.config.background.r,
                        options.config.background.g,
                        options.config.background.b,
                        // Note that if we're on macOS with glass effects
                        // we'll disable background opacity but we handle
                        // that in updateFrame.
                        @intFromFloat(@round(options.config.background_opacity * 255.0)),
                    },
                    .bools = .{
                        .cursor_wide = false,
                        .use_display_p3 = options.config.colorspace == .@"display-p3",
                        .use_linear_blending = options.config.blending.isLinear(),
                        .use_linear_correction = options.config.blending == .@"linear-corrected",
                    },
                },
                .custom_shader_uniforms = .{
                    .resolution = .{ 0, 0, 1 },
                    .time = 0,
                    .time_delta = 0,
                    .frame_rate = 60, // not currently updated
                    .frame = 0,
                    .channel_time = @splat(@splat(0)), // not currently updated
                    .channel_resolution = @splat(@splat(0)),
                    .mouse = @splat(0), // not currently updated
                    .date = @splat(0), // not currently updated
                    .sample_rate = 0, // N/A, we don't have any audio
                    .current_cursor = @splat(0),
                    .previous_cursor = @splat(0),
                    .current_cursor_color = @splat(0),
                    .previous_cursor_color = @splat(0),
                    .current_cursor_style = 0,
                    .previous_cursor_style = 0,
                    .cursor_visible = 0,
                    .cursor_change_time = 0,
                    .time_focus = 0,
                    .focus = 1, // assume focused initially
                    .palette = @splat(@splat(0)),
                    .background_color = @splat(0),
                    .foreground_color = @splat(0),
                    .cursor_color = @splat(0),
                    .cursor_text = @splat(0),
                    .selection_background_color = @splat(0),
                    .selection_foreground_color = @splat(0),
                },
                .bg_image_buffer = undefined,

                // Fonts
                .font_grid = options.font_grid,
                .font_shaper = font_shaper,
                .font_shaper_cache = font.ShaperCache.init(),

                // Graphics API stuff
                .api = api,
                .swap_chain = null,
                .has_custom_shaders = has_custom_shaders,
                .reinitialize_shaders = true,
                // Shaders are initialized lazily on the render thread.
                .shaders = .uninit,
            };

            // Ensure our undefined values above are correctly initialized.
            result.updateFontGridUniforms();
            result.updateScreenSizeUniforms();
            result.updateBgImageBuffer();
            try result.prepBackgroundImage();

            return result;
        }

        pub fn deinit(self: *Self) void {
            // This only deinitializes and frees CPU-side state
            // and does not free GPU resources like the swap chain and
            // shaders. Those are freed with `releaseGpuResources`.

            if (self.overlay) |*overlay| overlay.deinit(self.alloc);
            self.terminal_state.deinit(self.alloc);
            if (self.search_selected_match) |*m| m.arena.deinit();
            if (self.search_matches) |*m| m.arena.deinit();

            self.latest_frame.deinit(global.io());

            // Stop and release the display link. Surfaces are destroyed
            // on the main thread, where `close` stops the link before
            // returning. After this the display link callback is never
            // invoked again, so `renderer.Thread` can free the `draw_now`
            // handle the callback points at.
            if (DisplayLink != void) {
                if (self.display_link) |display_link| {
                    display_link.close();
                    self.display_link = null;
                }
            }

            self.cells.deinit(self.alloc);
            self.clearRegionAnims();
            self.region_anims.deinit(self.alloc);
            self.pending_region_scrolls.deinit(self.alloc);
            self.ghost_bg_upload.deinit(self.alloc);
            self.ghost_fg_upload.deinit(self.alloc);
            self.fg_upload_lists.deinit(self.alloc);

            self.font_shaper.deinit();
            self.font_shaper_cache.deinit(self.alloc);
            if (self.zoom_glyphs) |z| {
                z.grid.deinit(self.alloc);
                z.modifiers.deinit(self.alloc);
                self.alloc.destroy(z);
            }

            self.config.deinit();
            self.api.deinit();

            self.* = undefined;
        }

        fn initShaders(self: *Self) !void {
            var arena = ArenaAllocator.init(self.alloc);
            defer arena.deinit();
            const arena_alloc = arena.allocator();

            // Load our custom shaders
            const custom_shaders: []const [:0]const u8 = shadertoy.loadFromFiles(
                arena_alloc,
                self.config.custom_shaders,
                GraphicsAPI.custom_shader_target,
            ) catch |err| err: {
                log.warn("error loading custom shaders err={}", .{err});
                break :err &.{};
            };

            const has_custom_shaders = custom_shaders.len > 0;

            var shaders = try self.api.initShaders(
                self.alloc,
                custom_shaders,
            );
            errdefer shaders.deinit(self.alloc);

            self.shaders = shaders;
            self.has_custom_shaders = has_custom_shaders;
        }

        /// Callback called by renderer.Thread when it begins.
        pub fn threadEnter(self: *Self, surface: *apprt.Surface) !void {
            // If our API has to do things on thread enter, let it.
            if (@hasDecl(GraphicsAPI, "threadEnter")) {
                try self.api.threadEnter(surface);
            }
        }

        /// Callback called by renderer.Thread when it exits. Called on the
        /// render thread. Releases all GPU resources before the API tears down
        /// its context, since after this the GL context will be gone.
        pub fn threadExit(self: *Self) void {
            {
                self.draw_mutex.lockUncancelable(global.io());
                defer self.draw_mutex.unlock(global.io());

                // Release swap chain and shaders. Shaders are only freed
                // while unrealized and not every apprt unrealizes before
                // destroying a surface (macOS never does), so mark it
                // unrealized. This also stops any later draw.
                self.display_realized = false;
                self.releaseGpuResources();

                // We don't release images in `releaseGpuResources`
                // since it can be called whenever the terminal is
                // occluded or unrealized, and we don't want to
                // reupload images every time that happens.
                self.images.deinit(self.alloc);
                self.images = .empty;

                if (self.bg_image) |img| {
                    img.deinit(self.alloc);
                    self.bg_image = null;
                }
            }

            // If our API has to do things on thread exit, let it.
            if (@hasDecl(GraphicsAPI, "threadExit")) {
                self.api.threadExit();
            }
        }

        /// Called by renderer.Thread when it starts the main loop.
        pub fn loopEnter(self: *Self, thr: *renderer.Thread) !void {
            // If our API has to do things on loop enter, let it.
            if (@hasDecl(GraphicsAPI, "loopEnter")) {
                self.api.loopEnter();
            }

            // If we don't support a display link we have no work to do.
            if (comptime DisplayLink == void) return;

            self.syncDisplayLink(null, &thr.draw_now);
        }

        /// Called by renderer.Thread when it exits the main loop.
        pub fn loopExit(self: *Self) void {
            // If our API has to do things on loop exit, let it.
            if (@hasDecl(GraphicsAPI, "loopExit")) {
                self.api.loopExit();
            }

            // If we don't support a display link we have no work to do.
            if (comptime DisplayLink == void) return;

            // Ask the display link to stop. The stop itself happens on
            // the main thread shortly after. `deinit` later stops the
            // link for certain before anything the display link callback
            // references is freed.
            const display_link = self.display_link orelse return;
            display_link.setRunning(false);
        }

        /// This is called by the GTK apprt after the surface is
        /// reinitialized (e.g. after the widget is re-realized following
        /// a display change or reparenting).
        pub fn displayRealized(self: *Self) !void {
            // If our API has to do things on realize, let it.
            if (@hasDecl(GraphicsAPI, "displayRealized")) {
                self.api.displayRealized();
            }

            // Lock the draw mutex so that we can safely update state.
            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            // Mark the display as realized. The render thread will lazily
            // rebuild the swap chain and shaders on the next `drawFrame`,
            // which is the right place for GL resource creation (it
            // guarantees a current context on the render thread).
            self.display_realized = true;
            self.reinitialize_shaders = true;
            self.target_config_modified = 1;
        }

        /// This is called when the surface is being unrealized.
        /// This can happen because the surface is being closed but
        /// also when moving the window between displays or splitting.
        ///
        /// This runs on the main thread and only updates CPU-side state
        /// here; resource cleanup happens on the render thread via
        /// `releaseGpuResources`.
        pub fn displayUnrealized(self: *Self) void {
            // Lock the draw mutex so that we can safely update state.
            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            // Clearing `display_realized` ensures drawFrame doesn't attempt
            // to rebuild the swap chain or make any graphics API calls.
            // The actual GPU resource release is done by the render thread.
            self.display_realized = false;
        }

        /// A thread-safe, single-slot "latest wins" queue. The render thread
        /// calls `push` with the latest frame; the apprt calls `take` in its
        /// snapshot handler to grab the most recent frame. Old frames are
        /// dropped and released. For a terminal this is correct — we never
        /// want to queue up frames behind a slow compositor.
        const LatestFrame = struct {
            const Self = @This();
            mutex: std.Io.Mutex = .init,
            latest: ?ExportedFrame = null,

            pub fn push(self: *LatestFrame, io: std.Io, value: ExportedFrame) void {
                if (comptime ExportedFrame == void) return;

                self.mutex.lockUncancelable(io);
                defer self.mutex.unlock(io);
                if (self.latest) |*old| old.deinit();
                self.latest = value;
            }

            pub fn take(self: *LatestFrame, io: std.Io) ?ExportedFrame {
                if (comptime ExportedFrame == void) return null;

                self.mutex.lockUncancelable(io);
                defer self.mutex.unlock(io);
                const result = self.latest orelse return null;
                self.latest = null;
                return result;
            }

            pub fn deinit(self: *LatestFrame, io: std.Io) void {
                if (comptime ExportedFrame == void) return;

                self.mutex.lockUncancelable(io);
                defer self.mutex.unlock(io);
                if (self.latest) |*v| v.deinit();
                self.latest = null;
            }
        };

        /// Push the latest completed frame, replacing if one previously
        /// existed. Called on the render thread.
        ///
        /// Has no effect for renderers that do not export frames
        /// (i.e. `ExportedFrame == void`).
        pub fn pushFrame(self: *Self, frame: ExportedFrame) void {
            return self.latest_frame.push(global.io(), frame);
        }

        /// Take the latest completed frame for the apprt to composite.
        /// Returns null if no frame is available. The caller takes
        /// ownership of the returned frame. Called on the main thread.
        ///
        /// Has no effect for renderers that do not export frames
        /// (i.e. `ExportedFrame == void`).
        pub fn takeFrame(self: *Self) ?ExportedFrame {
            return self.latest_frame.take(global.io());
        }

        /// The display link output callback. CoreVideo invokes this on
        /// its own thread once per display refresh while the link is
        /// running. All it does is wake the render thread, which then
        /// draws a frame.
        fn displayLinkCallback(
            _: *macos.video.DisplayLink,
            ud: ?*xev.Async,
        ) void {
            const draw_now = ud orelse return;
            draw_now.notify() catch |err| {
                log.err("error notifying draw_now err={}", .{err});
            };
        }

        /// Mark the full screen as dirty so that we redraw everything.
        pub inline fn markDirty(self: *Self) void {
            self.terminal_state.dirty = .full;
        }

        /// Called when the window moves to a different display, with
        /// the CGDirectDisplayID of the new one. The display link is
        /// bound to that display so that it follows its refresh rate.
        ///
        /// Must be called on the render thread.
        pub fn setMacOSDisplayID(
            self: *Self,
            id: u32,
            draw_now: *xev.Async,
        ) !void {
            if (comptime DisplayLink == void) return;
            self.syncDisplayLink(id, draw_now);
        }

        /// A scroll region of the alternate screen whose content a
        /// program moved by whole rows (Helix scrolling a view, `less`
        /// paging), being drawn as motion. The region's new content is
        /// drawn `shift` pixels from where it belongs, which is where the
        /// old content was, and slides home as the shift decays; the rows
        /// that scrolled out stay on as ghosts, sliding out ahead of it
        /// and clipped at the region's edge. Another scroll of the same
        /// region while it is moving adds to the shift, so a program
        /// stepping rows on a timer reads as one continuous motion.
        ///
        /// Ghost cells are the previous frame's GPU cells for the rows
        /// that left: they need no terminal access, only the frame before.
        const RegionAnim = struct {
            region: terminal.Screen.RegionScroll,
            /// Pixels the content is drawn below its final place (negative:
            /// above).
            shift: f64,
            ghosts: std.ArrayListUnmanaged(Ghost) = .empty,
            /// Frames drawn so far, for the log line when it ends.
            frames: u32 = 0,

            const Ghost = struct {
                /// The grid row this row now belongs at, outside the region.
                final_row: i32,
                bg: []shaderpkg.CellBg,
                fg: []shaderpkg.CellText,

                fn deinit(self: *Ghost, alloc: Allocator) void {
                    alloc.free(self.bg);
                    alloc.free(self.fg);
                }
            };

            fn deinit(self: *RegionAnim, alloc: Allocator) void {
                for (self.ghosts.items) |*ghost| ghost.deinit(alloc);
                self.ghosts.deinit(alloc);
            }

            /// Grid-pixel extent of the region: left, top, right, bottom.
            fn rect(self: *const RegionAnim, cell_w: f32, cell_h: f32) [4]f32 {
                const r = self.region;
                return .{
                    @as(f32, @floatFromInt(r.left)) * cell_w,
                    @as(f32, @floatFromInt(r.top)) * cell_h,
                    @as(f32, @floatFromInt(@as(u32, r.right) + 1)) * cell_w,
                    @as(f32, @floatFromInt(@as(u32, r.bottom) + 1)) * cell_h,
                };
            }
        };

        comptime {
            if (shaderpkg.Uniforms.max_region_anims > terminal.RenderState.RegionShifts.capacity)
                @compileError("a frame's region animations must fit in what it publishes");
        }

        /// How long a region scroll takes to close 63% of its remaining
        /// distance. A half-page jump lands in about a quarter second,
        /// most of it in the first hundred milliseconds.
        const region_anim_tau_s: f64 = 0.045;

        /// The cadence of continuous (draw-only) animation wakes,
        /// i.e. 120fps, and the floor for any animation wake delay.
        pub const draw_interval_ms: u64 = 8;

        /// A point in the future when the renderer needs to be driven
        /// again to keep animating, and what kind of drive it needs.
        pub const AnimationWake = struct {
            /// Delay in milliseconds until the wake is due.
            delay_ms: u64,
            kind: Kind,

            pub const Kind = enum {
                /// A redraw alone suffices, no updateFrame. Much cheaper
                /// than `update`.
                draw,

                /// Frame data must be updated first: updateFrame, then draw.
                update,
            };
        };

        /// The soonest animation wake this renderer needs, if any:
        /// custom shader animation wants continuous draw-only wakes
        /// at draw_interval_ms while active, and a running Kitty
        /// graphics animation wants an update wake when its next
        /// frame is due. The renderer thread drives its animation
        /// timer off this, re-querying after every wake.
        ///
        /// Must be called on the render thread.
        pub fn animationWake(self: *const Self) ?AnimationWake {
            // Custom shaders animate by redrawing on a fixed cadence,
            // gated by configuration and focus.
            const shader_delay: ?u64 = shader: {
                if (!self.has_custom_shaders) break :shader null;
                break :shader switch (self.config.custom_shader_animation) {
                    .false => null,
                    .always => draw_interval_ms,
                    .true => if (self.focused) draw_interval_ms else null,
                };
            };

            // Kitty animations tick during updateFrame; between
            // updates the deadline is absolute on the animation
            // clock, so a stream of draw wakes recomputing this
            // cannot starve it into the future.
            const kitty_delay: ?u64 = kitty: {
                const next = self.kitty_animation_next_ms orelse break :kitty null;
                const base = self.kitty_animation_clock orelse break :kitty null;
                const now: std.Io.Timestamp = .now(global.io(), .awake);
                const now_ms: u64 = @intCast(@divTrunc(
                    base.durationTo(now).nanoseconds,
                    std.time.ns_per_ms,
                ));
                // Never wake faster than the draw interval; an
                // overdue frame is picked up on the next wake.
                break :kitty @max(next -| now_ms, draw_interval_ms);
            };

            // Region scroll animations decay every draw while any is
            // in flight, and the smooth cursor moves every draw while it
            // is on its way; both are recomputed from the clock in
            // drawFrame, so a draw wake is all they need.
            const draw_delay: ?u64 = if (self.region_anims.items.len > 0 or
                self.cursorGlideInFlight() or
                self.atlas_resync_frames > 0 or
                self.target_wait.since != null)
                draw_interval_ms
            else
                shader_delay;

            // A `smooth-scroll-rows` viewport move eases in the terminal's
            // own offset, which only updateFrame can reach (it holds the
            // lock), so it needs update wakes rather than draws.
            const update_delay: ?u64 = if (self.viewport_anim_tick != null)
                draw_interval_ms
            else
                kitty_delay;

            // An update wake includes a draw, so it wins ties.
            if (update_delay) |k| {
                if (draw_delay == null or k <= draw_delay.?) {
                    return .{ .delay_ms = k, .kind = .update };
                }
            }

            if (draw_delay) |s| return .{ .delay_ms = s, .kind = .draw };

            return null;
        }

        /// Drop every region scroll animation and its ghost rows.
        fn clearRegionAnims(self: *Self) void {
            for (self.region_anims.items) |*anim| anim.deinit(self.alloc);
            self.region_anims.clearRetainingCapacity();
            self.region_anim_tick = null;
        }

        /// Take the region scrolls recorded since the previous frame into
        /// the animations, making ghost rows of the rows that scrolled out
        /// from the previous frame's GPU cells. Must run in rebuildCells
        /// before those cells are rebuilt, under the draw mutex.
        fn applyRegionScrolls(
            self: *Self,
            state: *const terminal.RenderState,
            grid_changed: bool,
        ) void {
            defer self.pending_region_scrolls.clearRetainingCapacity();

            // A resize scrambles the cells the ghosts would come from, and
            // a screen switch leaves nothing to animate.
            if (grid_changed or
                self.region_anim_screen == null or
                self.region_anim_screen.? != state.screen)
            {
                self.clearRegionAnims();
                self.region_anim_screen = state.screen;
                if (grid_changed) {
                    // The pending scrolls refer to the old grid; drop them
                    // and leave the uniforms describing no animation.
                    self.rebuildRegionUniforms();
                    return;
                }
            }

            const cell_h: f64 = @floatFromInt(self.grid_metrics.cell_height);
            const cols: usize = self.cells.size.columns;
            for (self.pending_region_scrolls.items) |scroll| {
                const anim: *RegionAnim = anim: {
                    for (self.region_anims.items) |*anim| {
                        if (anim.region.sameRegion(scroll)) break :anim anim;
                    }
                    if (self.region_anims.items.len >= shaderpkg.Uniforms.max_region_anims) continue;
                    self.region_anims.append(self.alloc, .{
                        .region = scroll,
                        .shift = 0,
                    }) catch continue;
                    break :anim &self.region_anims.items[self.region_anims.items.len - 1];
                };

                // The new content is drawn where the old was: `lines` rows
                // away. Beyond the region's height nothing of the old
                // content is left to slide, so the shift is capped there.
                // The surface's hit test accumulates with the same rule.
                anim.shift = terminal.RenderState.RegionShift.scrolledOffset(
                    anim.shift,
                    scroll,
                    cell_h,
                );
                for (anim.ghosts.items) |*ghost| ghost.final_row -= scroll.lines;

                // The rows that left the region, as the previous frame drew
                // them. A scroll up loses rows at the top, a scroll down at
                // the bottom; each ends up `lines` rows from where it was.
                const count: usize = @intCast(@abs(scroll.lines));
                const first: usize = if (scroll.lines > 0)
                    scroll.top
                else
                    @as(usize, scroll.bottom) + 1 - count;
                for (first..first + count) |row| {
                    if (row >= self.cells.size.rows) break;
                    const bg = self.alloc.dupe(
                        shaderpkg.CellBg,
                        self.cells.bg_cells[row * cols ..][0..cols],
                    ) catch break;
                    const fg = self.alloc.dupe(
                        shaderpkg.CellText,
                        self.cells.fg_rows[row + 1].items,
                    ) catch {
                        self.alloc.free(bg);
                        break;
                    };
                    anim.ghosts.append(self.alloc, .{
                        .final_row = @as(i32, @intCast(row)) - scroll.lines,
                        .bg = bg,
                        .fg = fg,
                    }) catch {
                        self.alloc.free(bg);
                        self.alloc.free(fg);
                        break;
                    };
                }
            }

            for (self.region_anims.items) |*anim| {
                log.debug(
                    "region scroll animation rows={}..{} cols={}..{} shift={d:.1}px ghosts={}",
                    .{
                        anim.region.top,
                        anim.region.bottom,
                        anim.region.left,
                        anim.region.right,
                        anim.shift,
                        anim.ghosts.items.len,
                    },
                );
            }

            self.pruneGhosts();
            self.rebuildRegionUniforms();
        }

        /// Drop ghost rows that have slid out of sight, and the oldest
        /// ones beyond what the uniforms can carry.
        fn pruneGhosts(self: *Self) void {
            const cell_h: f64 = @floatFromInt(self.grid_metrics.cell_height);
            var total: usize = 0;
            for (self.region_anims.items) |*anim| {
                const top: f64 = @as(f64, @floatFromInt(anim.region.top)) * cell_h;
                const bottom: f64 = @as(f64, @floatFromInt(@as(u32, anim.region.bottom) + 1)) * cell_h;
                var i: usize = 0;
                while (i < anim.ghosts.items.len) {
                    const ghost = &anim.ghosts.items[i];
                    const y: f64 = @as(f64, @floatFromInt(ghost.final_row)) * cell_h + anim.shift;
                    if (y + cell_h <= top or y >= bottom) {
                        ghost.deinit(self.alloc);
                        _ = anim.ghosts.orderedRemove(i);
                        continue;
                    }
                    i += 1;
                }
                total += anim.ghosts.items.len;
            }
            // Oldest first: the earliest ghosts are the farthest out.
            var over: usize = total -| shaderpkg.Uniforms.max_ghost_rows;
            while (over > 0) : (over -= 1) {
                for (self.region_anims.items) |*anim| {
                    if (anim.ghosts.items.len == 0) continue;
                    anim.ghosts.items[0].deinit(self.alloc);
                    _ = anim.ghosts.orderedRemove(0);
                    break;
                }
            }
        }

        /// Ease a `smooth-scroll-rows` viewport move, or a keyboard move
        /// of the viewport (`Screen.viewport_offset_eases`), toward its
        /// place: the offset the surface left (`Surface.rowScrollOffset`)
        /// decays on the region scroll animation's curve, so scrollback and
        /// a program's own scrolled region move alike. It lives in the
        /// terminal, not here, so the hit test, the cursor and selection
        /// all see what is drawn without a copy of it. Called under the
        /// terminal lock before the render state reads the offset.
        fn decayViewportScroll(self: *Self, screen: *terminal.Screen) void {
            const offset = screen.viewport_pixel_offset;
            if (offset == 0) {
                self.viewport_anim_tick = null;
                screen.viewport_offset_eases = false;
                return;
            }
            const now: std.Io.Timestamp = .now(global.io(), .awake);
            // The first frame of a move draws it where it starts.
            const last = self.viewport_anim_tick orelse {
                self.viewport_anim_tick = now;
                return;
            };
            self.viewport_anim_tick = now;
            const dt_ns: f64 = @floatFromInt(@max(last.durationTo(now).nanoseconds, 0));
            const next = offset * @exp(-(dt_ns / std.time.ns_per_s) / region_anim_tau_s);
            if (@abs(next) < 0.5) {
                screen.viewport_pixel_offset = 0;
                screen.viewport_offset_eases = false;
                self.viewport_anim_tick = null;
            } else {
                screen.viewport_pixel_offset = next;
            }
        }

        /// Advance the region scroll animations to now. Called once per
        /// drawn frame, before the uniforms are uploaded.
        fn tickRegionAnims(self: *Self) void {
            if (self.region_anims.items.len == 0) return;
            const now: std.Io.Timestamp = .now(global.io(), .awake);
            const last = self.region_anim_tick orelse now;
            self.region_anim_tick = now;
            const dt_ns: f64 = @floatFromInt(@max(last.durationTo(now).nanoseconds, 0));
            const factor = @exp(-(dt_ns / std.time.ns_per_s) / region_anim_tau_s);

            var i: usize = 0;
            while (i < self.region_anims.items.len) {
                const anim = &self.region_anims.items[i];
                anim.shift *= factor;
                anim.frames += 1;
                if (@abs(anim.shift) < 0.5) {
                    log.debug(
                        "region scroll animation done rows={}..{} after {} frames",
                        .{ anim.region.top, anim.region.bottom, anim.frames },
                    );
                    anim.deinit(self.alloc);
                    _ = self.region_anims.orderedRemove(i);
                    continue;
                }
                i += 1;
            }
            if (self.region_anims.items.len == 0) self.region_anim_tick = null;

            self.pruneGhosts();
            self.rebuildRegionUniforms();
        }

        /// Whether the smooth cursor is drawn and still on its way, which
        /// is what keeps draw wakes coming until it lands.
        fn cursorGlideInFlight(self: *const Self) bool {
            const glide = self.cursor_glide orelse return false;
            return self.cursor_glide_shown and glide.inFlight();
        }

        /// Advance the cursor's motion to now and place it in the
        /// uniforms: under `smooth-cursor` the eased rect, under
        /// `cursor-trail` the streak behind it, nothing for either while
        /// this frame draws no cursor that way. Both are moved with the
        /// region scroll the cursor's cell is riding so they stay under
        /// its glyph (the text shader shifts those). Called once per
        /// drawn frame, after `tickRegionAnims`.
        fn tickCursorGlide(self: *Self) void {
            self.uniforms.cursor_rect = @splat(0);
            self.uniforms.cursor_comet = @splat(0);
            self.uniforms.cursor_comet_size = @splat(0);
            self.uniforms.cursor_trail = @splat(0);
            self.uniforms.cursor_trail_size = @splat(0);
            if (!self.cursor_glide_shown) return;
            const glide: *CursorGlide = if (self.cursor_glide) |*g| g else return;

            const cell_h: f32 = @floatFromInt(self.grid_metrics.cell_height);
            const comet_cell_h: ?f32 = if (self.config.smooth_cursor and
                self.config.cursor_morph) cell_h else null;
            const rect = glide.step(.now(global.io(), .awake), comet_cell_h);
            const shift: f32 = shift: {
                const col: u32 = glide.cell[0];
                const row: u32 = glide.cell[1];
                for (self.region_anims.items) |*anim| {
                    const r = anim.region;
                    if (col >= r.left and col <= r.right and row >= r.top and row <= r.bottom) {
                        break :shift @floatCast(anim.shift);
                    }
                }
                break :shift 0;
            };

            if (self.config.smooth_cursor) {
                self.uniforms.cursor_rect = .{ rect[0], rect[1] + shift, rect[2], rect[3] };
                if (glide.comet) |comet| {
                    self.uniforms.cursor_comet = .{
                        comet.head[0], comet.head[1] + shift,
                        comet.tail[0], comet.tail[1] + shift,
                    };
                    self.uniforms.cursor_comet_size = .{
                        comet.head_radius, comet.tail_radius, comet.weight, 0,
                    };
                }
            }
            if (self.config.cursor_trail) {
                if (glide.trail(cell_h)) |trail| {
                    self.uniforms.cursor_trail = .{
                        trail.from[0], trail.from[1] + shift,
                        trail.to[0],   trail.to[1] + shift,
                    };
                    self.uniforms.cursor_trail_size = .{
                        trail.half_size[0], trail.half_size[1], trail.opacity, 0,
                    };
                }
            }
        }

        /// Write the animations into the uniforms and rebuild the ghost
        /// upload buffers. Ghost `k` is grid row `rows + k`.
        fn rebuildRegionUniforms(self: *Self) void {
            const cell_w: f32 = @floatFromInt(self.grid_metrics.cell_width);
            const cell_h: f32 = @floatFromInt(self.grid_metrics.cell_height);
            const rows: usize = self.cells.size.rows;
            const cols: usize = self.cells.size.columns;

            self.uniforms.region_rect = @splat(@splat(0));
            self.uniforms.region_shift = @splat(@splat(0));
            self.uniforms.ghost_rows = @splat(@splat(-1));
            self.ghost_bg_upload.clearRetainingCapacity();
            self.ghost_fg_upload.clearRetainingCapacity();

            var ghost_count: usize = 0;
            for (self.region_anims.items, 0..) |*anim, i| {
                self.uniforms.region_rect[i] = anim.rect(cell_w, cell_h);
                self.uniforms.region_shift[i] = .{ @floatCast(anim.shift), 0, 0, 0 };
                for (anim.ghosts.items) |ghost| {
                    if (ghost_count >= shaderpkg.Uniforms.max_ghost_rows) break;
                    const grid_row: usize = rows + ghost_count;
                    if (grid_row > std.math.maxInt(u16)) break;
                    self.uniforms.ghost_rows[ghost_count] = .{ @intCast(i), ghost.final_row, 0, 0 };
                    // Upload buffers only grow; a failure here leaves a
                    // ghost undrawn, which is a gap in the motion, not an
                    // error.
                    if (ghost.bg.len == cols) {
                        self.ghost_bg_upload.appendSlice(self.alloc, ghost.bg) catch break;
                    } else {
                        self.ghost_bg_upload.appendNTimes(self.alloc, .{ 0, 0, 0, 0 }, cols) catch break;
                    }
                    for (ghost.fg) |cell| {
                        var moved = cell;
                        moved.grid_pos[1] = @intCast(grid_row);
                        self.ghost_fg_upload.append(self.alloc, moved) catch break;
                    }
                    ghost_count += 1;
                }
            }
            self.uniforms.anim_counts = .{ @intCast(self.region_anims.items.len), @intCast(ghost_count), 0, 0 };
            self.cells_rebuilt = true;
        }

        /// The region offsets the uniforms hand the shaders, as the surface
        /// undoes them: read back from the uniforms, so what is published
        /// is exactly what the frame is drawn with. Caller must hold the
        /// draw mutex.
        fn drawnRegionShifts(self: *const Self) terminal.RenderState.RegionShifts {
            var shifts: terminal.RenderState.RegionShifts = .{
                .screen = self.region_anim_screen orelse .primary,
                .cols = self.cells.size.columns,
                .rows = self.cells.size.rows,
            };
            for (self.region_anims.items, 0..) |*anim, i| shifts.append(.{
                .top = anim.region.top,
                .bottom = anim.region.bottom,
                .left = anim.region.left,
                .right = anim.region.right,
                .offset = self.uniforms.region_shift[i][0],
            });
            return shifts;
        }

        /// The terminal scrolled these regions: every frame drawn so far,
        /// the one on screen included, now shows their content that much
        /// further from where the terminal has it. Folded into the
        /// published offsets at once rather than when a frame showing the
        /// scroll is presented, because until then a click resolves
        /// against the terminal's rows, which have already moved.
        ///
        /// Called with the renderer state mutex held, so no scroll is ever
        /// in neither place the surface looks: here, or still pending on
        /// the screen.
        fn regionsScrolled(
            self: *Self,
            scrolls: []const terminal.Screen.RegionScroll,
        ) void {
            if (scrolls.len == 0) return;
            self.presented_regions.scrolled(
                global.io(),
                scrolls,
                @floatFromInt(self.grid_metrics.cell_height),
            );
        }

        /// Where the frame on screen draws each region it draws away from
        /// where the terminal has it, and how far, with the region scrolls
        /// this renderer has taken in since folded in. The surface adds the
        /// ones still pending on the screen and undoes the result to turn a
        /// pointer into the row drawn under it.
        ///
        /// Exact for the thread the layer's contents change on (the main
        /// thread on macOS, where the hit tests run). Takes only the lock
        /// guarding the offsets (see `PresentedRegions`), so it is safe
        /// under any other.
        pub fn regionShifts(self: *Self) terminal.RenderState.RegionShifts {
            const shown: usize = if (@hasDecl(GraphicsAPI, "shownTarget"))
                self.api.shownTarget()
            else
                0;
            return self.presented_regions.get(global.io(), shown);
        }

        /// The zoom that the frame on screen was drawn with
        /// (`renderer.Zoom.view`). A frame that was drawn before a
        /// `Surface.setZoom` and shows after it has the zoom before it.
        ///
        /// The layer's contents change on the main thread on macOS. Read
        /// there, when the contents change, this is the zoom of the new
        /// frame, and a host can set a layer transform in the same Core
        /// Animation transaction. A graphics API with no `shownTarget`
        /// (OpenGL) gives the zoom of the frame presented last. Takes only
        /// the lock that guards the frames (see `PresentedRegions`).
        pub fn zoomShown(self: *Self) renderer.Zoom.View {
            const shown: usize = if (@hasDecl(GraphicsAPI, "shownTarget"))
                self.api.shownTarget()
            else
                0;
            return self.presented_regions.getZoom(global.io(), shown);
        }

        /// True when the graphics API can let the system take the memory of
        /// a render target (`Target.setVolatile`) and can say which target
        /// the layer shows (`shownTarget`). See `IdleTargets`.
        const purgeable_targets =
            @hasDecl(Target, "setVolatile") and
            @hasDecl(GraphicsAPI, "shownTarget") and
            @hasDecl(GraphicsAPI, "targetIdentity");

        /// True when the graphics API can tell whether the screen shows a
        /// target. See `TargetWait`.
        const tracks_screen =
            @hasDecl(Target, "isInUse") and
            @hasDecl(GraphicsAPI, "shownTarget") and
            @hasDecl(GraphicsAPI, "targetIdentity");

        /// Whether the screen can show `target`. The layer has a target
        /// before the window server does, and the window server keeps one
        /// for longer than the layer.
        fn isOnScreen(self: *const Self, target: *const Target) bool {
            return self.api.shownTarget() == GraphicsAPI.targetIdentity(target) or
                target.isInUse();
        }

        fn awakeNanoseconds() u64 {
            const now: std.Io.Timestamp = .now(global.io(), .awake);
            return @intCast(now.nanoseconds);
        }

        /// Make volatile the render targets that hold no frame that
        /// anything reads, so the system can take their memory while the
        /// surface is idle (see `IdleTargets`). The next frame that draws
        /// to such a target makes it nonvolatile again.
        ///
        /// Returns the milliseconds until a call can find another idle
        /// target, or null when no target can become idle until a frame
        /// draws. Must be called on the render thread.
        pub fn markIdleTargets(self: *Self) ?u64 {
            if (comptime !purgeable_targets) return null;

            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            const swap_chain = if (self.swap_chain) |*sc| sc else return null;

            // Never the target on the layer: Core Animation shows it, and an
            // embedder can read it (for a preview or a capture).
            const shown = self.api.shownTarget();
            const shown_slot: ?usize = for (&swap_chain.frames, 0..) |*frame, i| {
                if (shown != 0 and GraphicsAPI.targetIdentity(&frame.target) == shown) break i;
            } else null;

            const result = self.idle_targets.mark(
                awakeNanoseconds(),
                shown_slot,
                swap_chain.in_flight.load(.acquire),
            );
            for (result.idle, &swap_chain.frames) |idle, *frame| {
                if (idle) frame.target.setVolatile(true);
            }

            const ns = result.next_ns orelse return null;
            return ns / std.time.ns_per_ms + 1;
        }

        /// Called by the graphics API once it has presented the frame drawn
        /// to `target`. Where it can't say which target it is showing, the
        /// hit test undoes this frame's region offsets from here on.
        pub fn framePresented(self: *Self, target: *const Target) void {
            // The swap chain outlives every frame in flight: it is only
            // torn down after they have all completed.
            const swap_chain = if (self.swap_chain) |*sc| sc else return;
            const slot = for (&swap_chain.frames, 0..) |*frame, i| {
                if (&frame.target == target) break i;
            } else return;
            self.presented_regions.present(global.io(), slot);
        }

        /// Returns true if the display link is running, meaning frames
        /// are paced by display refresh. In that case the render thread
        /// must only draw when the display link wakes it through
        /// `draw_now`, and not on its own.
        ///
        /// This reflects the link's actual state. Right after
        /// `syncDisplayLink` asks the link to start, this is still false
        /// until the main thread starts it, and the render thread draws
        /// immediately in the meantime.
        pub fn hasVsync(self: *const Self) bool {
            if (comptime DisplayLink == void) return false;
            const display_link = self.display_link orelse return false;
            return display_link.isRunning();
        }

        /// Callback when the focus changes for the terminal this is rendering.
        ///
        /// Must be called on the render thread.
        pub fn setFocus(self: *Self, focus: bool) !void {
            assert(self.focused != focus);

            self.focused = focus;

            // Flag that we need to update our custom shaders
            self.custom_shader_focused_changed = true;

            self.syncDisplayLink(null, null);
        }

        /// Called when the apprt reports a change in how well
        /// frames can be presented.
        pub fn setPresentationHealth(self: *Self, health: Health) void {
            self.presentation_health.store(health, .seq_cst);
        }

        /// Returns how well frames can be presented.
        pub fn presentationHealth(self: *Self) Health {
            return self.presentation_health.load(.seq_cst);
        }

        /// Callback when the window is visible or occluded.
        ///
        /// Must be called on the render thread.
        pub fn setVisible(self: *Self, visible: bool) void {
            self.visible = visible;
            self.syncDisplayLink(null, null);

            // When we're hidden, release our GPU resources.
            if (!visible) {
                self.draw_mutex.lockUncancelable(global.io());
                defer self.draw_mutex.unlock(global.io());
                self.releaseGpuResources();
            }
        }

        /// Release the GPU resources we hold while the surface is not
        /// visible. Today this is the swap chain (render targets, font
        /// atlas texture copies, cell buffers, custom shader textures),
        /// which makes up nearly all of a surface's GPU memory usage.
        /// The swap chain is rebuilt on the next `drawFrame`.
        ///
        /// Note that images are NOT released here since we don't want
        /// to reupload images every time the terminal is brought back
        /// from being occluded or unrealized.
        ///
        /// Caller must lock the draw mutex before calling this function.
        /// Resources that are already released are skipped.
        pub fn releaseGpuResources(self: *Self) void {
            if (self.swap_chain) |*sc| {
                // Waits for any in-flight frames to complete, then
                // frees all GPU resources.
                sc.deinit();
                self.swap_chain = null;
            }
            // A new swap chain makes its textures from the atlas.
            self.atlas_resync_frames = 0;

            // Release the shaders as well if we're unrealized.
            if (!self.display_realized) {
                self.shaders.deinit(self.alloc);
            }
        }

        /// Create the display link if needed, then ask it to match the
        /// current surface state: bound to `display_id` if one is given,
        /// and running only while the surface is visible and has
        /// something to draw (rebuilt cells or a running animation).
        ///
        /// `draw_now` is required the first time this is called, since
        /// creating the link needs the handle its callback will notify.
        /// Later calls can pass null.
        ///
        /// Must be called on the render thread. This never blocks. The
        /// display link applies the requested state on the main thread
        /// shortly after, because starting and stopping a CVDisplayLink
        /// anywhere else can deadlock against CoreVideo's own display
        /// reconfiguration handling. See `renderer/DisplayLink.zig`
        /// for the full explanation.
        fn syncDisplayLink(
            self: *Self,
            display_id: ?u32,
            draw_now: ?*xev.Async,
        ) void {
            if (comptime DisplayLink == void) return;

            const display_link = self.display_link orelse display_link: {
                if (!self.config.vsync) return;
                const callback = draw_now orelse return;
                const result = DisplayLink.create(
                    self.alloc,
                    xev.Async,
                    &displayLinkCallback,
                    callback,
                ) catch |err| {
                    // A locked macOS session can temporarily have no active
                    // displays. Rendering continues without vsync and the
                    // next call to this function tries again.
                    log.warn("error creating display link; using fallback rendering err={}", .{err});
                    return;
                };

                self.display_link = result;
                log.info("created display link", .{});
                break :display_link result;
            };

            if (display_id) |id| display_link.setDisplay(id);

            const should_run =
                // Non-visible windows never vsync
                self.visible and
                // Only vsync if we have cell or image changes or animation
                (self.cells_rebuilt or
                    self.images_rebuilt or
                    self.animationWake() != null);

            display_link.setRunning(should_run);
        }

        /// The pane zoom needs the zoom uniforms in the shaders. The Metal
        /// shaders have them; the OpenGL shaders are not changed, so an
        /// OpenGL renderer always draws at 1x.
        const zoom_supported = @hasField(shaderpkg.Uniforms, "zoom");

        /// See `zoom_glyphs`.
        const ZoomGlyphs = struct {
            grid: font.SharedGrid,
            /// The metric modifiers of `grid` (`SharedGrid.initZoomed`).
            modifiers: font.Metrics.ModifierSet = .{},
            /// The zoom scale `grid` was built for.
            scale: f64,
        };

        /// The grid that renders glyphs: the zoomed glyph grid while there
        /// is one, else `font_grid`.
        fn glyphGrid(self: *const Self) *font.SharedGrid {
            return if (self.zoom_glyphs) |z| &z.grid else self.font_grid;
        }

        /// Render a glyph that `font_grid` shaped, from `glyphGrid`, with
        /// the metrics of that grid. A font index that the zoomed glyph
        /// grid does not have yet (the base found a new fallback face)
        /// gets its face first.
        fn renderGlyph(
            self: *Self,
            index: font.Collection.Index,
            glyph_index: u32,
            opts: font.Glyph.RenderOptions,
        ) font.SharedGrid.RenderGlyphError!font.SharedGrid.Render {
            const z = self.zoom_glyphs orelse {
                var o = opts;
                o.grid_metrics = self.grid_metrics;
                return self.font_grid.renderGlyph(self.alloc, index, glyph_index, o);
            };
            var o = opts;
            o.grid_metrics = z.grid.metrics;
            return z.grid.renderGlyph(self.alloc, index, glyph_index, o) catch |err| switch (err) {
                error.IndexOutOfBounds => {
                    z.grid.mirror(self.alloc, self.font_grid) catch |mirror_err| {
                        log.warn("error adding a face to the zoomed glyphs err={}", .{mirror_err});
                        return err;
                    };
                    return z.grid.renderGlyph(self.alloc, index, glyph_index, o);
                },
                else => err,
            };
        }

        /// `SharedGrid.renderCodepoint` through `renderGlyph`: `font_grid`
        /// finds the face and the glyph, so that the zoomed glyph grid
        /// never finds a face of its own.
        fn renderCodepoint(
            self: *Self,
            cp: u32,
            style: font.Style,
            p: ?font.Presentation,
            opts: font.Glyph.RenderOptions,
        ) !?font.SharedGrid.Render {
            const g = try self.font_grid.codepointGlyph(self.alloc, cp, style, p) orelse
                return null;
            return try self.renderGlyph(g.index, g.glyph_index, opts);
        }

        /// A distance in base pixels (a shaper offset) in the pixels of
        /// the grid that renders glyphs: times the zoomed cell over the
        /// base cell on each axis.
        fn glyphPixels(self: *const Self, x: i32, y: i32) [2]i32 {
            const z = self.zoom_glyphs orelse return .{ x, y };
            const sx = @as(f64, @floatFromInt(z.grid.metrics.cell_width)) /
                @as(f64, @floatFromInt(self.grid_metrics.cell_width));
            const sy = @as(f64, @floatFromInt(z.grid.metrics.cell_height)) /
                @as(f64, @floatFromInt(self.grid_metrics.cell_height));
            return .{
                @intFromFloat(@round(@as(f64, @floatFromInt(x)) * sx)),
                @intFromFloat(@round(@as(f64, @floatFromInt(y)) * sy)),
            };
        }

        /// Make each frame copy the atlas textures again at its next draw,
        /// after the grid that renders glyphs changed.
        fn resetAtlasStamps(self: *Self) void {
            if (self.swap_chain) |*sc| for (&sc.frames) |*frame| {
                frame.grayscale_modified = 0;
                frame.color_modified = 0;
            };
            if (self.swap_chain != null) self.atlas_resync_frames = SwapChain.buf_count;
        }

        /// Free the zoomed glyph grid. Caller must hold the draw mutex.
        fn dropZoomGlyphs(self: *Self) void {
            const z = self.zoom_glyphs orelse return;
            z.grid.deinit(self.alloc);
            z.modifiers.deinit(self.alloc);
            self.alloc.destroy(z);
            self.zoom_glyphs = null;
            self.resetAtlasStamps();
            self.markDirty();
        }

        fn buildZoomGlyphs(self: *Self, scale: f64) !void {
            const z = try self.alloc.create(ZoomGlyphs);
            errdefer self.alloc.destroy(z);
            z.* = .{ .grid = undefined, .scale = scale };
            errdefer z.modifiers.deinit(self.alloc);
            const cell = renderer.Zoom.zoomedCell(scale, self.size.cell);
            z.grid = try font.SharedGrid.initZoomed(
                self.alloc,
                self.font_grid,
                scale,
                cell.width,
                cell.height,
                &z.modifiers,
            );
            self.zoom_glyphs = z;
            self.resetAtlasStamps();
            self.markDirty();
        }

        /// Take the zoom the host asked for (`Surface.setZoom`) for this
        /// frame: the drawn transform, and the zoomed glyph grid for its
        /// scale. A change of the pan only changes uniforms. A change of
        /// the scale builds a new glyph grid and rebuilds every cell (the
        /// atlas positions change); a zoom back to 1x frees the grid.
        ///
        /// Caller must hold the draw mutex.
        fn applyZoom(self: *Self, request: renderer.Zoom) void {
            const view: renderer.Zoom.View = if (comptime zoom_supported)
                request.view(self.size)
            else
                .identity;

            if (self.zoom_glyphs) |z| {
                if (z.scale != view.scale) self.dropZoomGlyphs();
            }
            if (view.scale == 1) self.zoom_glyphs_failed = 1;
            if (view.scale != 1 and self.zoom_glyphs == null and
                self.zoom_glyphs_failed != view.scale)
            {
                self.buildZoomGlyphs(view.scale) catch |err| {
                    log.warn("error building the zoomed glyphs scale={} err={}", .{ view.scale, err });
                    self.zoom_glyphs_failed = view.scale;
                    // The base glyphs draw scaled, from other atlas positions.
                    self.markDirty();
                };
            }

            self.zoom_view = view;
            self.updateZoomUniforms();
        }

        /// Update the uniforms of the pane zoom from `zoom_view` and the
        /// grid that renders glyphs. Caller must hold the draw mutex.
        fn updateZoomUniforms(self: *Self) void {
            if (comptime !zoom_supported) return;
            const v = self.zoom_view;
            const pad_x: f64 = @floatFromInt(self.size.padding.left);
            const pad_y: f64 = @floatFromInt(self.size.padding.top);
            // In grid pixels: a grid pixel p draws at scale * p + offset.
            self.uniforms.zoom = .{
                @floatCast(v.scale_x),
                @floatCast(v.scale_y),
                @floatCast(v.offset_x + (v.scale_x - 1) * pad_x),
                @floatCast(v.offset_y + (v.scale_y - 1) * pad_y),
            };
            // A glyph is drawn at the zoom, from atlas pixels of the cell
            // size of the grid that rendered it.
            const grid = self.glyphGrid();
            const base_w: f64 = @floatFromInt(self.grid_metrics.cell_width);
            const base_h: f64 = @floatFromInt(self.grid_metrics.cell_height);
            const glyph_w: f64 = @floatFromInt(grid.metrics.cell_width);
            const glyph_h: f64 = @floatFromInt(grid.metrics.cell_height);
            self.uniforms.glyph_cell = .{
                @floatCast(v.scale_x * base_w / glyph_w),
                @floatCast(v.scale_y * base_h / glyph_h),
                @floatCast(glyph_w),
                @floatCast(glyph_h),
            };
        }

        /// Set the new font grid.
        ///
        /// Must be called on the render thread.
        pub fn setFontGrid(self: *Self, grid: *font.SharedGrid) void {
            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            // Update our grid. The zoomed glyphs mirror the old grid; the
            // next frame builds them again from this one.
            self.dropZoomGlyphs();
            self.zoom_glyphs_failed = 1;
            self.font_grid = grid;

            // Update all our textures so that they sync on the next frame.
            // We can modify this without a lock because the GPU does not
            // touch this data. A released swap chain is rebuilt with
            // fresh frames that sync all textures on first use.
            self.resetAtlasStamps();

            // Get our metrics from the grid. This doesn't require a lock because
            // the metrics are never recalculated.
            const metrics = grid.metrics;
            self.grid_metrics = metrics;

            // The smooth cursor's rect is in pixels of the old cells; it
            // starts over wherever the next frame puts it.
            self.cursor_glide = null;

            // Reset our shaper cache. If our font changed (not just the size) then
            // the data in the shaper cache may be invalid and cannot be used, so we
            // always clear the cache just in case.
            const font_shaper_cache = font.ShaperCache.init();
            self.font_shaper_cache.deinit(self.alloc);
            self.font_shaper_cache = font_shaper_cache;

            // Update cell size.
            self.size.cell = .{
                .width = metrics.cell_width,
                .height = metrics.cell_height,
            };

            // Update relevant uniforms
            self.updateFontGridUniforms();

            // Force a full rebuild, because cached rows may still reference
            // an outdated atlas from the old grid and this can cause garbage
            // to be rendered.
            self.markDirty();
        }

        /// Update uniforms that are based on the font grid.
        ///
        /// Caller must hold the draw mutex.
        fn updateFontGridUniforms(self: *Self) void {
            self.uniforms.cell_size = .{
                @floatFromInt(self.grid_metrics.cell_width),
                @floatFromInt(self.grid_metrics.cell_height),
            };
            self.updateZoomUniforms();
        }

        /// Update the frame data.
        pub fn updateFrame(
            self: *Self,
            state: *renderer.State,
            cursor_blink_visible: bool,
        ) Allocator.Error!void {
            // CoreText shaping accumulates objects for deferred release over
            // the course of a frame. Always flush those objects, including
            // when rebuilding the frame fails due to memory pressure.
            defer self.font_shaper.endFrame();

            // We fully deinit and reset the terminal state every so often
            // so that a particularly large terminal state doesn't cause
            // the renderer to hold on to retained memory.
            //
            // Frame count is ~12 minutes at 120Hz.
            const max_terminal_state_frame_count = 100_000;
            if (self.terminal_state_frame_count >= max_terminal_state_frame_count) {
                self.terminal_state.deinit(self.alloc);
                self.terminal_state = .empty;
                self.terminal_state_frame_count = 0;
            }
            self.terminal_state_frame_count += 1;

            // Create an arena for all our temporary allocations while rebuilding
            var arena = ArenaAllocator.init(self.alloc);
            defer arena.deinit();
            const arena_alloc = arena.allocator();

            // Data we extract out of the critical area.
            const Critical = struct {
                links: terminal.RenderState.CellSet,
                mouse: renderer.State.Mouse,
                preedit: ?renderer.State.Preedit,
                scrollbar: terminal.Scrollbar,
                overlay_features: []const Overlay.Feature,
                zoom: renderer.Zoom,
            };

            // Update all our data as tightly as possible within the mutex.
            var critical: Critical = critical: {
                // NOTE: This code needs be updated to 0.16.0 before you
                // un-comment it ;)
                //
                // const start = try std.time.Instant.now();
                // const start_micro = std.time.microTimestamp();
                // defer {
                //     const end = std.time.Instant.now() catch unreachable;
                //     std.log.err("[updateFrame critical time] start={}\tduration={} us", .{ start_micro, end.since(start) / std.time.ns_per_us });
                // }

                state.lockDemand(global.io());
                defer state.unlockDemand(global.io());

                // If we're in a synchronized output state, we pause all rendering.
                if (state.terminal.modes.get(.synchronized_output)) {
                    log.debug("synchronized output started, skipping render", .{});
                    return;
                }

                // If scroll-to-bottom on output is enabled, check if the final line
                // changed by comparing the bottom-right pin. If the node pointer or
                // y offset changed, new content was added to the screen.
                // Update this BEFORE we update our render state so we can
                // draw the new scrolled data immediately.
                if (self.config.scroll_to_bottom_on_output) scroll: {
                    const br = state.terminal.screens.active.pages.getBottomRight(.screen) orelse break :scroll;

                    // If the pin hasn't changed, then don't scroll.
                    if (self.last_bottom_node == @intFromPtr(br.node) and
                        self.last_bottom_y == br.y) break :scroll;

                    // Update tracked pin state for next frame
                    self.last_bottom_node = @intFromPtr(br.node);
                    self.last_bottom_y = br.y;

                    // Scroll
                    state.terminal.scrollViewport(.bottom);
                }

                // Advance any running Kitty graphics animations to the
                // frame due now, and remember when the next frame is
                // due (as an absolute deadline, see animationWake) so
                // the renderer thread can schedule a wakeup for it.
                //
                // This runs before the render state update. Advancing
                // a frame gives the image a new generation, so the
                // update then reports placements with the new frame,
                // and the frame is uploaded and drawn right away.
                self.kitty_animation_next_ms = next: {
                    // Likely case: we have no kitty images, so do nothing.
                    const storage = &state.terminal.screens.active.kitty_images;
                    if (storage.images.count() == 0) break :next null;

                    const now: std.Io.Timestamp = .now(global.io(), .awake);
                    const base = self.kitty_animation_clock orelse base: {
                        self.kitty_animation_clock = now;
                        break :base now;
                    };
                    const now_ms: u64 = @intCast(@divTrunc(
                        base.durationTo(now).nanoseconds,
                        std.time.ns_per_ms,
                    ));
                    const delay = storage.animationTick(
                        global.io(),
                        now_ms,
                    ) orelse break :next null;
                    break :next now_ms + delay;
                };

                // Begin the update of our terminal state. Work that
                // doesn't require terminal access (e.g. style
                // denormalization) is deferred to the endUpdate call
                // outside of this critical section, keeping our lock
                // hold time as short as possible.
                //
                // Smooth scrolling by rows: advance the viewport's move
                // before the shift is resolved, so this frame draws it.
                //
                // A keyboard move of the viewport (copy mode scrolling to
                // its head) eases in the plain mode too: the surface flags
                // its offset as a move, not a gesture remainder.
                if (self.config.smooth_scroll and
                    (self.config.smooth_scroll_rows or
                        state.terminal.screens.active.viewport_offset_eases))
                {
                    self.decayViewportScroll(state.terminal.screens.active);
                } else {
                    self.viewport_anim_tick = null;
                }

                // Smooth scrolling captures the rows a shifted grid reveals
                // as overscan; with it off this is a plain beginUpdate.
                try self.terminal_state.beginShiftedUpdate(
                    self.alloc,
                    state.terminal,
                    self.viewportGeometry(),
                );

                // Region scrolls since the last frame, to animate. They
                // are applied in rebuildCells, which still has the previous
                // frame's cells to make ghost rows from. The hit test has
                // to know about them now: the terminal's rows have moved,
                // and what is on screen hasn't.
                {
                    const scrolls = &state.terminal.screens.active.region_scrolls;
                    if (self.config.smooth_scroll) {
                        for (scrolls.slice()) |scroll| {
                            self.pending_region_scrolls.append(self.alloc, scroll) catch break;
                        }
                        self.regionsScrolled(scrolls.slice());
                    }
                    scrolls.clear();
                }

                // If our terminal state is dirty at all we need to redo
                // the viewport search.
                if (self.terminal_state.dirty != .false) {
                    state.terminal.flags.search_viewport_dirty = true;
                }

                // Get our scrollbar out of the terminal. We synchronize
                // the scrollbar read with frame data updates because this
                // naturally limits the number of calls to this method (it
                // can be expensive) and also makes it so we don't need another
                // cross-thread mailbox message within the IO path.
                const scrollbar = state.terminal.screens.active.pages.scrollbar();

                // Get our preedit state
                const preedit: ?renderer.State.Preedit = preedit: {
                    const p = state.preedit orelse break :preedit null;
                    break :preedit try p.clone(arena_alloc);
                };

                // Rebuild our Kitty image placements when the placements
                // or the images changed. The render state update above
                // has already positioned every placement, so this is
                // cheap. Most frames that only change text skip it.
                if (self.images.kittyRequiresUpdate(
                    state.terminal,
                    &self.terminal_state,
                )) {
                    // We need to grab the draw mutex since this updates
                    // our image state that drawFrame uses.
                    self.draw_mutex.lockUncancelable(global.io());
                    defer self.draw_mutex.unlock(global.io());
                    self.images.kittyUpdate(
                        self.alloc,
                        state.terminal,
                        &self.terminal_state,
                    );
                    self.images_rebuilt = true;
                }

                // Get our OSC8 links we're hovering if we have a mouse.
                // This requires terminal state because of URLs.
                const links: terminal.RenderState.CellSet = osc8: {
                    // If our mouse isn't hovering, we have no links.
                    const vp = state.mouse.point orelse break :osc8 .empty;

                    // If the right mods aren't pressed, then we can't match.
                    if (!state.mouse.mods.equal(inputpkg.ctrlOrSuper(.{})))
                        break :osc8 .empty;

                    break :osc8 self.terminal_state.linkCells(
                        arena_alloc,
                        vp,
                    ) catch |err| {
                        log.warn("error searching for OSC8 links err={}", .{err});
                        break :osc8 .empty;
                    };
                };

                const overlay_features: []const Overlay.Feature = overlay: {
                    const insp = state.inspector orelse break :overlay &.{};
                    const renderer_info = insp.rendererInfo();
                    break :overlay renderer_info.overlayFeatures(
                        arena_alloc,
                    ) catch &.{};
                };

                break :critical .{
                    .links = links,
                    .mouse = state.mouse,
                    .preedit = preedit,
                    .scrollbar = scrollbar,
                    .overlay_features = overlay_features,
                    .zoom = state.zoom,
                };
            };

            // Outside the critical area, complete the update we began
            // within it. This must be done before anything reads the
            // render state (e.g. rebuildCells).
            self.terminal_state.endUpdate();

            // Outside the critical area we can update our links to contain
            // our regex results.
            self.config.links.renderCellMap(
                arena_alloc,
                &critical.links,
                &self.terminal_state,
                state.mouse.point,
                state.mouse.mods,
            ) catch |err| {
                log.warn("error searching for regex links err={}", .{err});
            };

            // Clear our highlight state and update.
            if (self.search_matches_dirty or self.terminal_state.dirty != .false) {
                self.search_matches_dirty = false;

                // Clear the prior highlights
                const row_data = self.terminal_state.row_data.slice();
                var any_dirty: bool = false;
                for (
                    row_data.items(.highlights),
                    row_data.items(.dirty),
                ) |*highlights, *dirty| {
                    if (highlights.items.len > 0) {
                        highlights.clearRetainingCapacity();
                        dirty.* = true;
                        any_dirty = true;
                    }
                }
                if (any_dirty and self.terminal_state.dirty == .false) {
                    self.terminal_state.dirty = .partial;
                }

                // NOTE: The order below matters. Highlights added earlier
                // will take priority.

                if (self.search_selected_match) |m| {
                    self.terminal_state.updateHighlightsFlattened(
                        self.alloc,
                        @backingInt(HighlightTag.search_match_selected),
                        &.{m.match},
                    ) catch |err| {
                        // Not a critical error, we just won't show highlights.
                        log.warn("error updating search selected highlight err={}", .{err});
                    };
                }

                if (self.search_matches) |m| {
                    self.terminal_state.updateHighlightsFlattened(
                        self.alloc,
                        @backingInt(HighlightTag.search_match),
                        m.matches,
                    ) catch |err| {
                        // Not a critical error, we just won't show highlights.
                        log.warn("error updating search highlights err={}", .{err});
                    };
                }
            }

            // From this point forward no more errors.
            errdefer comptime unreachable;

            // Reset our dirty state after updating.
            defer self.terminal_state.dirty = .false;

            // Rebuild the overlay image if we have one. We can do this
            // outside of any critical areas.
            self.rebuildOverlay(
                critical.overlay_features,
            ) catch |err| {
                log.warn(
                    "error rebuilding overlay surface err={}",
                    .{err},
                );
            };

            // Acquire the draw mutex for all remaining state updates.
            {
                self.draw_mutex.lockUncancelable(global.io());
                defer self.draw_mutex.unlock(global.io());

                // The zoom first: a new zoomed glyph grid makes the cells
                // below rebuild from it.
                self.applyZoom(critical.zoom);

                // Build our GPU cells
                self.rebuildCells(
                    critical.preedit,
                    renderer.cursorStyle(&self.terminal_state, .{
                        .preedit = critical.preedit != null,
                        .focused = self.focused,
                        .blink_visible = cursor_blink_visible,
                    }),
                    &critical.links,
                ) catch |err| {
                    // This means we weren't able to allocate our buffer
                    // to update the cells. In this case, we continue with
                    // our old buffer (frozen contents) and log it.
                    comptime assert(@TypeOf(err) == error{OutOfMemory});
                    log.warn("error rebuilding GPU cells err={}", .{err});
                };

                // The scrollbar is only emitted during draws so we also
                // check the scrollbar cache here and update if needed.
                // This is pretty fast.
                if (!self.scrollbar.eql(critical.scrollbar)) {
                    self.scrollbar = critical.scrollbar;
                    self.scrollbar_dirty = true;
                }

                // Update our background color
                self.uniforms.bg_color = .{
                    self.terminal_state.colors.background.r,
                    self.terminal_state.colors.background.g,
                    self.terminal_state.colors.background.b,
                    @intFromFloat(@round(self.config.background_opacity * 255.0)),
                };

                // If we're on macOS and have glass styles, we remove
                // the background opacity because the glass effect handles
                // it.
                if (comptime builtin.target.os.tag == .macos) switch (self.config.background_blur) {
                    .@"macos-glass-regular",
                    .@"macos-glass-clear",
                    => self.uniforms.bg_color[3] = 0,

                    else => {},
                };

                // The embedder composites the default background itself —
                // the same effect as the glass styles above, but independent
                // of blur mode and platform. Explicit cell backgrounds are
                // unaffected (they follow `background-opacity-cells`).
                if (self.config.background_default_transparent) {
                    self.uniforms.bg_color[3] = 0;
                }

                // Prepare our overlay image for upload (or unload). This
                // has to use our general allocator since it modifies
                // state that survives frames.
                self.images.overlayUpdate(
                    self.alloc,
                    self.overlay,
                ) catch |err| {
                    log.warn("error updating overlay images err={}", .{err});
                };

                // Update custom shader uniforms that depend on terminal state.
                self.updateCustomShaderUniformsFromState();
            }

            // Start the display link now that the rebuilt frame is ready.
            self.syncDisplayLink(null, null);
        }

        /// Draw the frame to the screen.
        ///
        /// If `sync` is true, this will synchronously block until
        /// the frame is finished drawing and has been presented.
        pub fn drawFrame(
            self: *Self,
            sync: bool,
        ) !void {
            // Everything that touches draw state happens under the draw
            // mutex. The display link is synced after the mutex is
            // released. It doesn't need the lock, and this keeps the
            // critical section to just drawing.
            const sync_display_link = locked: {
                self.draw_mutex.lockUncancelable(global.io());
                defer self.draw_mutex.unlock(global.io());
                break :locked try self.drawFrameLocked(sync);
            };

            if (sync_display_link) self.syncDisplayLink(null, null);
        }

        /// The body of `drawFrame`. Must be called with `draw_mutex` held.
        ///
        /// Returns true if the display link should be resynced once the
        /// draw mutex is released. This is only ever true on the no-redraw
        /// path, which a sync draw never takes. Sync draws come from the
        /// main thread, so this keeps `syncDisplayLink` on the render
        /// thread as its contract requires.
        fn drawFrameLocked(
            self: *Self,
            sync: bool,
        ) !bool {
            // After the graphics API is complete (so we defer) we want to
            // update our scrollbar state.
            defer if (self.scrollbar_dirty) {
                // Fail instantly if the surface mailbox if full, we'll just
                // get it on the next frame.
                if (self.surface_mailbox.push(.{
                    .scrollbar = self.scrollbar,
                }, .instant) > 0) self.scrollbar_dirty = false;
            };

            // Let our graphics API do any bookkeeping, etc.
            // that it needs to do before / after `drawFrame`.
            self.api.drawFrameStart();
            defer self.api.drawFrameEnd();

            // Only a draw that waits keeps the wait. Any other way out ends
            // it, so no animation wake runs for a surface that can't draw.
            var waits = false;
            defer if (!waits) {
                self.target_wait = .{};
            };

            // Retrieve the most up-to-date surface size from the Graphics API
            const surface_size = try self.api.surfaceSize();

            // If either of our surface dimensions is zero
            // then drawing is absurd, so we just return.
            if (surface_size.width == 0 or surface_size.height == 0) return false;

            // If we have no graphics context we can't draw. This is
            // only the case while unrealized (GTK) or after the render
            // thread exits; displayRealized rebuilds the swap chain.
            if (!self.display_realized) return false;

            // Get our swap chain, rebuilding it if it was released
            // while we were hidden. Rebuilding is deferred to draw
            // time because resource creation must happen somewhere
            // our graphics API allows it (OpenGL requires a current
            // context, which drawFrame guarantees).
            const swap_chain: *SwapChain, const swap_chain_rebuilt: bool =
                if (self.swap_chain) |*sc| .{ sc, false } else rebuild: {
                    self.swap_chain = try SwapChain.init(
                        self.api,
                        self.has_custom_shaders,
                    );
                    // New targets are nonvolatile and drew no frame.
                    self.idle_targets = .{};
                    break :rebuild .{ &self.swap_chain.?, true };
                };

            const size_changed =
                self.size.screen.width != surface_size.width or
                self.size.screen.height != surface_size.height;

            // Conditions under which we need to draw the frame, otherwise we
            // don't need to since the previous frame should be identical.
            //
            // While any animation is in progress (a pending animation wake)
            // every draw must actually render.
            const needs_redraw =
                size_changed or
                swap_chain_rebuilt or
                self.cells_rebuilt or
                self.images_rebuilt or
                self.animationWake() != null or
                sync;

            if (!needs_redraw) {
                // Ask our caller to resync the display link once the draw
                // mutex is released, because we can probably pause the
                // display link at this point.
                return true;
            }

            // Draw later when the screen still shows the next target. What
            // needs the redraw stays set, so the next refresh of the display
            // draws it, or the animation wake where no display link runs. A
            // sync draw can't wait: the main thread, which moves the layer to
            // another target, is in this call. A target that this frame
            // replaces (another size or config) needs no wait.
            if (comptime tracks_screen) {
                const next = swap_chain.peekFrame();
                const on_screen = !sync and
                    next.target.width == surface_size.width and
                    next.target.height == surface_size.height and
                    next.target_config_modified == self.target_config_modified and
                    self.isOnScreen(&next.target);
                waits = self.target_wait.wait(on_screen, awakeNanoseconds());
                if (waits) return false;
            }

            self.cells_rebuilt = false;
            self.images_rebuilt = false;

            // Wait for a frame to be available.
            const frame = swap_chain.nextFrame();
            errdefer swap_chain.releaseFrame();
            // log.debug("drawing frame index={}", .{swap_chain.frame_index});

            // If we need to reinitialize our shaders, do so.
            if (self.reinitialize_shaders) {
                self.reinitialize_shaders = false;
                self.shaders.deinit(self.alloc);
                try self.initShaders();
            }

            // Our shaders should not be defunct at this point.
            assert(!self.shaders.defunct);

            // If we have custom shaders, make sure we have the
            // custom shader state in our frame state, otherwise
            // if we have a state but don't need it we remove it.
            if (self.has_custom_shaders) {
                if (frame.custom_shader_state == null) {
                    frame.custom_shader_state = try .init(self.api);
                    try frame.custom_shader_state.?.resize(
                        self.api,
                        surface_size.width,
                        surface_size.height,
                    );
                }
            } else if (frame.custom_shader_state) |*state| {
                state.deinit();
                frame.custom_shader_state = null;
            }

            // If our stored size doesn't match the
            // surface size we need to update it.
            if (size_changed) {
                self.size.screen = .{
                    .width = surface_size.width,
                    .height = surface_size.height,
                };
                self.updateScreenSizeUniforms();
            }

            // If this frame's target isn't the correct size, or the target
            // config has changed (such as when the blending mode changes),
            // remove it and replace it with a new one with the right values.
            if (frame.target.width != self.size.screen.width or
                frame.target.height != self.size.screen.height or
                frame.target_config_modified != self.target_config_modified)
            {
                try frame.resize(
                    self.api,
                    self.size.screen.width,
                    self.size.screen.height,
                );
                frame.target_config_modified = self.target_config_modified;
            }

            // An idle target can have lost its memory. This frame clears
            // the target before it draws, so only keep the memory again.
            if (comptime purgeable_targets) {
                if (self.idle_targets.draw(
                    swap_chain.frame_index,
                    awakeNanoseconds(),
                )) frame.target.setVolatile(false);
            }

            // Upload images to the GPU as necessary.
            _ = self.images.upload(self.alloc, &self.api);

            // Upload the background image to the GPU as necessary.
            try self.uploadBackgroundImage();

            // Update per-frame custom shader uniforms.
            try self.updateCustomShaderUniformsForFrame();

            // Region scroll animations and the smooth cursor move every
            // drawn frame; the cursor goes second to ride a region's shift.
            self.tickRegionAnims();
            self.tickCursorGlide();

            // Setup our frame data. Ghost rows ride along after the live
            // cells: background rows appended to the buffer, glyphs as one
            // more row list.
            try frame.uniforms.sync(&.{self.uniforms});
            const fg_count = if (self.ghost_bg_upload.items.len > 0) ghosts: {
                self.fg_upload_lists.clearRetainingCapacity();
                try self.fg_upload_lists.appendSlice(self.alloc, self.cells.fg_rows);
                try self.fg_upload_lists.append(self.alloc, self.ghost_fg_upload);

                var bg = try std.ArrayListUnmanaged(shaderpkg.CellBg).initCapacity(
                    self.alloc,
                    self.cells.bg_cells.len + self.ghost_bg_upload.items.len,
                );
                defer bg.deinit(self.alloc);
                bg.appendSliceAssumeCapacity(self.cells.bg_cells);
                bg.appendSliceAssumeCapacity(self.ghost_bg_upload.items);
                try frame.cells_bg.sync(bg.items);
                break :ghosts try frame.cells.syncFromArrayLists(self.fg_upload_lists.items);
            } else plain: {
                try frame.cells_bg.sync(self.cells.bg_cells);
                break :plain try frame.cells.syncFromArrayLists(self.cells.fg_rows);
            };

            // If our background image buffer has changed, sync it.
            if (frame.bg_image_buffer_modified != self.bg_image_buffer_modified) {
                try frame.bg_image_buffer.sync(&.{self.bg_image_buffer});

                frame.bg_image_buffer_modified = self.bg_image_buffer_modified;
            }

            // If our font atlas changed, sync the texture data. The atlas
            // is the zoomed glyph grid's while the picture is zoomed.
            // After a change of that grid, copy it even if it did not
            // change: an atlas that was never modified has a stamp of 0.
            const glyph_grid = self.glyphGrid();
            const resync = self.atlas_resync_frames > 0;
            if (resync) self.atlas_resync_frames -= 1;
            texture: {
                const modified = glyph_grid.atlas_grayscale.modified.load(.monotonic);
                if (!resync and modified <= frame.grayscale_modified) break :texture;
                glyph_grid.lock.lockSharedUncancelable(global.io());
                defer glyph_grid.lock.unlockShared(global.io());
                frame.grayscale_modified = glyph_grid.atlas_grayscale.modified.load(.monotonic);
                try self.syncAtlasTexture(&glyph_grid.atlas_grayscale, &frame.grayscale);
            }
            texture: {
                const modified = glyph_grid.atlas_color.modified.load(.monotonic);
                if (!resync and modified <= frame.color_modified) break :texture;
                glyph_grid.lock.lockSharedUncancelable(global.io());
                defer glyph_grid.lock.unlockShared(global.io());
                frame.color_modified = glyph_grid.atlas_color.modified.load(.monotonic);
                try self.syncAtlasTexture(&glyph_grid.atlas_color, &frame.color);
            }

            // Get a frame context from the graphics API.
            var frame_ctx = try self.api.beginFrame(self, &frame.target);
            defer frame_ctx.complete(sync);

            // What the hit test undoes once this frame is on screen.
            self.presented_regions.drew(
                global.io(),
                swap_chain.frame_index,
                if (@hasDecl(GraphicsAPI, "targetIdentity"))
                    GraphicsAPI.targetIdentity(&frame.target)
                else
                    0,
                self.drawnRegionShifts(),
                self.zoom_view,
            );

            {
                var pass = frame_ctx.renderPass(&.{.{
                    .target = if (frame.custom_shader_state) |state|
                        .{ .texture = state.back_texture }
                    else
                        .{ .target = frame.target },
                    .clear_color = .{ 0.0, 0.0, 0.0, 0.0 },
                }});
                defer pass.complete();

                // First we draw our background image, if we have one.
                // The bg image shader also draws the main bg color.
                //
                // Otherwise, if we don't have a background image, we
                // draw the background color by itself in its own step.
                //
                // NOTE: We don't use the clear_color for this because that
                //       would require us to do color space conversion on the
                //       CPU-side. In the future when we have utilities for
                //       that we should remove this step and use clear_color.

                if (self.bg_image) |img| switch (img) {
                    .ready => |texture| pass.step(.{
                        .pipeline = self.shaders.pipelines.bg_image,
                        .uniforms = frame.uniforms.buffer,
                        .buffers = &.{frame.bg_image_buffer.buffer},
                        .textures = &.{texture},
                        .draw = .{ .type = .triangle, .vertex_count = 3 },
                    }),
                    else => {},
                } else {
                    pass.step(.{
                        .pipeline = self.shaders.pipelines.bg_color,
                        .uniforms = frame.uniforms.buffer,
                        .buffers = &.{ null, frame.cells_bg.buffer },
                        .draw = .{ .type = .triangle, .vertex_count = 3 },
                    });
                }

                // Then we draw any kitty images that need
                // to be behind text AND cell backgrounds.
                self.images.draw(
                    &self.api,
                    self.shaders.pipelines.image,
                    &pass,
                    .kitty_below_bg,
                );

                // Then we draw any opaque cell backgrounds.
                pass.step(.{
                    .pipeline = self.shaders.pipelines.cell_bg,
                    .uniforms = frame.uniforms.buffer,
                    .buffers = &.{ null, frame.cells_bg.buffer },
                    .draw = .{ .type = .triangle, .vertex_count = 3 },
                });

                // Kitty images between cell backgrounds and text.
                self.images.draw(
                    &self.api,
                    self.shaders.pipelines.image,
                    &pass,
                    .kitty_below_text,
                );

                // Text.
                pass.step(.{
                    .pipeline = self.shaders.pipelines.cell_text,
                    .uniforms = frame.uniforms.buffer,
                    .buffers = &.{
                        frame.cells.buffer,
                        frame.cells_bg.buffer,
                    },
                    .textures = &.{
                        frame.grayscale,
                        frame.color,
                    },
                    .draw = .{
                        .type = .triangle_strip,
                        .vertex_count = 4,
                        .instance_count = fg_count,
                    },
                });

                // Kitty images in front of text.
                self.images.draw(
                    &self.api,
                    self.shaders.pipelines.image,
                    &pass,
                    .kitty_above_text,
                );

                // Debug overlay. We do this before any custom shader state
                // because our debug overlay is aligned with the grid.
                if (self.overlay != null) self.images.draw(
                    &self.api,
                    self.shaders.pipelines.image,
                    &pass,
                    .overlay,
                );
            }

            // If we have custom shaders, then we render them.
            if (frame.custom_shader_state) |*state| {
                // Sync our uniforms.
                try state.uniforms.sync(&.{self.custom_shader_uniforms});

                for (self.shaders.post_pipelines, 0..) |pipeline, i| {
                    defer state.swap();

                    var pass = frame_ctx.renderPass(&.{.{
                        .target = if (i < self.shaders.post_pipelines.len - 1)
                            .{ .texture = state.front_texture }
                        else
                            .{ .target = frame.target },
                        .clear_color = .{ 0.0, 0.0, 0.0, 0.0 },
                    }});
                    defer pass.complete();

                    pass.step(.{
                        .pipeline = pipeline,
                        .uniforms = state.uniforms.buffer,
                        .textures = &.{state.back_texture},
                        .samplers = &.{state.sampler},
                        .draw = .{
                            .type = .triangle,
                            .vertex_count = 3,
                        },
                    });
                }
            }

            return false;
        }

        // Callback from the graphics API when a frame is completed.
        pub fn frameCompleted(
            self: *Self,
            health: Health,
        ) void {
            // If our health value hasn't changed, then we do nothing. We don't
            // do a cmpxchg here because strict atomicity isn't important.
            if (self.health.load(.seq_cst) != health) {
                self.health.store(health, .seq_cst);

                // Our health value changed, so we notify the surface so that it
                // can do something about it. Not forever: on teardown the
                // app thread that drains this queue joins the renderer
                // thread and then waits for the frame we release below
                // (renderer.State.closing).
                _ = self.surface_mailbox.push(.{
                    .renderer_health = health,
                }, .{ .abort = &self.surface_mailbox.surface.renderer_state.closing });
            }

            // Always release our semaphore. The swap chain is
            // guaranteed to exist here: it is only torn down after
            // waiting for all in-flight frames to complete, and this
            // callback is what signals that completion.
            self.swap_chain.?.releaseFrame();
        }

        /// Call this any time the background image path changes.
        ///
        /// Caller must hold the draw mutex.
        fn prepBackgroundImage(self: *Self) !void {
            // Then we try to load the background image if we have a path.
            if (self.config.bg_image) |p| load_background: {
                const path = switch (p) {
                    .required, .optional => |slice| slice,
                };

                // Open the file
                var file = std.Io.Dir.openFileAbsolute(
                    global.io(),
                    path,
                    .{},
                ) catch |err| {
                    log.warn(
                        "error opening background image file \"{s}\": {}",
                        .{ path, err },
                    );
                    break :load_background;
                };
                defer file.close(global.io());

                // Read it
                const contents = compat_file.readToEndAlloc(
                    file,
                    self.alloc,
                    std.math.maxInt(u32), // Max size of 4 GiB, for now.
                ) catch |err| {
                    log.warn(
                        "error reading background image file \"{s}\": {}",
                        .{ path, err },
                    );
                    break :load_background;
                };
                defer self.alloc.free(contents);

                // Figure out what type it probably is.
                const file_type = switch (FileType.detect(contents)) {
                    .unknown => FileType.guessFromExtension(
                        std.fs.path.extension(path),
                    ),
                    else => |t| t,
                };

                // Decode it if we know how.
                const image_data = switch (file_type) {
                    .png => try wuffs.png.decode(self.alloc, contents),
                    .jpeg => try wuffs.jpeg.decode(self.alloc, contents),
                    .unknown => {
                        log.warn(
                            "Cannot determine file type for background image file \"{s}\"!",
                            .{path},
                        );
                        break :load_background;
                    },
                    else => |f| {
                        log.warn(
                            "Unsupported file type {} for background image file \"{s}\"!",
                            .{ f, path },
                        );
                        break :load_background;
                    },
                };

                const image: imagepkg.Image = .{
                    .pending = .{
                        .width = image_data.width,
                        .height = image_data.height,
                        .pixel_format = .rgba,
                        .data = image_data.data.ptr,
                    },
                };

                // If we have an existing background image, replace it.
                // Otherwise, set this as our background image directly.
                if (self.bg_image) |*img| {
                    img.markForReplace(self.alloc, image);
                } else {
                    self.bg_image = image;
                }
            } else {
                // If we don't have a background image path, mark our
                // background image for unload if we currently have one.
                if (self.bg_image) |*img| img.markForUnload();
            }
        }

        fn uploadBackgroundImage(self: *Self) !void {
            // Make sure our bg image is uploaded if it needs to be.
            if (self.bg_image) |*bg| {
                if (bg.isUnloading()) {
                    bg.deinit(self.alloc);
                    self.bg_image = null;
                    return;
                }
                if (bg.isPending()) try bg.upload(self.alloc, &self.api);
            }
        }

        /// Update the configuration.
        pub fn changeConfig(self: *Self, config: *DerivedConfig) !void {
            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            // We always redo the font shaper in case font features changed. We
            // could check to see if there was an actual config change but this is
            // easier and rare enough to not cause performance issues.
            {
                var font_shaper = try font.Shaper.init(self.alloc, .{
                    .features = config.font_features.items,
                });
                errdefer font_shaper.deinit();
                self.font_shaper.deinit();
                self.font_shaper = font_shaper;
            }

            // We also need to reset the shaper cache so shaper info
            // from the previous font isn't reused for the new font.
            const font_shaper_cache = font.ShaperCache.init();
            self.font_shaper_cache.deinit(self.alloc);
            self.font_shaper_cache = font_shaper_cache;

            // Set our new minimum contrast
            self.uniforms.min_contrast = config.min_contrast;

            // Set our new color space and blending
            self.uniforms.bools.use_display_p3 = config.colorspace == .@"display-p3";
            self.uniforms.bools.use_linear_blending = config.blending.isLinear();
            self.uniforms.bools.use_linear_correction = config.blending == .@"linear-corrected";

            const bg_image_config_changed =
                self.config.bg_image_fit != config.bg_image_fit or
                self.config.bg_image_position != config.bg_image_position or
                self.config.bg_image_repeat != config.bg_image_repeat or
                self.config.bg_image_opacity != config.bg_image_opacity;

            const bg_image_changed =
                if (self.config.bg_image) |old|
                    if (config.bg_image) |new|
                        !old.equal(new)
                    else
                        true
                else
                    config.bg_image != null;

            const old_blending = self.config.blending;
            const custom_shaders_changed = !self.config.custom_shaders.equal(config.custom_shaders);

            // Toggling smooth-cursor, cursor-trail or cursor-morph starts the
            // cursor over from wherever the rebuild below puts it, drawn the
            // way the new values say.
            if (self.config.smooth_cursor != config.smooth_cursor or
                self.config.cursor_trail != config.cursor_trail or
                self.config.cursor_morph != config.cursor_morph)
            {
                self.cursor_glide = null;
                self.cursor_glide_shown = false;
            }

            self.config.deinit();
            self.config = config.*;

            // If our background image path changed, prepare the new bg image.
            if (bg_image_changed) try self.prepBackgroundImage();

            // If our background image config changed, update the vertex buffer.
            if (bg_image_config_changed) self.updateBgImageBuffer();

            // Reset our viewport to force a rebuild, in case of a font change.
            self.markDirty();

            const blending_changed = old_blending != config.blending;

            if (blending_changed) {
                // We update our API's blending mode.
                self.api.blending = config.blending;
                // And indicate that we need to reinitialize our shaders.
                self.reinitialize_shaders = true;
                // And indicate that our swap chain targets need to
                // be re-created to account for the new blending mode.
                self.target_config_modified +%= 1;
            }

            if (custom_shaders_changed) {
                self.reinitialize_shaders = true;
            }
        }

        /// Resize the screen.
        pub fn setScreenSize(
            self: *Self,
            size: renderer.Size,
        ) void {
            self.draw_mutex.lockUncancelable(global.io());
            defer self.draw_mutex.unlock(global.io());

            self.size = size;
            self.updateScreenSizeUniforms();

            // Some graphics APIs need to manually update their viewport,
            // like OpenGL. Do so here.
            if (@hasDecl(GraphicsAPI, "setViewport")) {
                self.api.setViewport(self.size.screen.width, self.size.screen.height);
            }

            log.debug("screen size size={}", .{size});
        }

        /// Update uniforms that are based on the screen size.
        ///
        /// Caller must hold the draw mutex.
        fn updateScreenSizeUniforms(self: *Self) void {
            // Blank space around the grid.
            const blank: renderer.Padding = self.size.screen.blankPadding(
                self.size.padding,
                .{
                    .columns = self.cells.size.columns,
                    .rows = self.cells.size.rows,
                },
                .{
                    .width = self.grid_metrics.cell_width,
                    .height = self.grid_metrics.cell_height,
                },
            ).add(self.size.padding);

            // Setup our uniforms
            self.uniforms.projection_matrix = @bitCast(self.size.projection());
            self.uniforms.grid_padding = .{
                @floatFromInt(blank.top),
                @floatFromInt(blank.right),
                @floatFromInt(blank.bottom),
                @floatFromInt(blank.left),
            };
            self.uniforms.screen_size = .{
                @floatFromInt(self.size.screen.width),
                @floatFromInt(self.size.screen.height),
            };
        }

        /// Update the background image vertex buffer (CPU-side).
        ///
        /// This should be called if and when configs change that
        /// could affect the background image.
        ///
        /// Caller must hold the draw mutex.
        fn updateBgImageBuffer(self: *Self) void {
            self.bg_image_buffer = .{
                .opacity = self.config.bg_image_opacity,
                .info = .{
                    .position = switch (self.config.bg_image_position) {
                        .@"top-left" => .tl,
                        .@"top-center" => .tc,
                        .@"top-right" => .tr,
                        .@"center-left" => .ml,
                        .@"center-center", .center => .mc,
                        .@"center-right" => .mr,
                        .@"bottom-left" => .bl,
                        .@"bottom-center" => .bc,
                        .@"bottom-right" => .br,
                    },
                    .fit = switch (self.config.bg_image_fit) {
                        .contain => .contain,
                        .cover => .cover,
                        .stretch => .stretch,
                        .none => .none,
                    },
                    .repeat = self.config.bg_image_repeat,
                },
            };
            // Signal that the buffer was modified.
            self.bg_image_buffer_modified +%= 1;
        }

        /// Update custom shader uniforms that depend on terminal state.
        ///
        /// This should be called in `updateFrame` when terminal state changes.
        fn updateCustomShaderUniformsFromState(self: *Self) void {
            // We only need to do this if we have custom shaders.
            if (!self.has_custom_shaders) return;

            // Only update when terminal state is dirty.
            if (self.terminal_state.dirty == .false) return;

            const uniforms: *shadertoy.Uniforms = &self.custom_shader_uniforms;
            const colors: *const terminal.RenderState.Colors = &self.terminal_state.colors;

            // 256-color palette
            for (colors.palette, 0..) |color, i| {
                uniforms.palette[i] = .{
                    @as(f32, @floatFromInt(color.r)) / 255.0,
                    @as(f32, @floatFromInt(color.g)) / 255.0,
                    @as(f32, @floatFromInt(color.b)) / 255.0,
                    1.0,
                };
            }

            // Background color
            uniforms.background_color = .{
                @as(f32, @floatFromInt(colors.background.r)) / 255.0,
                @as(f32, @floatFromInt(colors.background.g)) / 255.0,
                @as(f32, @floatFromInt(colors.background.b)) / 255.0,
                1.0,
            };

            // Foreground color
            uniforms.foreground_color = .{
                @as(f32, @floatFromInt(colors.foreground.r)) / 255.0,
                @as(f32, @floatFromInt(colors.foreground.g)) / 255.0,
                @as(f32, @floatFromInt(colors.foreground.b)) / 255.0,
                1.0,
            };

            // Cursor color
            if (colors.cursor) |cursor_color| {
                uniforms.cursor_color = .{
                    @as(f32, @floatFromInt(cursor_color.r)) / 255.0,
                    @as(f32, @floatFromInt(cursor_color.g)) / 255.0,
                    @as(f32, @floatFromInt(cursor_color.b)) / 255.0,
                    1.0,
                };
            }

            // NOTE: the following could be optimized to follow a change in
            // config for a slight optimization however this is only 12 bytes
            // each being updated and likely isn't a cause for concern

            // Cursor text color
            if (self.config.cursor_text) |cursor_text| {
                uniforms.cursor_text = .{
                    @as(f32, @floatFromInt(cursor_text.color.r)) / 255.0,
                    @as(f32, @floatFromInt(cursor_text.color.g)) / 255.0,
                    @as(f32, @floatFromInt(cursor_text.color.b)) / 255.0,
                    1.0,
                };
            }

            // Selection background color
            if (self.config.selection_background) |selection_bg| {
                uniforms.selection_background_color = .{
                    @as(f32, @floatFromInt(selection_bg.color.r)) / 255.0,
                    @as(f32, @floatFromInt(selection_bg.color.g)) / 255.0,
                    @as(f32, @floatFromInt(selection_bg.color.b)) / 255.0,
                    1.0,
                };
            }

            // Selection foreground color
            if (self.config.selection_foreground) |selection_fg| {
                uniforms.selection_foreground_color = .{
                    @as(f32, @floatFromInt(selection_fg.color.r)) / 255.0,
                    @as(f32, @floatFromInt(selection_fg.color.g)) / 255.0,
                    @as(f32, @floatFromInt(selection_fg.color.b)) / 255.0,
                    1.0,
                };
            }

            // Cursor visibility is set per frame (see
            // updateCustomShaderUniformsForFrame), from whether a cursor
            // glyph was actually drawn rather than from DECTCEM alone.

            // Cursor style
            const cursor_style: renderer.CursorStyle = .fromTerminal(self.terminal_state.cursor.visual_style);
            uniforms.previous_cursor_style = uniforms.current_cursor_style;
            uniforms.current_cursor_style = @as(i32, @backingInt(cursor_style));
        }

        /// Update per-frame custom shader uniforms.
        ///
        /// This should be called exactly once per frame, inside `drawFrame`.
        fn updateCustomShaderUniformsForFrame(self: *Self) !void {
            // We only need to do this if we have custom shaders.
            if (!self.has_custom_shaders) return;

            const uniforms: *shadertoy.Uniforms = &self.custom_shader_uniforms;

            const now: std.Io.Timestamp = .now(global.io(), .awake);
            defer self.last_frame_time = now;
            const first_frame_time = self.first_frame_time orelse t: {
                self.first_frame_time = now;
                break :t now;
            };
            const last_frame_time = self.last_frame_time orelse now;

            const since_ns: f32 = @floatFromInt(first_frame_time.durationTo(now).nanoseconds);
            uniforms.time = since_ns / std.time.ns_per_s;

            const delta_ns: f32 = @floatFromInt(last_frame_time.durationTo(now).nanoseconds);
            uniforms.time_delta = delta_ns / std.time.ns_per_s;

            uniforms.frame += 1;

            const screen = self.size.screen;
            const padding = self.size.padding;
            const cell = self.size.cell;

            uniforms.resolution = .{
                @floatFromInt(screen.width),
                @floatFromInt(screen.height),
                1,
            };
            uniforms.channel_resolution[0] = .{
                @floatFromInt(screen.width),
                @floatFromInt(screen.height),
                1,
                0,
            };

            if (self.cells.getCursorGlyph()) |cursor| {
                const cursor_width: f32 = @floatFromInt(cursor.glyph_size[0]);
                const cursor_height: f32 = @floatFromInt(cursor.glyph_size[1]);

                // Left edge of the cell the cursor is in.
                var pixel_x: f32 = @floatFromInt(
                    cursor.grid_pos[0] * cell.width + padding.left,
                );
                // Top edge, relative to the top of the
                // screen, of the cell the cursor is in. Grid rows are
                // drawn shifted while smooth scrolling (see the
                // scroll_offset uniform), so shift the cursor with them.
                var pixel_y: f32 = @floatFromInt(
                    cursor.grid_pos[1] * cell.height + padding.top,
                );
                pixel_y += self.uniforms.scroll_offset[0] -
                    self.uniforms.scroll_offset[1] * @as(f32, @floatFromInt(cell.height));

                // If +Y is up in our shaders, we need to flip the coordinate
                // so that it's instead the top edge of the cell relative to
                // the *bottom* of the screen.
                if (!GraphicsAPI.custom_shader_y_is_down) {
                    pixel_y = @as(f32, @floatFromInt(screen.height)) - pixel_y;
                }

                // Add the X bearing to get the -X (left) edge of the cursor.
                pixel_x += @floatFromInt(cursor.bearings[0]);

                // How we deal with the Y bearing depends on which direction
                // is "up", since we want our final `pixel_y` value to be the
                // +Y edge of the cursor.
                if (GraphicsAPI.custom_shader_y_is_down) {
                    // As a reminder, the Y bearing is the distance from the
                    // bottom of the cell to the top of the glyph, so to get
                    // the +Y edge we need to add the cell height, subtract
                    // the Y bearing, and add the glyph height to get the +Y
                    // (bottom) edge of the cursor.
                    pixel_y += @floatFromInt(cell.height);
                    pixel_y -= @floatFromInt(cursor.bearings[1]);
                    pixel_y += @floatFromInt(cursor.glyph_size[1]);
                } else {
                    // If the Y direction is reversed though, we instead want
                    // the *top* edge of the cursor, which means we just need
                    // to subtract the cell height and add the Y bearing.
                    pixel_y -= @floatFromInt(cell.height);
                    pixel_y += @floatFromInt(cursor.bearings[1]);
                }

                const new_cursor: [4]f32 = .{
                    pixel_x,
                    pixel_y,
                    cursor_width,
                    cursor_height,
                };
                const cursor_color: [4]f32 = .{
                    @as(f32, @floatFromInt(cursor.color[0])) / 255.0,
                    @as(f32, @floatFromInt(cursor.color[1])) / 255.0,
                    @as(f32, @floatFromInt(cursor.color[2])) / 255.0,
                    @as(f32, @floatFromInt(cursor.color[3])) / 255.0,
                };

                const cursor_changed: bool =
                    !std.meta.eql(new_cursor, uniforms.current_cursor) or
                    !std.meta.eql(cursor_color, uniforms.current_cursor_color);

                if (cursor_changed) {
                    uniforms.previous_cursor = uniforms.current_cursor;
                    uniforms.previous_cursor_color = uniforms.current_cursor_color;
                    uniforms.current_cursor = new_cursor;
                    uniforms.current_cursor_color = cursor_color;
                    uniforms.cursor_change_time = uniforms.time;
                }

                // Whether a cursor glyph was drawn is the whole answer for
                // the shader, and a stricter one than DECTCEM: it already
                // accounts for the viewport, preedit, focus and blink. This
                // per-frame pass is the only owner of the uniform, and it
                // runs immediately before the uniforms are synced, so both
                // arms must assign it -- a one-sided clear would stick at 0
                // until the next frame the terminal state changed.
                uniforms.cursor_visible = 1;
            } else {
                // No cursor glyph this frame: the cursor is hidden by the
                // program, scrolled out of the viewport, or in the off phase
                // of a blink. The position uniforms above keep their last
                // value, so a shader that draws the cursor itself
                // (cursor-opacity = 0) would leave a phantom at the stale
                // cell. Report it hidden, which is what the terminal is
                // showing.
                uniforms.cursor_visible = 0;
            }

            // Update focus uniforms
            uniforms.focus = @intFromBool(self.focused);

            // If we need to update the time our focus state changed
            // then update it to our current frame time. This may not be
            // exactly correct since it is frame time, not exact focus
            // time, but focus time on its own isn't exactly correct anyways
            // since it comes async from a message.
            if (self.custom_shader_focused_changed and self.focused) {
                uniforms.time_focus = uniforms.time;
                self.custom_shader_focused_changed = false;
            }
        }

        /// Build the overlay as configured. Returns null if there is no
        /// overlay currently configured.
        fn rebuildOverlay(
            self: *Self,
            features: []const Overlay.Feature,
        ) Overlay.InitError!void {
            const alloc = self.alloc;

            // If we have no features enabled, don't build an overlay.
            // If we had a previous overlay, deallocate it.
            if (features.len == 0) {
                if (self.overlay) |*old| {
                    old.deinit(alloc);
                    self.overlay = null;
                }

                return;
            }

            // If we had a previous overlay, clear it. Otherwise, init.
            const overlay: *Overlay = overlay: {
                if (self.overlay) |*v| existing: {
                    // Verify that our overlay size matches our screen
                    // size as we know it now. If not, deinit and reinit.
                    // Note: these intCasts are always safe because z2d
                    // stores as i32 but we always init with a u32.
                    const width: u32 = @intCast(v.surface.getWidth());
                    const height: u32 = @intCast(v.surface.getHeight());
                    const term_size = self.size.terminal();
                    if (width != term_size.width or
                        height != term_size.height) break :existing;

                    // We also depend on cell size.
                    if (v.cell_size.width != self.size.cell.width or
                        v.cell_size.height != self.size.cell.height) break :existing;

                    // Everything matches, so we can just reset the surface
                    // and redraw.
                    v.reset();
                    break :overlay v;
                }

                // If we reached this point we want to reset our overlay.
                if (self.overlay) |*v| {
                    v.deinit(alloc);
                    self.overlay = null;
                }

                assert(self.overlay == null);
                const new: Overlay = try .init(alloc, self.size);
                self.overlay = new;
                break :overlay &self.overlay.?;
            };
            overlay.applyFeatures(
                alloc,
                &self.terminal_state,
                features,
            );
        }

        const PreeditRange = struct {
            y: terminal.size.CellCountInt,
            x: [2]terminal.size.CellCountInt,
            cp_offset: usize,
        };

        /// The pixel geometry the render state needs to measure the height
        /// the viewport's rows don't account for, so the grid can sit on it
        /// instead of leaving it as a strip of padding (see
        /// `terminal.RenderState.Geometry`).
        ///
        /// A grid only comes in whole rows, so that leftover grows as the
        /// surface is resized until it is a full row and the viewport takes
        /// one — and everything on screen jumps a cell at that instant.
        /// Under `smooth-scroll` the grid is drawn that much lower instead,
        /// with the row above partly revealed, so the same sequence of
        /// sizes moves the content continuously.
        ///
        /// Only the pixels are handed over; the render state measures them
        /// against the terminal's rows, not this renderer's grid — the two
        /// are resized on different threads, and a frame caught between
        /// them drew the grid a whole cell off.
        ///
        /// Under `smooth-scroll-rows` the leftover stays padding, as it does
        /// without smooth scrolling and on the alternate screen, so the
        /// viewport only ever comes to rest on whole rows: no terminal
        /// height is handed over, and only a row move's offset shifts the
        /// grid. A resize then steps a row at a time, as it does in `less`.
        fn viewportGeometry(self: *const Self) terminal.RenderState.Geometry {
            if (!self.config.smooth_scroll) return .none;
            return .{
                .cell_height = self.size.cell.height,
                .terminal_height = if (self.config.smooth_scroll_rows)
                    0
                else
                    self.size.terminal().height,
            };
        }

        /// Convert the terminal state to GPU cells stored in CPU memory. These
        /// are then synced to the GPU in the next frame. This only updates CPU
        /// memory and doesn't touch the GPU.
        ///
        /// This requires the draw mutex.
        ///
        /// Dirty state on terminal state won't be reset by this.
        fn rebuildCells(
            self: *Self,
            preedit: ?renderer.State.Preedit,
            cursor_style_: ?renderer.CursorStyle,
            links: *const terminal.RenderState.CellSet,
        ) Allocator.Error!void {
            const state: *terminal.RenderState = &self.terminal_state;

            // The rows the grid holds: the viewport's, plus the ones smooth
            // scrolling reveals beyond it (overscan), so the grid is laid
            // from the first row captured. Without overscan this is exactly
            // the viewport.
            const captured = state.rowDataRange();
            const captured_rows: terminal.size.CellCountInt =
                @intCast(captured.end - captured.start);

            const grid_size_diff =
                self.cells.size.rows != captured_rows or
                self.cells.size.columns != state.cols;

            if (grid_size_diff) {
                var new_size = self.cells.size;
                new_size.rows = captured_rows;
                new_size.columns = state.cols;
                try self.cells.resize(self.alloc, new_size);

                // Update our uniforms accordingly, otherwise
                // our background cells will be out of place.
                self.uniforms.grid_size = .{ new_size.columns, new_size.rows };

                // A reshaped grid moves every cell; the smooth cursor
                // reappears at its cell rather than gliding to it.
                self.cursor_glide = null;
            }

            // Region scroll animations take in this frame's scrolls now,
            // while the cells still show the previous frame.
            self.applyRegionScrolls(state, grid_size_diff);

            // Smooth scrolling: where the grid sits relative to the
            // viewport this frame. A change here is a visible change even
            // when no cell is dirty (the same rows, drawn a few pixels
            // over), so it must count as a rebuild or drawFrame would
            // present the previous frame.
            const scroll_offset: [4]f32 = .{
                @floatCast(state.viewport_pixel_offset),
                @floatFromInt(state.overscan.above),
                // The leftover height only counts while the grid is
                // actually shifted onto it; at rest it stays padding.
                if (state.viewport_pixel_offset != 0)
                    @floatCast(state.viewport_pixel_pad)
                else
                    0,
                // The rows revealed below a grid shifted up, which the
                // shaders' clip counts out of the visible grid.
                @floatFromInt(state.overscan.below),
            };
            if (!std.meta.eql(scroll_offset, self.uniforms.scroll_offset)) {
                self.uniforms.scroll_offset = scroll_offset;
                self.cells_rebuilt = true;
            }

            const rebuild = state.dirty == .full or grid_size_diff;
            if (rebuild) {
                // If we are doing a full rebuild, then we clear the entire cell buffer.
                self.cells.reset();

                // We also reset our padding extension depending on the screen type
                switch (self.config.padding_color) {
                    .background => {},

                    // For extension, assume we are extending in all directions.
                    // For "extend" this may be disabled due to heuristics below.
                    .extend, .@"extend-always" => {
                        self.uniforms.padding_extend = .{
                            .up = true,
                            .down = true,
                            .left = true,
                            .right = true,
                        };
                    },
                }
            }

            // From this point on we never fail. We produce some kind of
            // working terminal state, even if incorrect.
            errdefer comptime unreachable;

            // Get our row data from our state, the captured rows only:
            // grid row y is row_data index captured.start + y.
            const row_data = state.row_data.slice();
            const row_raws = row_data.items(.raw)[captured.start..captured.end];
            const row_cells = row_data.items(.cells)[captured.start..captured.end];
            const row_dirty = row_data.items(.dirty)[captured.start..captured.end];
            const row_selection = row_data.items(.selection)[captured.start..captured.end];
            const row_highlights = row_data.items(.highlights)[captured.start..captured.end];

            // If our cell contents buffer is shorter than the screen viewport,
            // we render the rows that fit, starting from the bottom. If instead
            // the viewport is shorter than the cell contents buffer, we align
            // the top of the viewport with the top of the contents buffer.
            const row_len: usize = @min(
                captured_rows,
                self.cells.size.rows,
            );

            // Determine our x/y range for preedit. We don't want to render anything
            // here because we will render the preedit separately.
            const preedit_range: ?PreeditRange = if (preedit) |preedit_v| preedit: {
                // We base the preedit on the position of the cursor in the
                // grid. If the cursor isn't in a row we draw we don't show
                // it.
                const cursor_vp = state.cursor.captured orelse
                    break :preedit null;

                // If our preedit row isn't dirty then we don't need the
                // preedit range. This also avoids an issue later where we
                // unconditionally add preedit cells when this is set.
                if (!rebuild and !row_dirty[cursor_vp.y]) break :preedit null;

                const range = preedit_v.range(
                    cursor_vp.x,
                    state.cols - 1,
                );
                break :preedit .{
                    .y = @intCast(cursor_vp.y),
                    .x = .{ range.start, range.end },
                    .cp_offset = range.cp_offset,
                };
            } else null;

            for (
                0..,
                row_raws[0..row_len],
                row_cells[0..row_len],
                row_dirty[0..row_len],
                row_selection[0..row_len],
                row_highlights[0..row_len],
            ) |y_usize, row, *cells, *dirty, selection, *highlights| {
                const y: terminal.size.CellCountInt = @intCast(y_usize);

                if (!rebuild) {
                    // Only rebuild if we are doing a full rebuild or this row is dirty.
                    if (!dirty.*) continue;

                    // Clear the cells if the row is dirty
                    self.cells.clear(y);
                }

                // Unmark the dirty state in our render state.
                dirty.* = false;

                self.rebuildRow(
                    y,
                    row,
                    cells,
                    preedit_range,
                    selection,
                    highlights,
                    links,
                ) catch |err| {
                    // This should never happen except under exceptional
                    // scenarios. In this case, we don't want to corrupt
                    // our render state so just clear this row and keep
                    // trying to finish it out.
                    log.warn("error building row y={} err={}", .{ y, err });
                    self.cells.clear(y);
                };
            }

            // Setup our cursor rendering information.
            cursor: {
                // Clear our cursor by default.
                self.cells.setCursor(null, null);
                self.uniforms.cursor_pos = .{
                    std.math.maxInt(u16),
                    std.math.maxInt(u16),
                };
                self.uniforms.bools.cursor_glide_text = false;
                self.cursor_glide_shown = false;

                // If the cursor isn't in a row we draw, don't show a
                // cursor. That counts a row smooth scrolling reveals beyond
                // the viewport, which is drawn partly on screen. Otherwise,
                // get our cursor cell, because we may need it for styling.
                const cursor_vp = state.cursor.captured orelse break :cursor;
                const cursor_style: terminal.Style = cursor_style: {
                    const cell = row_cells[cursor_vp.y].get(cursor_vp.x);
                    break :cursor_style if (cell.raw.hasStyling())
                        cell.style
                    else
                        .{};
                };

                // If we have preedit text, we don't setup a cursor
                if (preedit != null) break :cursor;

                // If there isn't a cursor visual style requested then
                // we don't render a cursor.
                const style = cursor_style_ orelse break :cursor;

                // Determine the cursor color.
                const cursor_color = cursor_color: {
                    // If an explicit cursor color was set by OSC 12, use that.
                    if (state.colors.cursor) |v| break :cursor_color v;

                    // Use our configured color if specified
                    if (self.config.cursor_color) |v| switch (v) {
                        .color => |color| break :cursor_color color.toTerminalRGB(),

                        inline .@"cell-foreground",
                        .@"cell-background",
                        => |_, tag| {
                            const fg_style = cursor_style.fg(.{
                                .default = state.colors.foreground,
                                .palette = &state.colors.palette,
                                .bold = self.config.bold_color,
                            });
                            const bg_style = cursor_style.bg(
                                &state.cursor.cell,
                                &state.colors.palette,
                            ) orelse state.colors.background;

                            break :cursor_color switch (tag) {
                                .color => unreachable,
                                .@"cell-foreground" => if (cursor_style.flags.inverse)
                                    bg_style
                                else
                                    fg_style,
                                .@"cell-background" => if (cursor_style.flags.inverse)
                                    fg_style
                                else
                                    bg_style,
                            };
                        },
                    };

                    break :cursor_color state.colors.foreground;
                };

                self.addCursor(
                    &state.cursor,
                    style,
                    cursor_color,
                );

                // If the cursor is visible then we set our uniforms.
                if (style == .block) {
                    const wide = state.cursor.cell.wide;

                    // Under smooth-cursor the text shader colors glyphs as
                    // cursor text by how much of each pixel the drawn rect
                    // covers, not by cell, so the cell is left unset and the
                    // rect does the recoloring (see `CursorGlide`).
                    if (self.cursor_glide_shown and self.config.smooth_cursor) {
                        self.uniforms.bools.cursor_glide_text = true;
                    } else {
                        self.uniforms.cursor_pos = .{
                            // If we are a spacer tail of a wide cell, our cursor needs
                            // to move back one cell. The saturate is to ensure we don't
                            // overflow but this shouldn't happen with well-formed input.
                            switch (wide) {
                                .narrow, .spacer_head, .wide => cursor_vp.x,
                                .spacer_tail => cursor_vp.x -| 1,
                            },
                            @intCast(cursor_vp.y),
                        };
                    }

                    self.uniforms.bools.cursor_wide = switch (wide) {
                        .narrow, .spacer_head => false,
                        .wide, .spacer_tail => true,
                    };

                    const uniform_color = if (self.config.cursor_text) |txt| blk: {
                        // If cursor-text is set, then compute the correct color.
                        // Otherwise, use the background color.
                        if (txt == .color) {
                            // Use the color set by cursor-text, if any.
                            break :blk txt.color.toTerminalRGB();
                        }

                        const fg_style = cursor_style.fg(.{
                            .default = state.colors.foreground,
                            .palette = &state.colors.palette,
                            .bold = self.config.bold_color,
                        });
                        const bg_style = cursor_style.bg(
                            &state.cursor.cell,
                            &state.colors.palette,
                        ) orelse state.colors.background;

                        break :blk switch (txt) {
                            // If the cell is reversed, use the opposite cell color instead.
                            .@"cell-foreground" => if (cursor_style.flags.inverse)
                                bg_style
                            else
                                fg_style,
                            .@"cell-background" => if (cursor_style.flags.inverse)
                                fg_style
                            else
                                bg_style,
                            else => unreachable,
                        };
                    } else state.colors.background;

                    self.uniforms.cursor_color = .{
                        uniform_color.r,
                        uniform_color.g,
                        uniform_color.b,
                        255,
                    };
                }
            }

            // Setup our preedit text.
            if (preedit) |preedit_v| preedit: {
                const range = preedit_range orelse break :preedit;
                var x = range.x[0];
                for (preedit_v.codepoints[range.cp_offset..]) |cp| {
                    self.addPreeditCell(
                        cp,
                        .{ .x = x, .y = range.y },
                        state.colors.foreground,
                    ) catch |err| {
                        log.warn("error building preedit cell, will be invalid x={} y={}, err={}", .{
                            x,
                            range.y,
                            err,
                        });
                    };

                    x += if (cp.wide) 2 else 1;
                }
            }

            // Update that our cells rebuilt
            self.cells_rebuilt = true;

            // Log some things
            // log.debug("rebuildCells complete cached_runs={}", .{
            //     self.font_shaper_cache.count(),
            // });
        }

        fn rebuildRow(
            self: *Self,
            y: terminal.size.CellCountInt,
            row: terminal.page.Row,
            cells: *std.MultiArrayList(terminal.RenderState.Cell),
            preedit_range: ?PreeditRange,
            selection: ?[2]terminal.size.CellCountInt,
            highlights: *const std.ArrayList(terminal.RenderState.Highlight),
            links: *const terminal.RenderState.CellSet,
        ) !void {
            const state = &self.terminal_state;

            // If our viewport is wider than our cell contents buffer,
            // we still only process cells up to the width of the buffer.
            const cells_slice = cells.slice();
            const cells_len = @min(cells_slice.len, self.cells.size.columns);
            const cells_raw = cells_slice.items(.raw);
            const cells_style = cells_slice.items(.style);

            // On primary screen, we still apply vertical padding
            // extension under certain conditions we feel are safe.
            //
            // This helps make some scenarios look better while
            // avoiding scenarios we know do NOT look good.
            switch (self.config.padding_color) {
                // These already have the correct values set above.
                .background, .@"extend-always" => {},

                // Apply heuristics for padding extension.
                .extend => if (y == 0) {
                    self.uniforms.padding_extend.up = !rowNeverExtendBg(
                        row,
                        cells_raw,
                        cells_style,
                        &state.colors.palette,
                        state.colors.background,
                    );
                } else if (y == self.cells.size.rows - 1) {
                    self.uniforms.padding_extend.down = !rowNeverExtendBg(
                        row,
                        cells_raw,
                        cells_style,
                        &state.colors.palette,
                        state.colors.background,
                    );
                },
            }

            // Links are found in viewport rows, and smooth scrolling can
            // draw the viewport from a grid row below the first. A row
            // revealed above the viewport has none.
            const link_y: ?terminal.size.CellCountInt =
                if (y >= state.overscan.above) y - state.overscan.above else null;

            // Iterator of runs for shaping.
            var run_iter_opts: font.shape.RunOptions = .{
                .grid = self.font_grid,
                .cells = cells_slice,
                .selection = if (selection) |s| s else null,

                // We want to do font shaping as long as the cursor is
                // visible on this viewport.
                .cursor_x = cursor_x: {
                    const vp = state.cursor.captured orelse break :cursor_x null;
                    if (vp.y != y) break :cursor_x null;
                    break :cursor_x vp.x;
                },
            };
            run_iter_opts.applyBreakConfig(self.config.font_shaping_break);
            var run_iter = self.font_shaper.runIterator(run_iter_opts);
            var shaper_run: ?font.shape.TextRun = try run_iter.next(self.alloc);
            var shaper_cells: ?[]const font.shape.Cell = null;
            var shaper_cells_i: usize = 0;

            for (
                0..,
                cells_raw[0..cells_len],
                cells_style[0..cells_len],
            ) |x, *cell, *managed_style| {
                // If this cell falls within our preedit range then we
                // skip this because preedits are setup separately.
                if (preedit_range) |range| preedit: {
                    // We're not on the preedit line, no actions necessary.
                    if (range.y != y) break :preedit;
                    // We're before the preedit range, no actions necessary.
                    if (x < range.x[0]) break :preedit;
                    // We're in the preedit range, skip this cell.
                    if (x <= range.x[1]) continue;
                    // After exiting the preedit range we need to catch
                    // the run position up because of the missed cells.
                    // In all other cases, no action is necessary.
                    if (x != range.x[1] + 1) break :preedit;

                    // Step the run iterator until we find a run that ends
                    // after the current cell, which will be the soonest run
                    // that might contain glyphs for our cell.
                    while (shaper_run) |run| {
                        if (run.offset + run.cells > x) break;
                        shaper_run = try run_iter.next(self.alloc);
                        shaper_cells = null;
                        shaper_cells_i = 0;
                    }

                    const run = shaper_run orelse break :preedit;

                    // If we haven't shaped this run, do so now.
                    shaper_cells = shaper_cells orelse
                        // Try to read the cells from the shaping cache if we can.
                        self.font_shaper_cache.get(run) orelse
                        cache: {
                            // Otherwise we have to shape them.
                            const new_cells = try self.font_shaper.shape(run);

                            // Try to cache them. If caching fails for any reason we
                            // continue because it is just a performance optimization,
                            // not a correctness issue.
                            self.font_shaper_cache.put(
                                self.alloc,
                                run,
                                new_cells,
                            ) catch |err| {
                                log.warn(
                                    "error caching font shaping results err={}",
                                    .{err},
                                );
                            };

                            // The cells we get from direct shaping are always owned
                            // by the shaper and valid until the next shaping call so
                            // we can safely use them.
                            break :cache new_cells;
                        };

                    // Advance our index until we reach or pass
                    // our current x position in the shaper cells.
                    const shaper_cells_unwrapped = shaper_cells.?;
                    while (run.offset + shaper_cells_unwrapped[shaper_cells_i].x < x) {
                        shaper_cells_i += 1;
                    }
                }

                const wide = cell.wide;
                const style: terminal.Style = if (cell.hasStyling())
                    managed_style.*
                else
                    .{};

                // True if this cell is selected
                const selected: enum {
                    false,
                    selection,
                    search,
                    search_selected,
                } = selected: {
                    // Order below matters for precedence.

                    // Selection should take the highest precedence.
                    const x_compare = if (wide == .spacer_tail)
                        x -| 1
                    else
                        x;
                    if (selection) |sel| {
                        if (x_compare >= sel[0] and
                            x_compare <= sel[1]) break :selected .selection;
                    }

                    // If we're highlighted, then we're selected. In the
                    // future we want to use a different style for this
                    // but this to get started.
                    for (highlights.items) |hl| {
                        if (x_compare >= hl.range[0] and
                            x_compare <= hl.range[1])
                        {
                            const tag: HighlightTag = @fromBackingInt(hl.tag);
                            break :selected switch (tag) {
                                .search_match => .search,
                                .search_match_selected => .search_selected,
                            };
                        }
                    }

                    break :selected .false;
                };

                // The `_style` suffixed values are the colors based on
                // the cell style (SGR), before applying any additional
                // configuration, inversions, selections, etc.
                const bg_style = style.bg(
                    cell,
                    &state.colors.palette,
                );
                const fg_style = style.fg(.{
                    .default = state.colors.foreground,
                    .palette = &state.colors.palette,
                    .bold = self.config.bold_color,
                });

                // The final background color for the cell.
                const bg = switch (selected) {
                    // If we have an explicit selection background color
                    // specified in the config, use that.
                    //
                    // If no configuration, then our selection background
                    // is our foreground color.
                    .selection => if (self.config.selection_background) |v| switch (v) {
                        .color => |color| color.toTerminalRGB(),
                        .@"cell-foreground" => if (style.flags.inverse) bg_style else fg_style,
                        .@"cell-background" => if (style.flags.inverse) fg_style else bg_style,
                    } else state.colors.foreground,

                    .search => switch (self.config.search_background) {
                        .color => |color| color.toTerminalRGB(),
                        .@"cell-foreground" => if (style.flags.inverse) bg_style else fg_style,
                        .@"cell-background" => if (style.flags.inverse) fg_style else bg_style,
                    },

                    .search_selected => switch (self.config.search_selected_background) {
                        .color => |color| color.toTerminalRGB(),
                        .@"cell-foreground" => if (style.flags.inverse) bg_style else fg_style,
                        .@"cell-background" => if (style.flags.inverse) fg_style else bg_style,
                    },

                    // Not selected
                    .false => if (style.flags.inverse != isCovering(cell.codepoint()))
                        // Two cases cause us to invert (use the fg color as the bg)
                        // - The "inverse" style flag.
                        // - A "covering" glyph; we use fg for bg in that
                        //   case to help make sure that padding extension
                        //   works correctly.
                        //
                        // If one of these is true (but not the other)
                        // then we use the fg style color for the bg.
                        fg_style
                    else
                        // Otherwise they cancel out.
                        bg_style,
                };

                const fg = fg: {
                    // Our happy-path non-selection background color
                    // is our style or our configured defaults.
                    const final_bg = bg_style orelse state.colors.background;

                    // Whether we need to use the bg color as our fg color:
                    // - Cell is selected, inverted, and set to cell-foreground
                    // - Cell is selected, not inverted, and set to cell-background
                    // - Cell is inverted and not selected
                    break :fg switch (selected) {
                        .selection => if (self.config.selection_foreground) |v| switch (v) {
                            .color => |color| color.toTerminalRGB(),
                            .@"cell-foreground" => if (style.flags.inverse) final_bg else fg_style,
                            .@"cell-background" => if (style.flags.inverse) fg_style else final_bg,
                        } else state.colors.background,

                        .search => switch (self.config.search_foreground) {
                            .color => |color| color.toTerminalRGB(),
                            .@"cell-foreground" => if (style.flags.inverse) final_bg else fg_style,
                            .@"cell-background" => if (style.flags.inverse) fg_style else final_bg,
                        },

                        .search_selected => switch (self.config.search_selected_foreground) {
                            .color => |color| color.toTerminalRGB(),
                            .@"cell-foreground" => if (style.flags.inverse) final_bg else fg_style,
                            .@"cell-background" => if (style.flags.inverse) fg_style else final_bg,
                        },

                        .false => if (style.flags.inverse)
                            final_bg
                        else
                            fg_style,
                    };
                };

                // Foreground alpha for this cell.
                const alpha: u8 = if (style.flags.faint) self.config.faint_opacity else 255;

                // Set the cell's background color.
                {
                    const rgb = bg orelse state.colors.background;

                    // Determine our background alpha. If we have transparency configured
                    // then this is dynamic depending on some situations. This is all
                    // in an attempt to make transparency look the best for various
                    // situations. See inline comments.
                    const bg_alpha: u8 = bg_alpha: {
                        const default: u8 = 255;

                        // Cells that are selected should be fully opaque.
                        if (selected != .false) break :bg_alpha default;

                        // Cells that are reversed should be fully opaque.
                        if (style.flags.inverse) break :bg_alpha default;

                        // If the user requested to have opacity on all cells, apply it.
                        if (self.config.background_opacity_cells and bg_style != null) {
                            var opacity: f64 = @floatFromInt(default);
                            opacity *= self.config.background_opacity;
                            break :bg_alpha @intFromFloat(opacity);
                        }

                        // Cells that have an explicit bg color should be fully opaque.
                        if (bg_style != null) break :bg_alpha default;

                        // Otherwise, we won't draw the bg for this cell,
                        // we'll let the already-drawn background color
                        // show through.
                        break :bg_alpha 0;
                    };

                    self.cells.bgCell(y, x).* = .{
                        rgb.r, rgb.g, rgb.b, bg_alpha,
                    };
                }

                // If the invisible flag is set on this cell then we
                // don't need to render any foreground elements, so
                // we just skip all glyphs with this x coordinate.
                //
                // NOTE: This behavior matches xterm. Some other terminal
                // emulators, e.g. Alacritty, still render text decorations
                // and only make the text itself invisible. The decision
                // has been made here to match xterm's behavior for this.
                if (style.flags.invisible) {
                    continue;
                }

                // Give links a single underline, unless they already have
                // an underline, in which case use a double underline to
                // distinguish them.
                const underline: terminal.Attribute.Underline = underline: {
                    if (link_y != null and links.contains(.{
                        .x = @intCast(x),
                        .y = link_y.?,
                    })) {
                        break :underline if (style.flags.underline == .single)
                            .double
                        else
                            .single;
                    }
                    break :underline style.flags.underline;
                };

                // We draw underlines first so that they layer underneath text.
                // This improves readability when a colored underline is used
                // which intersects parts of the text (descenders).
                if (underline != .none) self.addUnderline(
                    @intCast(x),
                    @intCast(y),
                    underline,
                    style.underlineColor(&state.colors.palette) orelse fg,
                    alpha,
                ) catch |err| {
                    log.warn(
                        "error adding underline to cell, will be invalid x={} y={}, err={}",
                        .{ x, y, err },
                    );
                };

                if (style.flags.overline) self.addOverline(@intCast(x), @intCast(y), fg, alpha) catch |err| {
                    log.warn(
                        "error adding overline to cell, will be invalid x={} y={}, err={}",
                        .{ x, y, err },
                    );
                };

                // If we're at or past the end of our shaper run then
                // we need to get the next run from the run iterator.
                if (shaper_cells != null and shaper_cells_i >= shaper_cells.?.len) {
                    shaper_run = try run_iter.next(self.alloc);
                    shaper_cells = null;
                    shaper_cells_i = 0;
                }

                if (shaper_run) |run| glyphs: {
                    // If we haven't shaped this run yet, do so.
                    shaper_cells = shaper_cells orelse
                        // Try to read the cells from the shaping cache if we can.
                        self.font_shaper_cache.get(run) orelse
                        cache: {
                            // Otherwise we have to shape them.
                            const new_cells = try self.font_shaper.shape(run);

                            // Try to cache them. If caching fails for any reason we
                            // continue because it is just a performance optimization,
                            // not a correctness issue.
                            self.font_shaper_cache.put(
                                self.alloc,
                                run,
                                new_cells,
                            ) catch |err| {
                                log.warn(
                                    "error caching font shaping results err={}",
                                    .{err},
                                );
                            };

                            // The cells we get from direct shaping are always owned
                            // by the shaper and valid until the next shaping call so
                            // we can safely use them.
                            break :cache new_cells;
                        };

                    const shaped_cells = shaper_cells orelse break :glyphs;

                    // If there are no shaper cells for this run, ignore it.
                    // This can occur for runs of empty cells, and is fine.
                    if (shaped_cells.len == 0) break :glyphs;

                    // If we encounter a shaper cell to the left of the current
                    // cell then we have some problems. This logic relies on x
                    // position monotonically increasing.
                    assert(run.offset + shaped_cells[shaper_cells_i].x >= x);

                    // NOTE: An assumption is made here that a single cell will never
                    // be present in more than one shaper run. If that assumption is
                    // violated, this logic breaks.

                    while (shaper_cells_i < shaped_cells.len and
                        run.offset + shaped_cells[shaper_cells_i].x == x) : ({
                        shaper_cells_i += 1;
                    }) {
                        self.addGlyph(
                            @intCast(x),
                            @intCast(y),
                            state.cols,
                            cells_raw,
                            shaped_cells[shaper_cells_i],
                            shaper_run.?,
                            fg,
                            alpha,
                        ) catch |err| {
                            log.warn(
                                "error adding glyph to cell, will be invalid x={} y={}, err={}",
                                .{ x, y, err },
                            );
                        };
                    }
                }

                // Finally, draw a strikethrough if necessary.
                if (style.flags.strikethrough) self.addStrikethrough(
                    @intCast(x),
                    @intCast(y),
                    fg,
                    alpha,
                ) catch |err| {
                    log.warn(
                        "error adding strikethrough to cell, will be invalid x={} y={}, err={}",
                        .{ x, y, err },
                    );
                };
            }
        }

        /// Add an underline decoration to the specified cell
        fn addUnderline(
            self: *Self,
            x: terminal.size.CellCountInt,
            y: terminal.size.CellCountInt,
            style: terminal.Attribute.Underline,
            color: terminal.color.RGB,
            alpha: u8,
        ) !void {
            const sprite: font.Sprite = switch (style) {
                .none => unreachable,
                .single => .underline,
                .double => .underline_double,
                .dotted => .underline_dotted,
                .dashed => .underline_dashed,
                .curly => .underline_curly,
            };

            const render = try self.renderGlyph(
                font.sprite_index,
                @backingInt(sprite),
                .{
                    .cell_width = 1,
                    .grid_metrics = self.grid_metrics,
                },
            );

            try self.cells.add(self.alloc, .underline, .{
                .atlas = .grayscale,
                .grid_pos = .{ @intCast(x), @intCast(y) },
                .color = .{ color.r, color.g, color.b, alpha },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x),
                    @intCast(render.glyph.offset_y),
                },
            });
        }

        /// Add a overline decoration to the specified cell
        fn addOverline(
            self: *Self,
            x: terminal.size.CellCountInt,
            y: terminal.size.CellCountInt,
            color: terminal.color.RGB,
            alpha: u8,
        ) !void {
            const render = try self.renderGlyph(
                font.sprite_index,
                @backingInt(font.Sprite.overline),
                .{
                    .cell_width = 1,
                    .grid_metrics = self.grid_metrics,
                },
            );

            try self.cells.add(self.alloc, .overline, .{
                .atlas = .grayscale,
                .grid_pos = .{ @intCast(x), @intCast(y) },
                .color = .{ color.r, color.g, color.b, alpha },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x),
                    @intCast(render.glyph.offset_y),
                },
            });
        }

        /// Add a strikethrough decoration to the specified cell
        fn addStrikethrough(
            self: *Self,
            x: terminal.size.CellCountInt,
            y: terminal.size.CellCountInt,
            color: terminal.color.RGB,
            alpha: u8,
        ) !void {
            const render = try self.renderGlyph(
                font.sprite_index,
                @backingInt(font.Sprite.strikethrough),
                .{
                    .cell_width = 1,
                    .grid_metrics = self.grid_metrics,
                },
            );

            try self.cells.add(self.alloc, .strikethrough, .{
                .atlas = .grayscale,
                .grid_pos = .{ @intCast(x), @intCast(y) },
                .color = .{ color.r, color.g, color.b, alpha },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x),
                    @intCast(render.glyph.offset_y),
                },
            });
        }

        // Add a glyph to the specified cell.
        fn addGlyph(
            self: *Self,
            x: terminal.size.CellCountInt,
            y: terminal.size.CellCountInt,
            cols: usize,
            cell_raws: []const terminal.page.Cell,
            shaper_cell: font.shape.Cell,
            shaper_run: font.shape.TextRun,
            color: terminal.color.RGB,
            alpha: u8,
        ) !void {
            const cell = cell_raws[x];
            const cp = cell.codepoint();

            // Render
            const render = try self.renderGlyph(
                shaper_run.font_index,
                shaper_cell.glyph_index,
                .{
                    .grid_metrics = self.grid_metrics,
                    .thicken = self.config.font_thicken,
                    .thicken_strength = self.config.font_thicken_strength,
                    .cell_width = cell.gridWidth(),
                    // If there's no Nerd Font constraint for this codepoint
                    // then, if it's a symbol, we constrain it to fit inside
                    // its cell(s), we don't modify the alignment at all.
                    .constraint = getConstraint(cp) orelse
                        if (cellpkg.isSymbol(cp)) .{
                            .size = .fit,
                        } else .none,
                    .constraint_width = constraintWidth(
                        cell_raws,
                        x,
                        cols,
                    ),
                },
            );

            // If the glyph is 0 width or height, it will be invisible
            // when drawn, so don't bother adding it to the buffer.
            if (render.glyph.width == 0 or render.glyph.height == 0) {
                return;
            }

            // The shaper's offsets are in base pixels; a zoomed glyph's
            // bearings are in the pixels of the grid that rendered it.
            const shaper_offset = self.glyphPixels(shaper_cell.x_offset, shaper_cell.y_offset);

            try self.cells.add(self.alloc, .text, .{
                .atlas = switch (render.presentation) {
                    .emoji => .color,
                    .text => .grayscale,
                },
                .bools = .{ .no_min_contrast = noMinContrast(cp) },
                .grid_pos = .{ @intCast(x), @intCast(y) },
                .color = .{ color.r, color.g, color.b, alpha },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x + shaper_offset[0]),
                    @intCast(render.glyph.offset_y + shaper_offset[1]),
                },
            });
        }

        fn addCursor(
            self: *Self,
            cursor_state: *const terminal.RenderState.Cursor,
            cursor_style: renderer.CursorStyle,
            cursor_color: terminal.color.RGB,
        ) void {
            // In grid rows, which include any smooth scrolling reveals.
            const cursor_vp = cursor_state.captured orelse return;

            // Add the cursor. We render the cursor over the wide character if
            // we're on the wide character tail.
            const wide, const x = cell: {
                // The cursor goes over the screen cursor position.
                if (!cursor_vp.wide_tail) break :cell .{
                    cursor_state.cell.wide == .wide,
                    cursor_vp.x,
                };

                // If we're part of a wide character, we move the cursor back
                // to the actual character.
                break :cell .{ true, cursor_vp.x - 1 };
            };

            const opacity_alpha: u8 = if (!self.focused) 255 else alpha: {
                const alpha = 255 * self.config.cursor_opacity;
                break :alpha @intFromFloat(@ceil(alpha));
            };

            // A filled cursor's motion is tracked under smooth-cursor and
            // cursor-trail (see `CursorGlide`). Under smooth-cursor the
            // cursor itself is drawn by the cell background shader at the
            // glide's rect instead of by this sprite, which is still added,
            // invisible, so that the custom shader uniforms keep describing
            // the cell the cursor is in; under the trail alone the sprite
            // is the cursor and only the streak behind it is drawn.
            const tracked = (self.config.smooth_cursor or self.config.cursor_trail) and
                switch (cursor_style) {
                    .block, .bar, .underline => true,
                    .block_hollow, .lock => false,
                };
            const alpha: u8 = if (tracked and self.config.smooth_cursor) 0 else opacity_alpha;

            const render = switch (cursor_style) {
                .block,
                .block_hollow,
                .bar,
                .underline,
                => render: {
                    const sprite: font.Sprite = switch (cursor_style) {
                        .block => .cursor_rect,
                        .block_hollow => .cursor_hollow_rect,
                        .bar => .cursor_bar,
                        .underline => .cursor_underline,
                        .lock => unreachable,
                    };

                    break :render self.renderGlyph(
                        font.sprite_index,
                        @backingInt(sprite),
                        .{
                            .cell_width = if (wide) 2 else 1,
                            .grid_metrics = self.grid_metrics,
                        },
                    ) catch |err| {
                        log.warn("error rendering cursor glyph err={}", .{err});
                        return;
                    };
                },

                .lock => self.renderCodepoint(
                    0xF023, // lock symbol
                    .regular,
                    .text,
                    .{
                        .cell_width = if (wide) 2 else 1,
                        .grid_metrics = self.grid_metrics,
                    },
                ) catch |err| {
                    log.warn("error rendering cursor glyph err={}", .{err});
                    return;
                } orelse {
                    // This should never happen because we embed nerd
                    // fonts so we just log and return instead of fallback.
                    log.warn("failed to find lock symbol for cursor codepoint=0xF023", .{});
                    return;
                },
            };

            if (tracked) {
                const cell_w: f32 = @floatFromInt(self.grid_metrics.cell_width);
                const cell_h: f32 = @floatFromInt(self.grid_metrics.cell_height);
                // The rect is in base grid pixels, as the shaders take it,
                // so while the glyphs are zoomed it comes from the base
                // grid's sprite.
                const glyph: font.Glyph = if (self.zoom_glyphs == null) render.glyph else base: {
                    const sprite: font.Sprite = switch (cursor_style) {
                        .block => .cursor_rect,
                        .bar => .cursor_bar,
                        .underline => .cursor_underline,
                        .block_hollow, .lock => unreachable,
                    };
                    const base = self.font_grid.renderGlyph(
                        self.alloc,
                        font.sprite_index,
                        @backingInt(sprite),
                        .{
                            .cell_width = if (wide) 2 else 1,
                            .grid_metrics = self.grid_metrics,
                        },
                    ) catch |err| {
                        log.warn("error rendering cursor glyph err={}", .{err});
                        return;
                    };
                    break :base base.glyph;
                };
                // The sprite's rect in grid pixels: the X bearing is the
                // distance from the cell's left edge, the Y bearing from
                // the cell's bottom edge to the sprite's top.
                const rect: [4]f32 = .{
                    @as(f32, @floatFromInt(x)) * cell_w +
                        @as(f32, @floatFromInt(glyph.offset_x)),
                    @as(f32, @floatFromInt(cursor_vp.y)) * cell_h + cell_h -
                        @as(f32, @floatFromInt(glyph.offset_y)),
                    @floatFromInt(glyph.width),
                    @floatFromInt(glyph.height),
                };
                const cell: [2]u16 = .{ @intCast(x), @intCast(cursor_vp.y) };
                if (self.cursor_glide) |*glide| {
                    glide.retarget(cell, rect, .now(global.io(), .awake));
                } else {
                    self.cursor_glide = .resting(cell, rect);
                }
                self.cursor_glide.?.block = cursor_style == .block;
                self.cursor_glide_shown = true;
                self.uniforms.cursor_fill = .{
                    cursor_color.r,
                    cursor_color.g,
                    cursor_color.b,
                    opacity_alpha,
                };
            }

            self.cells.setCursor(.{
                .atlas = .grayscale,
                .bools = .{ .is_cursor_glyph = true },
                .grid_pos = .{ x, cursor_vp.y },
                .color = .{ cursor_color.r, cursor_color.g, cursor_color.b, alpha },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x),
                    @intCast(render.glyph.offset_y),
                },
            }, cursor_style);
        }

        fn addPreeditCell(
            self: *Self,
            cp: renderer.State.Preedit.Codepoint,
            coord: terminal.Coordinate,
            screen_fg: terminal.color.RGB,
        ) !void {
            // Render the glyph for our preedit text
            const render_ = self.renderCodepoint(
                @intCast(cp.codepoint),
                .regular,
                .text,
                .{
                    .grid_metrics = self.grid_metrics,
                    .thicken = self.config.font_thicken,
                    .thicken_strength = self.config.font_thicken_strength,
                },
            ) catch |err| {
                log.warn("error rendering preedit glyph err={}", .{err});
                return;
            };
            const render = render_ orelse {
                log.warn("failed to find font for preedit codepoint={X}", .{cp.codepoint});
                return;
            };

            // Add our text
            try self.cells.add(self.alloc, .text, .{
                .atlas = .grayscale,
                .grid_pos = .{ @intCast(coord.x), @intCast(coord.y) },
                .color = .{ screen_fg.r, screen_fg.g, screen_fg.b, 255 },
                .glyph_pos = .{ render.glyph.atlas_x, render.glyph.atlas_y },
                .glyph_size = .{ render.glyph.width, render.glyph.height },
                .bearings = .{
                    @intCast(render.glyph.offset_x),
                    @intCast(render.glyph.offset_y),
                },
            });

            // Add underline
            try self.addUnderline(@intCast(coord.x), @intCast(coord.y), .single, screen_fg, 255);
            if (cp.wide and coord.x < self.cells.size.columns - 1) {
                try self.addUnderline(@intCast(coord.x + 1), @intCast(coord.y), .single, screen_fg, 255);
            }
        }

        /// Sync the atlas data to the given texture. This copies the bytes
        /// associated with the atlas to the given texture. If the atlas
        /// size is not the texture size, this makes the texture again at
        /// the atlas size. An atlas only grows, but the grid that renders
        /// glyphs changes at a zoom and an unzoom, and its new atlas can be
        /// smaller.
        fn syncAtlasTexture(
            self: *const Self,
            atlas: *const font.Atlas,
            texture: *Texture,
        ) !void {
            if (atlas.size != texture.width) {
                // Make the new texture first, so that a failure keeps a
                // valid texture.
                const new = try self.api.initAtlasTexture(atlas);
                texture.*.deinit();
                texture.* = new;
            }

            try texture.replaceRegion(0, 0, atlas.size, atlas.size, atlas.data);
        }
    };
}

test "TargetWait holds a frame while its target is on screen" {
    const testing = std.testing;
    const ms = std.time.ns_per_ms;
    var w: TargetWait = .{};

    // A target that is not on screen: no wait.
    try testing.expect(!w.wait(false, 10 * ms));
    try testing.expect(w.since == null);

    // The frame waits until the target leaves the screen.
    try testing.expect(w.wait(true, 20 * ms));
    try testing.expect(w.wait(true, 36 * ms));
    try testing.expectEqual(@as(?u64, 20 * ms), w.since);
    try testing.expect(!w.wait(false, 52 * ms));
    try testing.expect(w.since == null);

    // A target that stays on screen stops the wait at the limit, and the next
    // frame has a wait of its own.
    try testing.expect(w.wait(true, 60 * ms));
    try testing.expect(w.wait(true, 60 * ms + TargetWait.limit_ns - 1));
    try testing.expect(!w.wait(true, 60 * ms + TargetWait.limit_ns));
    try testing.expect(w.since == null);
    try testing.expect(w.wait(true, 61 * ms + TargetWait.limit_ns));
}

test "PresentedRegions answers with the offsets of the frame on screen" {
    const testing = std.testing;
    const io = testing.io;
    const RegionShifts = terminal.RenderState.RegionShifts;

    var regions: PresentedRegions(3) = .{};
    const at = struct {
        fn at(offset: f64) RegionShifts {
            var shifts: RegionShifts = .{ .screen = .alternate, .cols = 10, .rows = 8 };
            shifts.append(.{ .top = 1, .bottom = 6, .left = 0, .right = 9, .offset = offset });
            return shifts;
        }
    }.at;
    const offset = struct {
        fn offset(r: *PresentedRegions(3), shown: usize) f64 {
            const shifts = r.get(testing.io, shown);
            return if (shifts.len == 0) 0 else shifts.items[0].offset;
        }
    }.offset;

    // Drawn is not shown: until the frame is presented, the one before it
    // is on screen.
    regions.drew(io, 0, 100, at(30), .identity);
    try testing.expectEqual(0, offset(&regions, 0));
    regions.present(io, 0);
    try testing.expectEqual(30, offset(&regions, 0));
    try testing.expectEqual(30, offset(&regions, 100));

    // The next frame, drawn 10px further into the ease, is presented, but
    // the layer is still showing the first: the layer decides.
    regions.drew(io, 1, 101, at(20), .identity);
    regions.present(io, 1);
    try testing.expectEqual(30, offset(&regions, 100));
    try testing.expectEqual(20, offset(&regions, 101));
    try testing.expectEqual(20, offset(&regions, 0));

    // The program scrolls two more 20px rows: every frame drawn so far
    // shows the content 40px further from the terminal's rows.
    regions.scrolled(io, &.{.{ .top = 1, .bottom = 6, .left = 0, .right = 9, .lines = 2 }}, 20);
    try testing.expectEqual(70, offset(&regions, 100));
    try testing.expectEqual(60, offset(&regions, 101));
    try testing.expectEqual(60, offset(&regions, 0));

    // A frame drawn after the scroll drew it in already.
    regions.drew(io, 2, 102, at(45), .identity);
    regions.present(io, 2);
    try testing.expectEqual(45, offset(&regions, 102));

    // A rebuilt swap chain reuses a target's name: the frame drawn to it
    // last is the one that answers.
    regions.drew(io, 1, 100, at(12), .identity);
    try testing.expectEqual(12, offset(&regions, 100));

    // A target the layer shows that no frame here was drawn to (one from a
    // released swap chain) falls back to the frame presented last.
    try testing.expectEqual(45, offset(&regions, 999));

    // Once the animation has settled there is nothing to undo.
    regions.drew(io, 0, 103, .{ .screen = .alternate, .cols = 10, .rows = 8 }, .identity);
    regions.present(io, 0);
    try testing.expectEqual(0, offset(&regions, 103));
    try testing.expectEqual(0, offset(&regions, 0));
}

test "pane zoom: the zoom shown is the zoom of the frame on screen" {
    const testing = std.testing;
    const io = testing.io;
    const View = renderer.Zoom.View;

    var frames: PresentedRegions(3) = .{};
    const at = struct {
        fn at(scale: f64) View {
            return .{ .scale = scale, .scale_x = scale, .scale_y = scale, .offset_x = -10 * scale };
        }
    }.at;

    // Before a frame shows, the zoom is none.
    try testing.expect(frames.getZoom(io, 0).isIdentity());

    // A frame drawn at 2x is not shown until the layer shows it.
    frames.drew(io, 0, 100, .{}, at(2));
    try testing.expect(frames.getZoom(io, 0).isIdentity());
    try testing.expectEqual(at(2), frames.getZoom(io, 100));
    frames.present(io, 0);
    try testing.expectEqual(at(2), frames.getZoom(io, 0));

    // The host sets 3x. A frame drawn before that (still at 2x) shows
    // after it: the layer's frame has 2x, not the zoom set last.
    frames.drew(io, 1, 101, .{}, at(2));
    frames.present(io, 1);
    try testing.expectEqual(at(2), frames.getZoom(io, 101));
    frames.drew(io, 2, 102, .{}, at(3));
    try testing.expectEqual(at(2), frames.getZoom(io, 101));
    try testing.expectEqual(at(3), frames.getZoom(io, 102));

    // A rebuilt swap chain reuses a target's name: the frame drawn to it
    // last answers.
    frames.drew(io, 0, 101, .{}, .identity);
    try testing.expect(frames.getZoom(io, 101).isIdentity());

    // A target that no frame here was drawn to falls back to the frame
    // presented last.
    try testing.expectEqual(at(2), frames.getZoom(io, 999));
}

test "IdleTargets makes volatile the slots that drew nothing for a second" {
    const testing = std.testing;
    const ms = std.time.ns_per_ms;
    var idle: IdleTargets(3) = .{};

    // No frame drew: no slot can become idle.
    try testing.expectEqual(null, idle.mark(0, null, 0).next_ns);

    // Three frames draw in turn, 10 ms apart. The layer shows the newest.
    try testing.expect(!idle.draw(0, 0));
    try testing.expect(!idle.draw(1, 10 * ms));
    try testing.expect(!idle.draw(2, 20 * ms));

    // Before a second passes no slot is idle. The next check is when
    // slot 0 has drawn nothing for a second.
    var m = idle.mark(500 * ms, 2, 0);
    try testing.expectEqual([3]bool{ false, false, false }, m.idle);
    try testing.expectEqual(500 * ms, m.next_ns.?);

    // At 1 s slot 0 is idle; slot 1 follows 10 ms later.
    m = idle.mark(1000 * ms, 2, 0);
    try testing.expectEqual([3]bool{ true, false, false }, m.idle);
    try testing.expectEqual(10 * ms, m.next_ns.?);
    m = idle.mark(1010 * ms, 2, 0);
    try testing.expectEqual([3]bool{ false, true, false }, m.idle);

    // The slot of the newest frame, on screen, never becomes idle, and
    // nothing is left to wait for.
    m = idle.mark(60_000 * ms, 2, 0);
    try testing.expectEqual([3]bool{ false, false, false }, m.idle);
    try testing.expectEqual(null, m.next_ns);
    try testing.expectEqual([3]bool{ true, true, false }, idle.idle);

    // A draw to an idle slot makes it nonvolatile again, once.
    try testing.expect(idle.draw(0, 61_000 * ms));
    try testing.expectEqual([3]bool{ false, true, false }, idle.idle);
    try testing.expect(idle.draw(1, 61_010 * ms));
    try testing.expectEqual([3]bool{ false, false, false }, idle.idle);
}

test "IdleTargets never makes volatile the slot on screen" {
    const testing = std.testing;
    const ms = std.time.ns_per_ms;
    var idle: IdleTargets(3) = .{};

    _ = idle.draw(0, 0);
    _ = idle.draw(1, 10 * ms);

    // The layer did not take the newest frame (it was the wrong size), so
    // it still shows slot 0. Slot 0 stays, and the newest stays too.
    const m = idle.mark(10_000 * ms, 0, 0);
    try testing.expectEqual([3]bool{ false, false, false }, m.idle);
    try testing.expectEqual(null, m.next_ns);

    // Once the layer shows slot 1, slot 0 becomes idle.
    try testing.expectEqual(
        [3]bool{ true, false, false },
        idle.mark(10_000 * ms, 1, 0).idle,
    );
}

test "IdleTargets waits for the GPU to complete a frame" {
    const testing = std.testing;
    const ms = std.time.ns_per_ms;
    var idle: IdleTargets(3) = .{};

    _ = idle.draw(0, 0);
    _ = idle.draw(1, 10 * ms);
    _ = idle.draw(2, 20 * ms);

    // Two frames are in flight: the newest (slot 2) and slot 1. Slot 0 is
    // complete; slot 1 is tried again later.
    var m = idle.mark(5_000 * ms, null, 2);
    try testing.expectEqual([3]bool{ true, false, false }, m.idle);
    try testing.expectEqual(IdleTargets(3).idle_ns, m.next_ns.?);

    m = idle.mark(6_000 * ms, null, 1);
    try testing.expectEqual([3]bool{ false, true, false }, m.idle);
}

test "IdleTargets frees one slot under a blinking cursor" {
    const testing = std.testing;
    const ms = std.time.ns_per_ms;
    var idle: IdleTargets(3) = .{};

    // A cursor blinks each 600 ms; each frame draws to the next slot. Mark
    // after each draw, as the render thread does, and at each deadline.
    var t: u64 = 0;
    var slot: usize = 0;
    var volatile_after_draw: usize = 0;
    var draws: usize = 0;
    while (t < 20_000 * ms) : (t += 100 * ms) {
        if (t % (600 * ms) == 0) {
            _ = idle.draw(slot, t);
            _ = idle.mark(t, slot, 1);
            if (t >= 3_000 * ms) {
                draws += 1;
                for (idle.idle) |v| volatile_after_draw += @intFromBool(v);
            }
            slot = (slot + 1) % 3;
        } else _ = idle.mark(t, (slot + 2) % 3, 0);

        // The slot of the newest frame is never idle.
        try testing.expect(!idle.idle[(slot + 2) % 3]);
    }

    // After each draw at least one of the two other slots is volatile.
    try testing.expect(volatile_after_draw >= draws);
}

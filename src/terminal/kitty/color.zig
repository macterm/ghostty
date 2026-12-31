const std = @import("std");
const lib = @import("../lib.zig");
const terminal = @import("../main.zig");
const RGB = terminal.color.RGB;
const Terminator = terminal.osc.Terminator;

pub const OSC = struct {
    pub const Request = union(enum) {
        query: Kind,
        set: struct { key: Kind, color: RGB },
        reset: Kind,
    };

    /// list of requests
    list: std.ArrayList(Request),

    /// We must reply with the same string terminator (ST) as used in the
    /// request.
    terminator: Terminator = .st,

    pub fn deinit(self: *OSC, alloc: std.mem.Allocator) void {
        self.list.deinit(alloc);
    }

    /// We don't currently support encoding this to C in any way.
    pub const C = void;

    pub fn cval(_: OSC) C {
        return {};
    }
};

pub const Special = enum {
    foreground,
    background,
    selection_foreground,
    selection_background,
    cursor,
    cursor_text,
    visual_bell,
    second_transparent_background,
};

pub const Kind = union(enum) {
    pub const max: usize = std.math.maxInt(u8) + @typeInfo(Special).@"enum".field_names.len;

    palette: u8,
    special: Special,

    pub fn parse(key: []const u8) ?Kind {
        if (std.meta.stringToEnum(Special, key)) |s| return .{ .special = s };
        return .{ .palette = lib.parseInt(u8, key, 10) catch return null };
    }

    /// Returns true when a terminal has built-in state for this key.
    ///
    /// Unsupported special colors may still be valid Kitty protocol keys, but
    /// libghostty-vt cannot report them because Terminal does not store them.
    pub fn hasTerminalQueryColor(self: Kind) bool {
        return switch (self) {
            .palette => true,
            .special => |special| switch (special) {
                .foreground,
                .background,
                .cursor,
                => true,
                else => false,
            },
        };
    }

    /// The color that an OSC color change names for this key, or null for a
    /// special color that the terminal does not store, so that a change of
    /// the kitty protocol (OSC 21) reaches the apprt as an OSC 4, 10, 11 or
    /// 12 change does.
    pub fn oscTarget(self: Kind) ?terminal.osc.color.Target {
        return switch (self) {
            .palette => |p| .{ .palette = p },
            .special => |special| switch (special) {
                .foreground => .{ .dynamic = .foreground },
                .background => .{ .dynamic = .background },
                .cursor => .{ .dynamic = .cursor },
                else => null,
            },
        };
    }

    pub fn format(
        self: Kind,
        writer: *std.Io.Writer,
    ) !void {
        switch (self) {
            .palette => |p| try writer.print("{d}", .{p}),
            .special => |s| try writer.print("{s}", .{@tagName(s)}),
        }
    }
};

test "OSC: kitty color indexes reject digit separators" {
    try std.testing.expectEqual(null, Kind.parse("1_0"));
    try std.testing.expectEqualDeep(Kind{ .palette = 10 }, Kind.parse("10").?);
    try std.testing.expectEqualDeep(
        Kind{ .special = .selection_foreground },
        Kind.parse("selection_foreground").?,
    );
}

test "OSC: kitty color protocol kind string" {
    const testing = std.testing;

    var buf: [256]u8 = undefined;
    {
        const actual = try std.mem.print(&buf, "{f}", .{Kind{ .special = .foreground }});
        try testing.expectEqualStrings("foreground", actual);
    }
    {
        const actual = try std.mem.print(&buf, "{f}", .{Kind{ .palette = 42 }});
        try testing.expectEqualStrings("42", actual);
    }

    try testing.expect((Kind{ .palette = 42 }).hasTerminalQueryColor());
    try testing.expect((Kind{ .special = .foreground }).hasTerminalQueryColor());
    try testing.expect(!(Kind{ .special = .selection_background }).hasTerminalQueryColor());
}

test "OSC: kitty color target" {
    const testing = std.testing;
    try testing.expectEqualDeep(
        terminal.osc.color.Target{ .palette = 42 },
        (Kind{ .palette = 42 }).oscTarget().?,
    );
    try testing.expectEqualDeep(
        terminal.osc.color.Target{ .dynamic = .foreground },
        (Kind{ .special = .foreground }).oscTarget().?,
    );
    try testing.expectEqualDeep(
        terminal.osc.color.Target{ .dynamic = .background },
        (Kind{ .special = .background }).oscTarget().?,
    );
    try testing.expectEqualDeep(
        terminal.osc.color.Target{ .dynamic = .cursor },
        (Kind{ .special = .cursor }).oscTarget().?,
    );
    try testing.expectEqual(null, (Kind{ .special = .selection_background }).oscTarget());
}

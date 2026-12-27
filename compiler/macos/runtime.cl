// Runtime templates are ordered lists of fixed words and symbolic relocations.
// The contract fixes the exact template. The implementation keeps instruction
// groups next to their disassembly. Each entry ends with a semicolon. Spaces
// after the first one belong to the operand, including spaces in literals.
// The linker resolves distances for each image, including long branches.
// Builtins take x0..x3 and return x0. Nonleaf calls preserve x30 on the stack.

// Darwin UNIX traps take the syscall number in x16. Carry indicates
// failure, with errno in x0. Retry EINTR and advance on partial writes.
// sys_write(x0 descriptor, x1 data, x2 size) preserves x6 through x15.
intent ArmOutput() -> string {
    uses [];
    ensures result ==
        "label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;hex 1f1000f1;b.eq sys_more;b bad;label sys_progress;hex 1f0000f1;b.eq bad;hex 8400008b a50000eb;b.ne sys_more;label io_zero;hex 000080d2 c0035fd6;label sys_exit;hex 300080d2 011000d4 000020d4;bss digits;label stream_decimal;addr1 digits;hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;b.ne decimal_more;hex 1f0000f1;b.pl decimal_done;hex a6058052 46fc1f38;label decimal_done;hex 210002cb e00302aa c0035fd6;";
}
fn armOutput implements ArmOutput {
    return [] =
        // mov x3,x0; mov x4,x1; mov x5,x2; cmp x5,#0
        // mov x0,x3; mov x1,x4; mov x2,x5; mov x16,#4; svc #0x80
        // cmp x0,#4
        // cmp x0,#0; add x4,x4,x0; subs x5,x5,x0
        // mov x0,#0; ret; mov x16,#1; svc #0x80; brk #0
        "label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;hex 1f1000f1;b.eq sys_more;b bad;label sys_progress;hex 1f0000f1;b.eq bad;hex 8400008b a50000eb;b.ne sys_more;label io_zero;hex 000080d2 c0035fd6;label sys_exit;hex 300080d2 011000d4 000020d4;" +

        // Return an unsigned decimal span in x0,x1, with a minus sign for a
        // negative original value. Unsigned division covers INT64_MIN as well.
        // add x1,x1,#24; mov x2,x1; mov x3,#10; cmp x0,#0; cneg x4,x0,mi
        // udiv x5,x4,x3; msub x6,x5,x3,x4; add x6,x6,#48; strb w6,[x2,#-1]!; mov x4,x5; cmp x4,#0
        // cmp x0,#0; mov w6,#45; strb w6,[x2,#-1]!
        // sub x1,x1,x2; mov x0,x2; ret
        "bss digits;label stream_decimal;addr1 digits;hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;b.ne decimal_more;hex 1f0000f1;b.pl decimal_done;hex a6058052 46fc1f38;label decimal_done;hex 210002cb e00302aa c0035fd6;";
}

// Accept ASCII whitespace and one optional sign. Accumulate negatively
// so the minimum signed integer can be read. Check both halves of each
// multiplication, the subtraction and the final sign conversion.
intent ArmInteger() -> string {
    uses [];
    ensures result ==
        "label io_integer;hex e60300aa;label io_space;hex c1144038 3f800071;b.eq io_space;hex 22240051 5f100071;b.ls io_space;hex e303012a 3fac0071;b.eq io_sign;hex 3fb40071;b.ne io_first;label io_sign;hex c1144038;label io_first;hex 000080d2 420180d2;label io_digit;hex 21c00051 3f240071;b.hi invalid_number;hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;hex 000001eb;b.vs invalid_number;hex c1144038 3f000071;b.ne io_digit;hex 7fb40071;b.eq io_done;hex e00300eb;b.vs invalid_number;label io_done;hex c0035fd6;";
}
fn armInteger implements ArmInteger {
    return [] =
        // mov x6,x0; ldrb w1,[x6],#1; cmp w1,#32; sub w2,w1,#9; cmp w2,#4; mov w3,w1; cmp w1,#43
        // cmp w1,#45; ldrb w1,[x6],#1; mov x0,#0; mov x2,#10; sub w1,w1,#48; cmp w1,#9
        // smulh x4,x0,x2; mul x0,x0,x2; cmp x4,x0,asr #63; subs x0,x0,x1
        // ldrb w1,[x6],#1; cmp w1,#0; cmp w3,#45; negs x0,x0; ret
        "label io_integer;hex e60300aa;label io_space;hex c1144038 3f800071;b.eq io_space;hex 22240051 5f100071;b.ls io_space;hex e303012a 3fac0071;b.eq io_sign;hex 3fb40071;b.ne io_first;label io_sign;hex c1144038;label io_first;hex 000080d2 420180d2;label io_digit;hex 21c00051 3f240071;b.hi invalid_number;hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;hex 000001eb;b.vs invalid_number;hex c1144038 3f000071;b.ne io_digit;hex 7fb40071;b.eq io_done;hex e00300eb;b.vs invalid_number;label io_done;hex c0035fd6;";
}

// Handle zero names the empty string. Each record contains a 32-bit
// offset and a 32-bit length. ptr returns x0 data, x1 length, using x4/x5.
intent ArmPool() -> string {
    uses [];
    ensures result ==
        "bss pool_bytes;bss pool_rows;bss pool_buckets;bss pool_last;bss pool_end;label ptr;load4 pool_last;hex 1f0004eb;b.hi pool_invalid;addr4 pool_rows;hex 840c008b 80044029;addr5 pool_bytes;hex a000008b c0035fd6;label rt_len;hex fe0f1ff8;bl ptr;hex e00301aa;hex fe0741f8;hex c0035fd6;label rt_byte;hex e20301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 5f0001eb;b.hs pool_zero;hex 00686238 c0035fd6;label rt_part;hex e30301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 210003eb;b.lo pool_bounds;hex 5f0001eb;b.hi pool_bounds;hex 0000038b e10302aa;b intern;label rt_arg;load1 argc;hex 1f0001eb;b.hs pool_arg;load1 argv;hex 207860f8;";
}
fn armPool implements ArmPool {
    return [] =
        // cmp x0,x4
        // add x4,x4,x0,lsl #3; ldp w0,w1,[x4]; add x0,x5,x0; ret
        // str x30,[sp,#-16]!; mov x0,x1; ldr x30,[sp],#16; ret
        // mov x2,x1; str x30,[sp,#-16]!; ldr x30,[sp],#16; cmp x2,x1; ldrb w0,[x0,x2]; ret; mov x3,x1; str x30,[sp,#-16]!
        // ldr x30,[sp],#16; subs x1,x1,x3; cmp x2,x1; add x0,x0,x3; mov x1,x2; cmp x0,x1
        // ldr x0,[x1,x0,lsl #3]
        "bss pool_bytes;bss pool_rows;bss pool_buckets;bss pool_last;bss pool_end;label ptr;load4 pool_last;hex 1f0004eb;b.hi pool_invalid;addr4 pool_rows;hex 840c008b 80044029;addr5 pool_bytes;hex a000008b c0035fd6;label rt_len;hex fe0f1ff8;bl ptr;hex e00301aa;hex fe0741f8;hex c0035fd6;label rt_byte;hex e20301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 5f0001eb;b.hs pool_zero;hex 00686238 c0035fd6;label rt_part;hex e30301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 210003eb;b.lo pool_bounds;hex 5f0001eb;b.hi pool_bounds;hex 0000038b e10302aa;b intern;label rt_arg;load1 argc;hex 1f0001eb;b.hs pool_arg;load1 argv;hex 207860f8;";
}

intent ArmEscape() -> string {
    uses [];
    ensures result ==
        "label stream_special;hex 81154038 3f000071;b.eq stream_close;hex 3f340071;b.ne escape_next_0;lit0 \\r;b stream_escaped;label escape_next_0;hex 3f280071;b.ne escape_next_1;lit0 \\n;b stream_escaped;label escape_next_1;hex 3f240071;b.ne escape_next_2;lit0 \\t;b stream_escaped;label escape_next_2;hex 3f880071;b.ne escape_next_3;lit0 \\\";b stream_escaped;label escape_next_3;hex 3f700171;b.ne escape_next_4;lit0 \\\\;b stream_escaped;label escape_next_4;b stream_control;label stream_escaped;hex 410080d2;bl stream_write;b stream_run;label stream_close;hex fe0741f8;lit0 \";b stream;";
}
fn armEscape implements ArmEscape {
    return [] =
        // ldrb w1,[x12],#1; cmp w1,#0; cmp w1,#13; cmp w1,#10
        // cmp w1,#9; cmp w1,#34
        // cmp w1,#92
        // mov x1,#2; ldr x30,[sp],#16
        "label stream_special;hex 81154038 3f000071;b.eq stream_close;hex 3f340071;b.ne escape_next_0;lit0 \\r;b stream_escaped;label escape_next_0;hex 3f280071;b.ne escape_next_1;lit0 \\n;b stream_escaped;label escape_next_1;hex 3f240071;b.ne escape_next_2;lit0 \\t;b stream_escaped;label escape_next_2;hex 3f880071;b.ne escape_next_3;lit0 \\\";b stream_escaped;label escape_next_3;hex 3f700171;b.ne escape_next_4;lit0 \\\\;b stream_escaped;label escape_next_4;b stream_control;label stream_escaped;hex 410080d2;bl stream_write;b stream_run;label stream_close;hex fe0741f8;lit0 \";b stream;";
}

// Checked strings contain at most 4096 bytes. length clobbers only
// x0, x4 and x5. compare returns the signed byte difference and NZCV.
intent ArmText() -> string {
    uses [];
    ensures result ==
        "label length;hex e40300aa 000080d2;label length_more;hex 85686038 bf000071;b.eq length_done;hex 00040091 1f0440f1;b.ls length_more;b bad;label length_done;hex c0035fd6;label compare;hex e40300aa;label compare_more;hex 82144038 23144038 400003eb;b.ne compare_done;hex 7f000071;b.ne compare_more;label compare_done;hex c0035fd6;";
}
fn armText implements ArmText {
    return [] =
        // mov x4,x0; mov x0,#0; ldrb w5,[x4,x0]; cmp w5,#0; add x0,x0,#1; cmp x0,#4096
        // ret; mov x4,x0
        // ldrb w2,[x4],#1; ldrb w3,[x1],#1; subs x0,x2,x3
        // cmp w3,#0; ret
        "label length;hex e40300aa 000080d2;label length_more;hex 85686038 bf000071;b.eq length_done;hex 00040091 1f0440f1;b.ls length_more;b bad;label length_done;hex c0035fd6;label compare;hex e40300aa;label compare_more;hex 82144038 23144038 400003eb;b.ne compare_done;hex 7f000071;b.ne compare_more;label compare_done;hex c0035fd6;";
}

intent ArmJoin() -> string {
    uses [];
    ensures result ==
        "label copy;lit1 ;label join;hex fe0f1ff8;hex e60300aa;bl length;hex e70300aa e00301aa;bl length;hex fe0741f8;hex e400008b 9f0440f1;b.hi bad;hex e40303aa ff0000f1;b.eq join_right;label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;label join_right;hex 25144038 85140038 bf000071;b.ne join_right;hex e00303aa c0035fd6;label span;hex fe0f1ff8;hex e60300aa;bl length;hex fe0741f8;hex 5f0000eb;b.hi bad;hex 420001eb;b.lo bad;hex c600018b e00303aa 5f0000f1;b.eq span_done;label span_more;hex c5144038 65140038 420400f1;b.ne span_more;label span_done;hex 7f000039 c0035fd6;";
}
fn armJoin implements ArmJoin {
    return [] =
        // x3 points at an independent destination. Validate both lengths
        // before copying the left and right strings in x0 and x1.
        // str x30,[sp,#-16]!; mov x6,x0; mov x7,x0; mov x0,x1; ldr x30,[sp],#16; add x4,x7,x0; cmp x4,#4096; mov x4,x3; cmp x7,#0
        // ldrb w5,[x6],#1; strb w5,[x4],#1; subs x7,x7,#1
        // ldrb w5,[x1],#1; strb w5,[x4],#1; cmp w5,#0; mov x0,x3; ret
        "label copy;lit1 ;label join;hex fe0f1ff8;hex e60300aa;bl length;hex e70300aa e00301aa;bl length;hex fe0741f8;hex e400008b 9f0440f1;b.hi bad;hex e40303aa ff0000f1;b.eq join_right;label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;label join_right;hex 25144038 85140038 bf000071;b.ne join_right;hex e00303aa c0035fd6;" +

        // A half-open slice requires 0 <= x1 <= x2 <= length(x0).
        // str x30,[sp,#-16]!; mov x6,x0; ldr x30,[sp],#16; cmp x2,x0; subs x2,x2,x1; add x6,x6,x1; mov x0,x3; cmp x2,#0
        // ldrb w5,[x6],#1; strb w5,[x3],#1; subs x2,x2,#1
        // strb wzr,[x3]; ret
        "label span;hex fe0f1ff8;hex e60300aa;bl length;hex fe0741f8;hex 5f0000eb;b.hi bad;hex 420001eb;b.lo bad;hex c600018b e00303aa 5f0000f1;b.eq span_done;label span_more;hex c5144038 65140038 420400f1;b.ne span_more;label span_done;hex 7f000039 c0035fd6;";
}

// The newline has its own reserved slot. Output is all-or-nothing
// with respect to argument, precondition and result validation.
intent ArmConsole() -> string {
    uses [];
    ensures result ==
        "hex 41018052 c1160038 e1031baa c20201cb 200080d2;bl sys_write;hex 000080d2;b sys_exit;label invalid_number;label bad;hex 400080d2;b sys_exit;label io_string;hex fe0f1ff8;hex e20300aa;bl length;hex fe0741f8;hex e10300aa e00302aa;b io_append;label io_decimal;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;label io_append;hex e20216cb 3f0002eb;b.hi bad;hex 3f0000f1;b.eq io_done_copy;label io_copy;hex 02144038 c2160038 210400f1;b.ne io_copy;label io_done_copy;hex c0035fd6;";
}
fn armConsole implements ArmConsole {
    return [] =
        // mov w1,#10; strb w1,[x22],#1; mov x1,x27; sub x2,x22,x1; mov x0,#1
        // mov x0,#0
        // mov x0,#2; str x30,[sp,#-16]!; mov x2,x0; ldr x30,[sp],#16; mov x1,x0; mov x0,x2
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // sub x2,x23,x22; cmp x1,x2; cmp x1,#0
        // ldrb w2,[x0],#1; strb w2,[x22],#1; subs x1,x1,#1; ret
        "hex 41018052 c1160038 e1031baa c20201cb 200080d2;bl sys_write;hex 000080d2;b sys_exit;label invalid_number;label bad;hex 400080d2;b sys_exit;label io_string;hex fe0f1ff8;hex e20300aa;bl length;hex fe0741f8;hex e10300aa e00302aa;b io_append;label io_decimal;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;label io_append;hex e20216cb 3f0002eb;b.hi bad;hex 3f0000f1;b.eq io_done_copy;label io_copy;hex 02144038 c2160038 210400f1;b.ne io_copy;label io_done_copy;hex c0035fd6;";
}

// Walk descriptors in source order. X20 counts remaining arguments
// including the program name. X19 skips that name. Never load at one.
// The common case uses zero-fill storage. Above 1024 inputs, one
// command-lifetime mapping provides 8 bytes per argument for view cells
// and 24 for output, plus 4096 result bytes and room for a newline.
// The unsigned 32-bit argc fits before either shift. X27 and X26 hold
// the output base and limit across the call, outside checked scratch.
intent ArmRead() -> string {
    uses [];
    ensures result == "label input;hex 1f441bd5 9f0610f1;b.hi large_args;bss io_views;addr1 io_views;hex fa0301aa;bss io_buffer;addr1 io_buffer;hex fb0301aa 0a808cd2 2a000a8b;b arg_start;label large_args;hex e117148b 21084091 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs bad;hex 1f0000f1;b.eq bad;hex fa0300aa 1b0c148b 0a14148b 4a054091;label arg_start;hex e9031eaa f8030091 f9031daa;label read_arg;hex 1f031deb;b.hs read_done;hex 150340f9 bf0600f1;b.eq read_text;hex 165f41a9 b53242d3 fc0319aa bf0200f1;b.eq read_number;hex bf0210f1;b.ls view_size;hex bf2610f1;b.hs read_owner;hex b50610d1 b57b75f8;label view_size;hex bf0214eb;b.hs bad;hex 150700f9 3a0300f9 fc031aaa 5a0f158b bf0200f1;b.eq read_next;label read_number;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8;bl io_number;hex 1f0016eb;b.lt bad;hex 1f0017eb;b.gt bad;hex 808700f8 b50600f1;b.gt read_number;b read_next;label read_owner;bl heap_output;b read_next;label read_text;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8 200300f9;bl length;label read_next;hex 18830091 39230091;b read_arg;label read_done;hex 9f0600f1;b.ne bad;hex fa030aaa 20015fd6;";
}
fn armRead implements ArmRead {
    return [] =
        // MSR FPCR,XZR sets nearest-even and preserves subnormals. CMP X20,#1025. A small request fits both static regions.
        "label input;hex 1f441bd5 9f0610f1;b.hi large_args;bss io_views;addr1 io_views;hex fa0301aa;" +
        "bss io_buffer;addr1 io_buffer;hex fb0301aa 0a808cd2 2a000a8b;b arg_start;" +
        // mmap(0,32*argc+8192,3,MAP_ANON|MAP_PRIVATE,-1,0)
        "label large_args;hex e117148b 21084091 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs bad;" +
        // x26=base, x27=base+8*argc, x10=base+32*argc+4096
        "hex 1f0000f1;b.eq bad;hex fa0300aa 1b0c148b 0a14148b 4a054091;" +
        // io_number and length preserve X9 (link) and X10 (output limit).
        "label arg_start;hex e9031eaa f8030091 f9031daa;" +
        "label read_arg;hex 1f031deb;b.hs read_done;hex 150340f9 bf0600f1;b.eq read_text;" +
        // Bits 2..12 hold width. Higher bits select the numeric input format.
        "hex 165f41a9 b53242d3 fc0319aa bf0200f1;b.eq read_number;" +
        // Tags 1025..1032 borrow earlier lengths, 1033..1040 own the output.
        "hex bf0210f1;b.ls view_size;hex bf2610f1;b.hs read_owner;hex b50610d1 b57b75f8;" +
        // Reject a negative or truncated length before advancing X26.
        // Save the resolved count in descriptor word one for writeback.
        "label view_size;hex bf0214eb;b.hs bad;hex 150700f9 3a0300f9 fc031aaa 5a0f158b bf0200f1;b.eq read_next;" +
        "label read_number;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8;bl io_number;" +
        "hex 1f0016eb;b.lt bad;hex 1f0017eb;b.gt bad;hex 808700f8 b50600f1;b.gt read_number;b read_next;" +
        "label read_owner;bl heap_output;b read_next;label read_text;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8 200300f9;bl length;" +
        "label read_next;hex 18830091 39230091;b read_arg;" +
        "label read_done;hex 9f0600f1;b.ne bad;hex fa030aaa 20015fd6;";
}

// Keep 4096 result bytes and a bounded writeback buffer, plus a
// newline outside the exclusive X23 limit. Bit one selects writers.
// Reload their addresses from the original frame after the call.
intent ArmDisplay(text:0..2) -> string {
    uses [];
    ensures result == "bl heap_answer;" +
        (text==1 ? "bl io_string;" : text==2 ? "bl io_real;" : "bl io_decimal;") +
        "hex f8030091 f9031daa;label write_arg;hex 1f031deb;b.hs write_done;hex 150340f9 bf027ff2;b.eq write_next;hex 150740f9 bf0200f1;b.eq write_next;hex 340340f9;label write_cell;bl heap_space;hex 01048052 c1160038 808640f8;bl io_cell;hex b50600f1;b.ne write_cell;label write_next;hex 18830091 39230091;b write_arg;label write_done;";
}
fn armDisplay implements ArmDisplay {
    return [text] =
        // Restore the write buffer and recover an owned result's length.
        "bl heap_answer;" +
        (text==1 ? "bl io_string;" : text==2 ? "bl io_real;" : "bl io_decimal;") +
        // mov x24, sp mov x25, x29
        "hex f8030091 f9031daa;" +
        // cmp x24, x29 ldr x21, [x24] tst x21, #2
        "label write_arg;hex 1f031deb;b.hs write_done;hex 150340f9 bf027ff2;b.eq write_next;" +
        // ldr x21, [x24,#8] cmp x21,#0 ldr x20, [x25]
        "hex 150740f9 bf0200f1;b.eq write_next;hex 340340f9;" +
        // Flush if necessary, then mov w1, #0x20 strb w1, [x22], #1 ldr x0, [x20], #8
        "label write_cell;bl heap_space;hex 01048052 c1160038 808640f8;bl io_cell;" +
        // subs x21, x21, #1
        "hex b50600f1;b.ne write_cell;" +
        // add x24, x24, #0x20 add x25, x25, #8
        "label write_next;hex 18830091 39230091;b write_arg;label write_done;";
}

// Display falls through to the console exit. The forward call to input
// returns to the precondition with every frame slot initialized.
intent ArmCommandRuntime(text:0..2) -> string {
    uses [ArmDisplay,ArmConsole,ArmRead,ArmInteger,ArmOutput,ArmText,ArmJoin];
    ensures result ==
        "bl heap_answer;" +
        (text==1 ? "bl io_string;" : text==2 ? "bl io_real;" : "bl io_decimal;") +
        "hex f8030091 f9031daa;label write_arg;hex 1f031deb;b.hs write_done;hex 150340f9 bf027ff2;b.eq write_next;hex 150740f9 bf0200f1;b.eq write_next;hex 340340f9;label write_cell;bl heap_space;hex 01048052 c1160038 808640f8;bl io_cell;hex b50600f1;b.ne write_cell;label write_next;hex 18830091 39230091;b write_arg;label write_done;" +
        "hex 41018052 c1160038 e1031baa c20201cb 200080d2;bl sys_write;hex 000080d2;b sys_exit;label invalid_number;label bad;hex 400080d2;b sys_exit;label io_string;hex fe0f1ff8;hex e20300aa;bl length;hex fe0741f8;hex e10300aa e00302aa;b io_append;label io_decimal;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;label io_append;hex e20216cb 3f0002eb;b.hi bad;hex 3f0000f1;b.eq io_done_copy;label io_copy;hex 02144038 c2160038 210400f1;b.ne io_copy;label io_done_copy;" +
        "hex c0035fd6;label io_integer;hex e60300aa;label io_space;hex c1144038 3f800071;b.eq io_space;hex 22240051 5f100071;b.ls io_space;hex e303012a 3fac0071;b.eq io_sign;hex 3fb40071;b.ne io_first;label io_sign;hex c1144038;label io_first;hex 000080d2 420180d2;label io_digit;hex 21c00051 3f240071;b.hi invalid_number;hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;hex 000001eb;b.vs invalid_number;hex c1144038 3f000071;b.ne io_digit;hex 7fb40071;b.eq io_done;hex e00300eb;" +
        "b.vs invalid_number;label io_done;hex c0035fd6;label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;hex 1f1000f1;b.eq sys_more;b bad;label sys_progress;hex 1f0000f1;b.eq bad;hex 8400008b a50000eb;b.ne sys_more;label io_zero;hex 000080d2 c0035fd6;label sys_exit;hex 300080d2 011000d4 000020d4;bss digits;label stream_decimal;addr1 digits;" +
        "hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;b.ne decimal_more;hex 1f0000f1;b.pl decimal_done;hex a6058052 46fc1f38;label decimal_done;hex 210002cb e00302aa c0035fd6;label length;hex e40300aa 000080d2;label length_more;hex 85686038 bf000071;b.eq length_done;hex 00040091 1f0440f1;b.ls length_more;b bad;label length_done;hex c0035fd6;label compare;hex e40300aa;label compare_more;" +
        "hex 82144038 23144038 400003eb;b.ne compare_done;hex 7f000071;b.ne compare_more;label compare_done;hex c0035fd6;label copy;lit1 ;label join;hex fe0f1ff8;hex e60300aa;bl length;hex e70300aa e00301aa;bl length;hex fe0741f8;hex e400008b 9f0440f1;b.hi bad;hex e40303aa ff0000f1;b.eq join_right;label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;label join_right;hex 25144038 85140038 bf000071;b.ne join_right;hex e00303aa c0035fd6;label span;hex fe0f1ff8;hex e60300aa;bl length;hex fe0741f8;hex 5f0000eb;b.hi bad;hex 420001eb;b.lo bad;hex c600018b e00303aa 5f0000f1;b.eq span_done;label span_more;hex c5144038 65140038 420400f1;b.ne span_more;label span_done;hex 7f000039 c0035fd6;" +
        "label input;hex 1f441bd5 9f0610f1;b.hi large_args;bss io_views;addr1 io_views;hex fa0301aa;bss io_buffer;addr1 io_buffer;hex fb0301aa 0a808cd2 2a000a8b;b arg_start;label large_args;hex e117148b 21084091 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs bad;hex 1f0000f1;b.eq bad;hex fa0300aa 1b0c148b 0a14148b 4a054091;label arg_start;hex e9031eaa f8030091 f9031daa;label read_arg;hex 1f031deb;b.hs read_done;hex 150340f9 bf0600f1;b.eq read_text;hex 165f41a9 b53242d3 fc0319aa bf0200f1;b.eq read_number;hex bf0210f1;b.ls view_size;hex bf2610f1;b.hs read_owner;hex b50610d1 b57b75f8;label view_size;hex bf0214eb;b.hs bad;hex 150700f9 3a0300f9 fc031aaa 5a0f158b bf0200f1;b.eq read_next;label read_number;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8;bl io_number;hex 1f0016eb;b.lt bad;hex 1f0017eb;b.gt bad;hex 808700f8 b50600f1;b.gt read_number;b read_next;label read_owner;bl heap_output;b read_next;label read_text;hex 9f0600f1;b.ls bad;hex 940600f1 608640f8 200300f9;bl length;label read_next;hex 18830091 39230091;b read_arg;label read_done;hex 9f0600f1;b.ne bad;hex fa030aaa 20015fd6;";
}
fn armCommandRuntime implements ArmCommandRuntime {
    return [armDisplay,text,armConsole,armInteger,armOutput,armText,armJoin,armRead] =
        armDisplay(text)+armConsole()+
        armInteger()+armOutput()+armText()+armJoin()+armRead();
}

// The frame pointer minus SP is 32*n plus an optional 16-byte
// output mode. Dividing by 32 recovers n. Each tag encodes a view
// width in bits 2 and above. Bit 1 denotes a writer, bit 0 text.
intent ArmGuards() -> string {
    uses [];
    ensures result == "label boundary;hex e9030091 aa0309cb 4afd45d3 2b0080d2 1f017ff2;b.eq ranges;label outer;hex 7f010aeb;b.hs ranges;hex 2c150b8b 8d0140f9 bf1100f1;b.lo skip;hex a07b6bf8 aefd42d3 0e0c0e8b 0f0080d2;label inner;hex ff010beb;b.hs skip;hex 26150f8b c60040f9 df1000f1;b.lo next;hex c7000daa ff007ff2;b.eq next;hex a17b6ff8 df0101eb;b.ls next;hex c2fc42d3 220c028b 5f0000eb;b.hi fault:update-alias;label next;hex ef050091;b inner;label skip;hex 6b050091;b outer;label ranges;hex 0b0080d2 ec031eaa;label slot;hex 7f010aeb;b.hs done;hex e70741f8 e10bc1a8 a07b6bf8 ff0400f1;b.eq text;hex e7fc42d3 ff0000f1;b.eq test;hex e60300aa;label cell;hex c08440f8;label test;hex 1f0001eb;b.lt fault:argument-range;hex 1f0002eb;b.gt fault:argument-range;hex e70400f1;b.gt cell;b more;label text;bl ptr;hex 3f0440f1;b.hi fault:string-length;hex a07b2bf8;label more;hex 6b050091;b slot;label done;hex 80015fd6;";
}
fn armGuards implements ArmGuards {
    return [] =
        // First pass. Skip it if no tag has bit 1 set in X8.
        // For each view j from 1 to n-1, compare its
        // half-open address range with every earlier view i. Read-only
        // pairs and touching endpoints are permitted. Never load an
        // element or dereference a text handle before resolving aliases.
        // mov x9,sp; sub x10,x29,x9; lsr x10,x10,#5; mov x11,#1; tst x8,#2
        "label boundary;hex e9030091 aa0309cb 4afd45d3 2b0080d2 1f017ff2;b.eq ranges;" +
        // cmp x11, x10; add x12, x9, x11, lsl #5; ldr x13, [x12]; cmp x13, #4
        "label outer;hex 7f010aeb;b.hs ranges;hex 2c150b8b 8d0140f9 bf1100f1;b.lo skip;" +
        // ldr x0, [x29, x11, lsl #3]; lsr x14, x13, #2; add x14, x0, x14, lsl #3; mov x15, #0
        "hex a07b6bf8 aefd42d3 0e0c0e8b 0f0080d2;" +
        // cmp x15, x11; add x6, x9, x15, lsl #5; ldr x6, [x6]; cmp x6, #4
        "label inner;hex ff010beb;b.hs skip;hex 26150f8b c60040f9 df1000f1;b.lo next;" +
        // orr x7, x6, x13; tst x7, #2; ldr x1, [x29, x15, lsl #3]; cmp x14, x1
        "hex c7000daa ff007ff2;b.eq next;hex a17b6ff8 df0101eb;b.ls next;" +
        // lsr x2, x6, #2; add x2, x1, x2, lsl #3; cmp x2, x0
        "hex c2fc42d3 220c028b 5f0000eb;b.hi fault:update-alias;" +
        // add x15, x15, #1
        "label next;hex ef050091;b inner;" +
        // add x11, x11, #1
        "label skip;hex 6b050091;b outer;" +
        // Second pass. Pop descriptors in parameter order. X12 saves
        // the return address across ptr, which uses X0, X1, X4 and X5.
        // A zero element count selects a single scalar comparison.
        // mov x11, #0; mov x12, x30
        "label ranges;hex 0b0080d2 ec031eaa;" +
        // cmp x11, x10; ldr x7, [sp], #0x10; ldp x1, x2, [sp], #0x10; ldr x0, [x29, x11, lsl #3]; cmp x7, #1
        "label slot;hex 7f010aeb;b.hs done;hex e70741f8 e10bc1a8 a07b6bf8 ff0400f1;b.eq text;" +
        // lsr x7, x7, #2; cmp x7, #0; mov x6, x0
        "hex e7fc42d3 ff0000f1;b.eq test;hex e60300aa;" +
        // ldr x0, [x6], #8
        "label cell;hex c08440f8;" +
        // cmp x0, x1; cmp x0, x2; subs x7, x7, #1
        "label test;hex 1f0001eb;b.lt fault:argument-range;hex 1f0002eb;b.gt fault:argument-range;hex e70400f1;b.gt cell;b more;" +
        // cmp x1, #1, lsl #12; str x0, [x29, x11, lsl #3]
        "label text;bl ptr;hex 3f0440f1;b.hi fault:string-length;hex a07b2bf8;" +
        // add x11, x11, #1
        "label more;hex 6b050091;b slot;" +
        // ret x12
        "label done;hex 80015fd6;";
}

intent ArmSystemRuntime(interactive:0..1, self:0..1) -> string {
    uses [ArmOutput,ArmPublish];
    ensures result ==
        (self==1 ? "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" +
        (interactive==1 ? "bss published_bytes;store0 published_bytes;" : "") +
        "hex f40300aa;addr10@ mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;hex 0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54;addr10@ mImage2;hex 8c0244d1;label publish_tail;hex 438540f8 63150038 8c0500f1 a1ffff54;load0@ mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;hex f50300aa;addr1@ mImage;hex e20314aa;bl sys_write;hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" +
        (interactive==1 ? "b publish_done;" : "b sys_exit;") +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;label publish_stdout;addr1@ mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;label publish_done;" +
        (interactive==1 ? "hex 1f0000ea;b.ne proof_exit;load1@ incremental;hex 3f0001ea;b.ne proof_wait;label proof_exit;" : "") : "") +
        "bss finishing;hex f30300aa 200080d2;store0 finishing;bl flush;hex e00313aa;b sys_exit;label bad;load0 finishing;hex 00040091;b sys_exit;label fault:subtraction overflow;lit0 runtime: subtraction overflow\n;b panic;label fault:addition overflow;lit0 runtime: addition overflow\n;b panic;label fault:multiplication overflow;lit0 runtime: multiplication overflow\n;b panic;label fault:invalid division;lit0 runtime: invalid division\n;b panic;" +
        "label fault:invalid remainder;lit0 runtime: invalid remainder\n;b panic;label fault:call depth;lit0 runtime: call depth\n;b panic;label fault:buffer bounds;lit0 runtime: buffer bounds\n;b panic;label fault:argument-range;lit0 runtime: argument-range\n;b panic;label fault:string-length;lit0 runtime: string-length\n;b panic;label fault:precondition;lit0 runtime: precondition\n;b panic;label fault:update-alias;lit0 runtime: update-alias\n;b panic;" +
        (interactive==0 ? "label rt_cacheOpen;label rt_cacheGet;label rt_cachePut;" : "") +
        "label rt_cacheCommit;b io_zero;label rt_nargs;load0 argc;hex c0035fd6;label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;hex 1f1000f1;b.eq sys_more;b bad;label sys_progress;hex 1f0000f1;b.eq bad;hex 8400008b a50000eb;b.ne sys_more;label io_zero;hex 000080d2 c0035fd6;label sys_exit;hex 300080d2 011000d4 000020d4;" +
        "bss digits;label stream_decimal;addr1 digits;hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;b.ne decimal_more;hex 1f0000f1;b.pl decimal_done;hex a6058052 46fc1f38;label decimal_done;hex 210002cb e00302aa c0035fd6;label sys_init;hex e003002a;store0 argc;store1 argv;hex c0035fd6;bss file_block;label sys_read;hex 0c0080d2;b sys_file;label sys_baseline;addr12 file_block;" +
        "label sys_file;hex e90300aa ea0301aa eb0302aa;hex ed0302aa;label sys_open;hex e00309aa 010080d2 020080d2;hex b00080d2 011000d4;b.lo sys_opened;hex 1f1000f1;b.eq sys_open;b sys_file_error;label sys_opened;hex e80300aa;hex 9f0100f1;b.eq sys_chunk;hex fe0f1ff8;bl stream_take;hex fe0741f8;hex ea0301aa eb0302aa ed0302aa;label sys_chunk;hex 9f0100f1;b.ne sys_compare;hex 7f0100f1;b.eq sys_done;hex e1030aaa e2030baa;b sys_transfer;label sys_compare;hex e1030caa 020082d2;" +
        "label sys_transfer;hex e00308aa 700080d2 011000d4;b.lo sys_received;hex 1f1000f1;b.eq sys_chunk;b sys_file_error;label sys_received;hex 1f0000f1;b.eq sys_done;hex 9f0100f1;b.ne sys_block;hex 4a01008b 6b0100cb;b sys_chunk;label sys_block;hex e1030caa;label sys_prefix;hex 22144038 7f0100f1;b.eq sys_tail;hex 43154038 5f00036b;b.ne sys_mismatch;hex 6b0500d1;b sys_next;label sys_tail;hex 5f340071;b.eq sys_next;hex 5f280071;b.ne sys_mismatch;label sys_next;hex 000400f1;b.ne sys_prefix;b sys_chunk;label sys_mismatch;hex 0d0080d2;b sys_close;label sys_done;hex ad010bcb 7f0100f1 e3179f9a;hex 9f0100f1 ad01839a;label sys_close;hex e00308aa d00080d2 011000d4;b.hs sys_file_error;hex e0030daa c0035fd6;label sys_file_error;hex e00309aa;bl stream_message;lit0 : cannot read file\n;bl stream_message;bl flush;hex 400080d2;b sys_exit;";
}
fn armSystemRuntime implements ArmSystemRuntime {
    // A self session binds these names in ArmSession. Otherwise all
    // cache operations return zero, as does cacheCommit on both paths.
    let stubs [interactive] = interactive==0 ? "label rt_cacheOpen;label rt_cacheGet;label rt_cachePut;" : "";
    return [armOutput,stubs,armPublish,interactive,self] =
        (self==1 ? armPublish(interactive) : "") +
        // Immediately follows the call to the raw entry. Preserve its status
        // while flushing. I/O failure in the final flush changes the status to 2.
        // mov x19,x0; mov x0,#1; mov x0,x19; add x0,x0,#1
        "bss finishing;hex f30300aa 200080d2;store0 finishing;bl flush;hex e00313aa;b sys_exit;label bad;load0 finishing;hex 00040091;b sys_exit;label fault:subtraction overflow;lit0 runtime: subtraction overflow\n;b panic;label fault:addition overflow;lit0 runtime: addition overflow\n;b panic;label fault:multiplication overflow;lit0 runtime: multiplication overflow\n;b panic;label fault:invalid division;lit0 runtime: invalid division\n;b panic;label fault:invalid remainder;lit0 runtime: invalid remainder\n;b panic;label fault:call depth;lit0 runtime: call depth\n;b panic;label fault:buffer bounds;lit0 runtime: buffer bounds\n;b panic;label fault:argument-range;lit0 runtime: argument-range\n;b panic;label fault:string-length;lit0 runtime: string-length\n;b panic;" +
        "label fault:precondition;lit0 runtime: precondition\n;b panic;label fault:update-alias;lit0 runtime: update-alias\n;b panic;" +

        stubs+"label rt_cacheCommit;b io_zero;" +
        "label rt_nargs;load0 argc;hex c0035fd6;" + // ret

        armOutput() +
        // LC_MAIN supplies argc and a vector of NUL-terminated byte strings.
        "label sys_init;hex e003002a;store0 argc;store1 argv;hex c0035fd6;" + // mov w0,w0; ret

        // sys_read(path, destination, capacity) returns the byte count.
        // sys_baseline(path) takes the capture only after opening the file.
        // Match AMD64 and the reference runtime's file error precedence.
        // Keep the file descriptor, path, cursor and remaining length in x8..x11.
        // mov x12,#0; mov x9,x0; mov x10,x1; mov x11,x2; mov x13,x2
        // mov x0,x9; mov x1,#0; mov x2,#0; mov x16,#5; svc #0x80
        // cmp x0,#4
        // mov x8,x0; cmp x12,#0; str x30,[sp,#-16]!; ldr x30,[sp],#16; mov x10,x1; mov x11,x2; mov x13,x2
        "bss file_block;label sys_read;hex 0c0080d2;b sys_file;label sys_baseline;addr12 file_block;label sys_file;hex e90300aa ea0301aa eb0302aa;hex ed0302aa;label sys_open;hex e00309aa 010080d2 020080d2;hex b00080d2 011000d4;b.lo sys_opened;hex 1f1000f1;b.eq sys_open;b sys_file_error;label sys_opened;hex e80300aa;hex 9f0100f1;b.eq sys_chunk;hex fe0f1ff8;bl stream_take;hex fe0741f8;hex ea0301aa eb0302aa ed0302aa;" +

        // cmp x12,#0; cmp x11,#0; mov x1,x10; mov x2,x11; mov x1,x12; mov x2,#4096
        // mov x0,x8; mov x16,#3; svc #0x80; cmp x0,#4
        // cmp x0,#0; cmp x12,#0; add x10,x10,x0; sub x11,x11,x0; mov x1,x12
        // ldrb w2,[x1],#1; cmp x11,#0; ldrb w3,[x10],#1; cmp w2,w3
        // sub x11,x11,#1; cmp w2,#13; cmp w2,#10; subs x0,x0,#1
        // mov x13,#0
        // sub x13,x13,x11; cmp x11,#0; cset x3,eq; cmp x12,#0; csel x13,x13,x3,eq
        // mov x0,x8; mov x16,#6; svc #0x80; mov x0,x13; ret; mov x0,x9
        "label sys_chunk;hex 9f0100f1;b.ne sys_compare;hex 7f0100f1;b.eq sys_done;hex e1030aaa e2030baa;b sys_transfer;label sys_compare;hex e1030caa 020082d2;label sys_transfer;hex e00308aa 700080d2 011000d4;b.lo sys_received;hex 1f1000f1;b.eq sys_chunk;b sys_file_error;label sys_received;hex 1f0000f1;b.eq sys_done;hex 9f0100f1;b.ne sys_block;hex 4a01008b 6b0100cb;b sys_chunk;label sys_block;hex e1030caa;label sys_prefix;hex 22144038 7f0100f1;b.eq sys_tail;hex 43154038 5f00036b;b.ne sys_mismatch;hex 6b0500d1;b sys_next;label sys_tail;hex 5f340071;b.eq sys_next;hex 5f280071;b.ne sys_mismatch;label sys_next;hex 000400f1;b.ne sys_prefix;b sys_chunk;label sys_mismatch;hex 0d0080d2;b sys_close;label sys_done;hex ad010bcb 7f0100f1 e3179f9a;hex 9f0100f1 ad01839a;" +
        // mov x0,#2
        "label sys_close;hex e00308aa d00080d2 011000d4;b.hs sys_file_error;hex e0030daa c0035fd6;label sys_file_error;hex e00309aa;bl stream_message;lit0 : cannot read file\n;bl stream_message;bl flush;hex 400080d2;b sys_exit;";
}



// Emit each library section separately to keep the length of every
// generated instruction stream within the 4096-byte checked text limit.
intent ArmRuntime(section:0..4) -> string {
    uses [ArmPool,ArmInteger,ArmEscape,ArmText,ArmJoin,ArmRecord,ArmGuards];
    ensures result == (section==0 ?
        "bss pool_bytes;bss pool_rows;bss pool_buckets;bss pool_last;bss pool_end;label ptr;load4 pool_last;hex 1f0004eb;b.hi pool_invalid;addr4 pool_rows;hex 840c008b 80044029;addr5 pool_bytes;hex a000008b c0035fd6;label rt_len;hex fe0f1ff8;bl ptr;hex e00301aa;hex fe0741f8;hex c0035fd6;label rt_byte;hex e20301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 5f0001eb;b.hs pool_zero;hex 00686238 c0035fd6;label rt_part;hex e30301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 210003eb;" +
        "b.lo pool_bounds;hex 5f0001eb;b.hi pool_bounds;hex 0000038b e10302aa;b intern;label rt_arg;load1 argc;hex 1f0001eb;b.hs pool_arg;load1 argv;hex 207860f8;label cstr;hex fe0f1ff8;bl stream_length;hex fe0741f8;label intern;hex 3f0000f1;b.eq pool_zero;hex 02008052 030080d2 e5038052;label pool_hash;hex 04686338 9f000071;b.eq pool_nul;hex 4210051b 63040091 7f0001eb;b.lo pool_hash;hex c5ffbf12 4308c51a 6288051b;addr6 pool_buckets;addr7 pool_rows;" +
        "addr8 pool_bytes;label pool_probe;hex c97862b8 3f010071;b.eq pool_insert;hex ea0c098b 43114029 3f0004eb;b.ne pool_next;hex 6300088b 040080d2;label pool_compare;hex 0a686438 6b686438 5f010b6b;b.ne pool_next;hex 84040091 9f0001eb;b.lo pool_compare;b pool_found;label pool_next;hex 42040011 5f00056b 42309f1a;b pool_probe;label pool_insert;load9 pool_last;hex 29050091 3f4140f1;b.hs pool_full;load3 pool_end;hex 63040091 0408a0d2 840003cb;hex 3f0004eb;b.hs pool_full;" +
        "hex 0a01038b 040080d2;label pool_copy;hex 0b686438 4b692438 84040091;hex 9f0001eb;b.lo pool_copy;hex 5f692438 ea0c098b 43050029;hex 6300018b;store3 pool_end;hex c97822b8;store9 pool_last;label pool_found;hex e00309aa c0035fd6;label pool_zero;hex 000080d2 c0035fd6;label rt_number;hex fe0f1ff8;bl ptr;hex fe0741f8;label io_integer;hex e60300aa;label io_space;hex c1144038 3f800071;b.eq io_space;hex 22240051 5f100071;b.ls io_space;hex e303012a 3fac0071;b.eq io_sign;" +
        "hex 3fb40071;b.ne io_first;label io_sign;hex c1144038;label io_first;hex 000080d2 420180d2;label io_digit;hex 21c00051 3f240071;b.hi invalid_number;hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;hex 000001eb;b.vs invalid_number;hex c1144038 3f000071;b.ne io_digit;hex 7fb40071;b.eq io_done;hex e00300eb;b.vs invalid_number;label io_done;hex c0035fd6;bss decoded;label rt_decode;hex fe0f1ff8;bl ptr;hex fe0741f8;hex e20300aa;addr0 decoded;hex 010080d2;" +
        "label pool_decode;hex 43144038 7f000071;b.eq intern;hex 7f800071;b.lo pool_literal;hex 3f0440f1;b.hs pool_literal;hex 7f700171;b.ne pool_put;hex 43144038 7f700171;b.eq pool_put;hex 7f880071;b.eq pool_put;hex 7fb80171;b.ne pool_cr;hex 43018052;b pool_put;label pool_cr;hex 7fc80171;b.ne pool_tab;hex a3018052;b pool_put;label pool_tab;hex 7fd00171;b.ne pool_escape;hex 23018052;label pool_put;hex 03682138 21040091;b pool_decode;label pool_invalid;lit0 runtime: invalid text\n;" +
        "b panic;label pool_arg;lit0 runtime: buffer bounds\n;b panic;label pool_bounds;lit0 runtime: substring bounds\n;b panic;label pool_nul;lit0 runtime: NUL in text\n;b panic;label pool_full;lit0 runtime: text capacity\n;b panic;label invalid_number;label pool_number;lit0 runtime: integer range or syntax\n;b panic;label pool_literal;lit0 runtime: invalid string literal\n;b panic;label pool_escape;lit0 runtime: invalid escape\n;b panic;bss captured;bss current_capture;" +
        "bss written;bss pending_bytes;label rt_capture;load0 current_capture;hex 1f0000f1;b.ne stream_nested;addr0 captured;store0 current_capture;b io_zero;label rt_matchFile;hex fe0f1ff8;bl ptr;hex fe0741f8;b sys_baseline;label rt_finish;hex fe0f1ff8;bl stream_take;hex fe0741f8;hex e00301aa e10302aa;b intern;label stream_take;load2 current_capture;hex 5f0000f1;b.eq stream_no_capture;hex 5f000039 010080d2;store1 current_capture;addr1 captured;hex 420001cb c0035fd6;label stream_length;hex 010080d2;label stream_count;hex 02686138 5f000071;b.eq stream_counted;hex 21040091;b stream_count;label stream_counted;hex c0035fd6;" :
        section==1 ?
        "label rt_put;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_write;label rt_num;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;b stream_write;label stream;hex fe0f1ff8;bl stream_length;hex fe0741f8;label stream_write;load2 current_capture;hex 5f0000f1;b.eq stream_stdout;addr3 captured;hex 63005091 630002cb 3f0003eb;b.hi stream_capacity;hex 4300018b;store3 current_capture;b stream_copy;label stream_stdout;load3 pending_bytes;hex 6400018b 9f1040f1;b.hi stream_direct;" +
        "store4 pending_bytes;addr2 written;hex 4200038b;label stream_copy;hex 3f0000f1;b.eq io_zero;label stream_more;hex 03144038 43140038 210400f1;b.ne stream_more;b io_zero;label stream_direct;hex fe0f1ff8;hex e007bfa9;bl flush;hex e10bc1a8;hex fe0741f8;b stream_send;label flush;load2 pending_bytes;hex 5f0000f1;b.eq io_zero;addr1 written;hex 000080d2;store0 pending_bytes;label stream_send;hex 200080d2;b sys_write;label rt_quote;hex fe0f1ff8;bl ptr;hex ec0300aa;lit0 \";bl stream;" +
        "label stream_run;hex e0030caa;label stream_scan;hex 81014039 3f800071;b.lo stream_escape;hex 3f880071;b.eq stream_escape;hex 3f700171;b.eq stream_escape;hex 8c050091;b stream_scan;label stream_escape;hex 810100eb;b.eq stream_special;bl stream_write;label stream_special;hex 81154038 3f000071;b.eq stream_close;hex 3f340071;b.ne escape_next_0;lit0 \\r;b stream_escaped;label escape_next_0;hex 3f280071;b.ne escape_next_1;lit0 \\n;b stream_escaped;label escape_next_1;" +
        "hex 3f240071;b.ne escape_next_2;lit0 \\t;b stream_escaped;label escape_next_2;hex 3f880071;b.ne escape_next_3;lit0 \\\";b stream_escaped;label escape_next_3;hex 3f700171;b.ne escape_next_4;lit0 \\\\;b stream_escaped;label escape_next_4;b stream_control;label stream_escaped;hex 410080d2;bl stream_write;b stream_run;label stream_close;hex fe0741f8;lit0 \";b stream;label rt_warn;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_stderr;label rt_warnNum;hex fe0f1ff8;bl stream_decimal;" +
        "hex fe0741f8;b stream_stderr;label stream_message;hex fe0f1ff8;bl stream_length;hex fe0741f8;label stream_stderr;hex e20301aa e10300aa 400080d2;b sys_write;label rt_failAt;hex e10bbfa9 1f0000f1;b.eq stream_detail;hex e00f1ff8;load0 argc;hex 1f0800f1;b.ls stream_input;load0 argv;hex 000840f9;b stream_path;label stream_input;lit0 input;label stream_path;bl stream_message;lit0 :;bl stream_message;hex e00741f8;bl rt_warnNum;lit0 : ;bl stream_message;" +
        "label stream_detail;hex e00340f9;bl rt_warn;lit0  ;bl stream_message;hex e00740f9;bl rt_warn;lit0 \n;label panic;bl stream_message;bl flush;hex 200080d2;b sys_exit;bss source_bytes;label rt_read;hex fe0f1ff8;bl ptr;addr1 source_bytes;hex 0202a0d2 42040091;bl sys_read;hex fe0741f8;hex 1f0044f1;b.hi stream_source;hex e10300aa;addr0 source_bytes;hex 020080d2;label stream_check;hex 5f0001eb;b.eq intern;hex 03686238 7f000071;b.eq stream_source;hex 42040091;b stream_check;" +
        "label stream_nested;lit0 runtime: nested capture\n;b panic;label stream_no_capture;lit0 runtime: no active capture\n;b panic;label stream_capacity;lit0 runtime: capture capacity\n;b panic;label stream_control;lit0 runtime: invalid text character\n;b panic;label stream_source;lit0 runtime: expected text up to 1 MiB without NUL\n;b panic;label length;hex e40300aa 000080d2;label length_more;hex 85686038 bf000071;b.eq length_done;" +
        "hex 00040091 1f0440f1;b.ls length_more;b bad;label length_done;hex c0035fd6;label compare;hex e40300aa;label compare_more;hex 82144038 23144038 400003eb;b.ne compare_done;hex 7f000071;b.ne compare_more;label compare_done;hex c0035fd6;label copy;lit1 ;label join;hex fe0f1ff8;hex e60300aa;bl length;hex e70300aa e00301aa;bl length;hex fe0741f8;hex e400008b 9f0440f1;b.hi bad;hex e40303aa ff0000f1;b.eq join_right;label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;label join_right;hex 25144038 85140038 bf000071;b.ne join_right;hex e00303aa c0035fd6;label span;hex fe0f1ff8;hex e60300aa;bl length;hex fe0741f8;hex 5f0000eb;b.hi bad;hex 420001eb;b.lo bad;hex c600018b e00303aa 5f0000f1;b.eq span_done;label span_more;hex c5144038 65140038 420400f1;b.ne span_more;label span_done;hex 7f000039 c0035fd6;" :
        section==3 ? "hex e10bbfa9 e00f1ff8 080100aa;" :
        (section==4 ? "label boundary;hex e9030091 aa0309cb 4afd45d3 2b0080d2 1f017ff2;b.eq ranges;label outer;hex 7f010aeb;b.hs ranges;hex 2c150b8b 8d0140f9 bf1100f1;b.lo skip;hex a07b6bf8 aefd42d3 0e0c0e8b 0f0080d2;label inner;hex ff010beb;b.hs skip;hex 26150f8b c60040f9 df1000f1;b.lo next;hex c7000daa ff007ff2;b.eq next;hex a17b6ff8 df0101eb;b.ls next;hex c2fc42d3 220c028b 5f0000eb;b.hi fault:update-alias;label next;hex ef050091;b inner;label skip;hex 6b050091;b outer;label ranges;hex 0b0080d2 ec031eaa;label slot;hex 7f010aeb;b.hs done;hex e70741f8 e10bc1a8 a07b6bf8 ff0400f1;b.eq text;hex e7fc42d3 ff0000f1;b.eq test;hex e60300aa;label cell;hex c08440f8;label test;hex 1f0001eb;b.lt fault:argument-range;hex 1f0002eb;b.gt fault:argument-range;hex e70400f1;b.gt cell;b more;label text;bl ptr;hex 3f0440f1;b.hi fault:string-length;hex a07b2bf8;label more;hex 6b050091;b slot;label done;hex 80015fd6;" : "") +
        "label heap_alloc;hex e10300aa 020080d2 080080d2;b heap_begin;label heap_try;hex 280080d2;label heap_begin;hex 0302a0d2 3f0003eb;b.hi heap_refuse;hex 1f0001eb;b.hi heap_refuse;hex e60300aa e70301aa ea0302aa 5f0000f1;b.eq heap_map;hex e9030091;label heap_lookup;hex 3f011deb;b.hs bad;hex 230140f9 5f0103eb;b.eq heap_prior;hex 29810091;b heap_lookup;label heap_prior;hex 2b3141a9 7f0106eb;b.hi heap_refuse;hex 9f0107eb;b.hi heap_refuse;hex e0030aaa;b.eq heap_replace;label heap_map;hex ff0000f1 e1149f9a e10f018b;hex 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs heap_refuse;hex 1f0000f1;b.eq heap_refuse;hex 5f0100f1;b.eq heap_track;" +
        "hex ed0300aa 7f0100f1;b.eq heap_old;label heap_copy;hex 4e8540f8 0e8400f8 6b0500f1;b.ne heap_copy;label heap_old;hex 200540a9;hex 300980d2 011000d4;b.hs bad;hex e0030daa;label heap_replace;hex 3f0100f9;label heap_track;hex ff0000f1 e1149f9a e10f018b;label heap_push;hex e61fbfa9 e007bfa9 c0035fd6;label heap_refuse;hex 1f0100f1;b.eq heap_failed;hex 000080d2 c0035fd6;label heap_failed;lit1 runtime: out of memory\n;hex 400080d2 e20280d2;bl sys_write;b bad;label heap_move;hex 230080d2;b heap_scan;label heap_release;hex 030080d2;label heap_scan;hex e9030091;label heap_find;hex 3f011deb;b.hs heap_absent;hex 2205c2a8 5f0000eb;b.ne heap_find;" +
        "hex 3f011ef8 7f0000f1;b.eq heap_unmap;hex 261d7fa9;b heap_push;label heap_absent;hex 7f0000f1;b.ne bad;b heap_done;label heap_drop;hex ff633deb;b.hs bad;hex e007c2a8 1f0000f1;b.eq heap_done;label heap_unmap;hex 300980d2 011000d4;b.hs bad;label heap_done;hex c0035fd6;label heap_return;hex ea0300aa;label heap_walk;hex ff633deb;b.hs heap_exit;hex e007c2a8 1f0000f1;b.eq heap_walk;hex 300980d2 011000d4;b.hs bad;b heap_walk;label heap_exit;hex e0030aaa bf030891 fd7bc1a8 c0035fd6;label heap_output;hex b52610d1 b57b75f8 0202a0d2 bf0202eb;b.hi bad;hex bf0200f1 a1169f9a e10f018b;hex 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs heap_failed;hex 1f0000f1;b.eq heap_failed;hex 200300f9 150700f9 c0035fd6;label heap_answer;hex f6031baa f7031aaa;hex ff633deb;b.hs heap_done;hex a1035ef8 213042d3 3f2410f1;b.lo heap_done;hex a0835ef8 c0035fd6;label heap_space;hex c2820091 5f0017eb;b.ls heap_done;hex 200080d2 e1031baa c2021bcb f6031baa;b sys_write;");
}
proc armRuntime implements ArmRuntime {
    [section] if (section==0) {
        [armPool,armInteger] return
        armPool() +
        "label cstr;hex fe0f1ff8;bl stream_length;hex fe0741f8;" + // str x30,[sp,#-16]!; ldr x30,[sp],#16

        // Reject embedded NUL before probing the intern table. Hash with
        // unsigned 32-bit arithmetic, then reduce modulo 131071. Keep the
        // source and length in x0/x1 throughout lookup and insertion.
        // cmp x1,#0; mov w2,#0; mov x3,#0; mov w5,#31; ldrb w4,[x0,x3]; cmp w4,#0; madd w2,w2,w5,w4; add x3,x3,#1; cmp x3,x1
        // mov w5,#131071; udiv w3,w2,w5; msub w2,w3,w5,w2
        // ldr w9,[x6,x2,lsl #2]; cmp w9,#0
        // add x10,x7,x9,lsl #3; ldp w3,w4,[x10]; cmp x1,x4; add x3,x3,x8; mov x4,#0
        // ldrb w10,[x0,x4]; ldrb w11,[x3,x4]; cmp w10,w11
        // add x4,x4,#1; cmp x4,x1
        // add w2,w2,#1; cmp w2,w5; csel w2,w2,wzr,lo
        "label intern;hex 3f0000f1;b.eq pool_zero;hex 02008052 030080d2 e5038052;label pool_hash;hex 04686338 9f000071;b.eq pool_nul;hex 4210051b 63040091 7f0001eb;b.lo pool_hash;hex c5ffbf12 4308c51a 6288051b;addr6 pool_buckets;addr7 pool_rows;addr8 pool_bytes;label pool_probe;hex c97862b8 3f010071;b.eq pool_insert;hex ea0c098b 43114029 3f0004eb;b.ne pool_next;hex 6300088b 040080d2;label pool_compare;hex 0a686438 6b686438 5f010b6b;b.ne pool_next;hex 84040091 9f0001eb;b.lo pool_compare;b pool_found;label pool_next;hex 42040011 5f00056b 42309f1a;b pool_probe;" +

        // Reserve a terminating NUL. Publish the handle only after writing the
        // complete span, so a full pool still answers successful lookups.
        // add x9,x9,#1; cmp x9,#65536
        // add x3,x3,#1; mov x4,#4194304; sub x4,x4,x3; cmp x1,x4
        // add x10,x8,x3; mov x4,#0
        // ldrb w11,[x0,x4]; strb w11,[x10,x4]; add x4,x4,#1; cmp x4,x1
        // strb wzr,[x10,x4]; add x10,x7,x9,lsl #3; stp w3,w1,[x10]; add x3,x3,x1; str w9,[x6,x2,lsl #2]
        // mov x0,x9; ret; mov x0,#0; ret; str x30,[sp,#-16]!; ldr x30,[sp],#16
        "label pool_insert;load9 pool_last;hex 29050091 3f4140f1;b.hs pool_full;load3 pool_end;hex 63040091 0408a0d2 840003cb;hex 3f0004eb;b.hs pool_full;hex 0a01038b 040080d2;label pool_copy;hex 0b686438 4b692438 84040091;hex 9f0001eb;b.lo pool_copy;hex 5f692438 ea0c098b 43050029;hex 6300018b;store3 pool_end;hex c97822b8;store9 pool_last;label pool_found;hex e00309aa c0035fd6;label pool_zero;hex 000080d2 c0035fd6;label rt_number;hex fe0f1ff8;bl ptr;hex fe0741f8;" +

        armInteger() +
        // Decode only the five supported escape sequences.
        // str x30,[sp,#-16]!; ldr x30,[sp],#16; mov x2,x0; mov x1,#0
        // ldrb w3,[x2],#1; cmp w3,#0; cmp w3,#32
        // cmp x1,#4096; cmp w3,#92; ldrb w3,[x2],#1; cmp w3,#92; cmp w3,#34; cmp w3,#110; mov w3,#10
        // cmp w3,#114; mov w3,#13; cmp w3,#116
        // mov w3,#9; strb w3,[x0,x1]; add x1,x1,#1
        "bss decoded;label rt_decode;hex fe0f1ff8;bl ptr;hex fe0741f8;hex e20300aa;addr0 decoded;hex 010080d2;label pool_decode;hex 43144038 7f000071;b.eq intern;hex 7f800071;b.lo pool_literal;hex 3f0440f1;b.hs pool_literal;hex 7f700171;b.ne pool_put;hex 43144038 7f700171;b.eq pool_put;hex 7f880071;b.eq pool_put;hex 7fb80171;b.ne pool_cr;hex 43018052;b pool_put;label pool_cr;hex 7fc80171;b.ne pool_tab;hex a3018052;b pool_put;label pool_tab;hex 7fd00171;b.ne pool_escape;hex 23018052;label pool_put;hex 03682138 21040091;b pool_decode;label pool_invalid;lit0 runtime: invalid text\n;b panic;label pool_arg;lit0 runtime: buffer bounds\n;b panic;label pool_bounds;lit0 runtime: substring bounds\n;b panic;label pool_nul;lit0 runtime: NUL in text\n;b panic;" +
        "label pool_full;lit0 runtime: text capacity\n;b panic;label invalid_number;label pool_number;lit0 runtime: integer range or syntax\n;b panic;label pool_literal;lit0 runtime: invalid string literal\n;b panic;label pool_escape;lit0 runtime: invalid escape\n;b panic;" +

        // A nonzero cursor selects capture. Reserve a trailing NUL separately
        // and clear the cursor before exposing a finished span in x1,x2.
        // cmp x0,#0
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // str x30,[sp,#-16]!; ldr x30,[sp],#16; mov x0,x1; mov x1,x2
        // cmp x2,#0
        // strb wzr,[x2]; mov x1,#0; sub x2,x2,x1; ret
        // mov x1,#0; ldrb w2,[x0,x1]; cmp w2,#0; add x1,x1,#1; ret
        "bss captured;bss current_capture;bss written;bss pending_bytes;label rt_capture;load0 current_capture;hex 1f0000f1;b.ne stream_nested;addr0 captured;store0 current_capture;b io_zero;label rt_matchFile;hex fe0f1ff8;bl ptr;hex fe0741f8;b sys_baseline;label rt_finish;hex fe0f1ff8;bl stream_take;hex fe0741f8;hex e00301aa e10302aa;b intern;label stream_take;load2 current_capture;hex 5f0000f1;b.eq stream_no_capture;hex 5f000039 010080d2;store1 current_capture;addr1 captured;hex 420001cb c0035fd6;label stream_length;hex 010080d2;label stream_count;hex 02686138 5f000071;b.eq stream_counted;hex 21040091;b stream_count;label stream_counted;hex c0035fd6;";
    }
    [section] if (section==1) {
        [armEscape,armText,armJoin] return
        // The three writers converge on x0 address, x1 length. Do not clobber
        // x12, which rt_quote uses as the resume pointer across partial writes.
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // str x30,[sp,#-16]!; ldr x30,[sp],#16; str x30,[sp,#-16]!; ldr x30,[sp],#16
        // cmp x2,#0
        // add x3,x3,#4194304; sub x3,x3,x2; cmp x1,x3
        // add x3,x2,x1
        // add x4,x3,x1; cmp x4,#16384
        // add x2,x2,x3; cmp x1,#0
        // ldrb w3,[x0],#1; strb w3,[x2],#1; subs x1,x1,#1
        "label rt_put;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_write;label rt_num;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;b stream_write;label stream;hex fe0f1ff8;bl stream_length;hex fe0741f8;label stream_write;load2 current_capture;hex 5f0000f1;b.eq stream_stdout;addr3 captured;hex 63005091 630002cb 3f0003eb;b.hi stream_capacity;hex 4300018b;store3 current_capture;b stream_copy;label stream_stdout;load3 pending_bytes;hex 6400018b 9f1040f1;b.hi stream_direct;store4 pending_bytes;addr2 written;hex 4200038b;label stream_copy;hex 3f0000f1;b.eq io_zero;label stream_more;hex 03144038 43140038 210400f1;b.ne stream_more;b io_zero;" +

        // Flush a buffered prefix before a write that will not fit.
        // str x30,[sp,#-16]!; stp x0,x1,[sp,#-16]!; ldp x1,x2,[sp],#16; ldr x30,[sp],#16; cmp x2,#0
        // mov x0,#0; mov x0,#1
        "label stream_direct;hex fe0f1ff8;hex e007bfa9;bl flush;hex e10bc1a8;hex fe0741f8;b stream_send;label flush;load2 pending_bytes;hex 5f0000f1;b.eq io_zero;addr1 written;hex 000080d2;store0 pending_bytes;label stream_send;hex 200080d2;b sys_write;" +

        // Copy ordinary runs whole. An escaped byte contributes two characters.
        // str x30,[sp,#-16]!; mov x12,x0
        // mov x0,x12; ldrb w1,[x12]; cmp w1,#32
        // cmp w1,#34; cmp w1,#92; add x12,x12,#1; subs x1,x12,x0
        "label rt_quote;hex fe0f1ff8;bl ptr;hex ec0300aa;lit0 \";bl stream;label stream_run;hex e0030caa;label stream_scan;hex 81014039 3f800071;b.lo stream_escape;hex 3f880071;b.eq stream_escape;hex 3f700171;b.eq stream_escape;hex 8c050091;b stream_scan;label stream_escape;hex 810100eb;b.eq stream_special;bl stream_write;" +

        armEscape() +
        // Diagnostics bypass capture. Panic flushes preceding stdout before exit.
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // str x30,[sp,#-16]!; ldr x30,[sp],#16
        // mov x2,x1; mov x1,x0; mov x0,#2; stp x1,x2,[sp,#-16]!; cmp x0,#0
        // str x0,[sp,#-16]!; cmp x0,#2; ldr x0,[x0,#16]
        // ldr x0,[sp],#16
        // ldr x0,[sp]; ldr x0,[sp,#8]; mov x0,#1
        "label rt_warn;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_stderr;label rt_warnNum;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;b stream_stderr;label stream_message;hex fe0f1ff8;bl stream_length;hex fe0741f8;label stream_stderr;hex e20301aa e10300aa 400080d2;b sys_write;label rt_failAt;hex e10bbfa9 1f0000f1;b.eq stream_detail;hex e00f1ff8;load0 argc;hex 1f0800f1;b.ls stream_input;load0 argv;hex 000840f9;b stream_path;label stream_input;lit0 input;label stream_path;bl stream_message;lit0 :;bl stream_message;hex e00741f8;bl rt_warnNum;lit0 : ;bl stream_message;label stream_detail;hex e00340f9;bl rt_warn;lit0  ;bl stream_message;hex e00740f9;bl rt_warn;lit0 \n;label panic;bl stream_message;bl flush;hex 200080d2;b sys_exit;" +

        // Read one byte beyond the input limit, rejecting a truncated source
        // or embedded NUL before interning the bytes.
        "bss source_bytes;" +

        // str x30,[sp,#-16]!; mov x2,#1048576; add x2,x2,#1
        // ldr x30,[sp],#16; cmp x0,#1048576; mov x1,x0; mov x2,#0
        // cmp x2,x1; ldrb w3,[x0,x2]; cmp w3,#0; add x2,x2,#1
        "label rt_read;hex fe0f1ff8;bl ptr;addr1 source_bytes;hex 0202a0d2 42040091;bl sys_read;hex fe0741f8;hex 1f0044f1;b.hi stream_source;hex e10300aa;addr0 source_bytes;hex 020080d2;label stream_check;hex 5f0001eb;b.eq intern;hex 03686238 7f000071;b.eq stream_source;hex 42040091;b stream_check;label stream_nested;lit0 runtime: nested capture\n;b panic;label stream_no_capture;lit0 runtime: no active capture\n;b panic;label stream_capacity;lit0 runtime: capture capacity\n;b panic;label stream_control;lit0 runtime: invalid text character\n;b panic;label stream_source;lit0 runtime: expected text up to 1 MiB without NUL\n;b panic;" +

        armText()+armJoin();
    }
    [section] if (section==3) { [armRecord] return armRecord(); }
    [section,armGuards] return
        (section==4 ? armGuards() : "") +
        // X0 length, X1 capacity, X2 prior owner or zero. Only heap_try may return null.
        "label heap_alloc;hex e10300aa 020080d2 080080d2;b heap_begin;label heap_try;hex 280080d2;" +
        // Unsigned length <= capacity <= 2^20. X6 and X7 survive Darwin mmap and munmap.
        "label heap_begin;hex 0302a0d2 3f0003eb;b.hi heap_refuse;hex 1f0001eb;b.hi heap_refuse;hex e60300aa e70301aa ea0302aa 5f0000f1;b.eq heap_map;" +
        // Find the live source record in this frame, never in a caller.
        "hex e9030091;label heap_lookup;hex 3f011deb;b.hs bad;hex 230140f9 5f0103eb;b.eq heap_prior;hex 29810091;b heap_lookup;" +
        // Neither visible length nor capacity may shrink. Equal capacity reuses the mapping.
        "label heap_prior;hex 2b3141a9 7f0106eb;b.hi heap_refuse;hex 9f0107eb;b.hi heap_refuse;hex e0030aaa;b.eq heap_replace;" +
        // Allocate max(capacity,1) cells. Keep the original live until the new allocation succeeds.
        "label heap_map;hex ff0000f1 e1149f9a e10f018b;hex 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs heap_refuse;hex 1f0000f1;b.eq heap_refuse;hex 5f0100f1;b.eq heap_track;" +
        // Copy only the visible prefix. The remaining pages are already zero.
        "hex ed0300aa 7f0100f1;b.eq heap_old;label heap_copy;hex 4e8540f8 0e8400f8 6b0500f1;b.ne heap_copy;" +
        // Unmap the old storage on growth only. Retire its record on either successful path.
        "label heap_old;hex 200540a9;hex 300980d2 011000d4;b.hs bad;hex e0030daa;label heap_replace;hex 3f0100f9;" +
        // One record per live declaration: base, mapped bytes, visible count and capacity.
        "label heap_track;hex ff0000f1 e1149f9a e10f018b;label heap_push;hex e61fbfa9 e007bfa9 c0035fd6;" +
        // A fallible request leaves SP and every old record unchanged on failure.
        "label heap_refuse;hex 1f0100f1;b.eq heap_failed;hex 000080d2 c0035fd6;label heap_failed;lit1 runtime: out of memory\n;hex 400080d2 e20280d2;bl sys_write;b bad;" +
        // X3 distinguishes a move from release. Advance by one complete record per test.
        "label heap_move;hex 230080d2;b heap_scan;label heap_release;hex 030080d2;label heap_scan;hex e9030091;label heap_find;hex 3f011deb;b.hs heap_absent;hex 2205c2a8 5f0000eb;b.ne heap_find;" +
        // A move preserves capacity and visible length. A frame array needs no unmap.
        "hex 3f011ef8 7f0000f1;b.eq heap_unmap;hex 261d7fa9;b heap_push;label heap_absent;hex 7f0000f1;b.ne bad;b heap_done;" +
        // Lexical exit always pops one record, including cleared ones.
        "label heap_drop;hex ff633deb;b.hs bad;hex e007c2a8 1f0000f1;b.eq heap_done;label heap_unmap;hex 300980d2 011000d4;b.hs bad;label heap_done;hex c0035fd6;" +
        // Keep the checked return value in X10 while unwinding up to FP.
        "label heap_return;hex ea0300aa;label heap_walk;hex ff633deb;b.hs heap_exit;hex e007c2a8 1f0000f1;b.eq heap_walk;hex 300980d2 011000d4;b.hs bad;b heap_walk;label heap_exit;hex e0030aaa bf030891 fd7bc1a8 c0035fd6;" +
        // The command owns its zeroed output until process exit. It consumes no argument.
        "label heap_output;hex b52610d1 b57b75f8 0202a0d2 bf0202eb;b.hi bad;hex bf0200f1 a1169f9a e10f018b;hex 000080d2 620080d2 430082d2 04008092 050080d2 b01880d2 011000d4;b.hs heap_failed;hex 1f0000f1;b.eq heap_failed;hex 200300f9 150700f9 c0035fd6;" +
        // Only the last descriptor can be an owner. Print its saved length, never a pointer.
        "label heap_answer;hex f6031baa f7031aaa;hex ff633deb;b.hs heap_done;hex a1035ef8 213042d3 3f2410f1;b.lo heap_done;hex a0835ef8 c0035fd6;" +
        // Reserve 32 bytes for the next space and decimal cell. Flush only at a cell boundary.
        "label heap_space;hex c2820091 5f0017eb;b.ls heap_done;hex 200080d2 e1031baa c2021bcb f6031baa;b sys_write;";
}

// B.cond uses native AArch64 condition codes. The assembler reserves
// kinds 14 and 15 for the unconditional branches B and BL. A mnemonic
// ending in @ refers to a self-compiler buffer. Add 384 to its kind.
intent ArmBranch(key:string) -> -2..480 {
    uses [];
    ensures result == (key=="b.vs" ? 6 : key=="b.lo" ? 3 : key=="b.hs" ? 2 :
        key=="b.eq" ? 0 : key=="b.ne" ? 1 : key=="b.ls" ? 9 :
        key=="b.hi" ? 8 : key=="b.pl" ? 5 : key=="b.lt" ? 11 : key=="b.gt" ? 12 :
        key=="b" ? 14 :
        key=="bl" ? 15 : key=="label" ? -1 :
        key=="addr1@" ? 417 : key=="addr10@" ? 426 : key=="load0@" ? 448 :
        key=="load1@" ? 449 : key=="load3@" ? 451 : key=="store0@" ? 480 : -2);
}
fn armBranch implements ArmBranch {
    return [key] = key=="b.vs" ? 6 : key=="b.lo" ? 3 : key=="b.hs" ? 2 :
        key=="b.eq" ? 0 : key=="b.ne" ? 1 : key=="b.ls" ? 9 :
        key=="b.hi" ? 8 : key=="b.pl" ? 5 : key=="b.lt" ? 11 : key=="b.gt" ? 12 :
        key=="b" ? 14 :
        key=="bl" ? 15 : key=="label" ? -1 :
        key=="addr1@" ? 417 : key=="addr10@" ? 426 : key=="load0@" ? 448 :
        key=="load1@" ? 449 : key=="load3@" ? 451 : key=="store0@" ? 480 : -2;
}

// Add 128 for a literal or 256 for an anonymous scratch allocation.
// The low seven bits identify the native relocation kind.
intent ArmMemory(key:string) -> -2..291 {
    uses [];
    ensures result == (key=="addr0" ? 32 :
        key=="addr1" ? 33 : key=="addr2" ? 34 :
        key=="addr3" ? 35 : key=="addr4" ? 36 : key=="addr5" ? 37 :
        key=="addr6" ? 38 : key=="addr7" ? 39 : key=="addr8" ? 40 :
        key=="addr12" ? 44 : key=="load0" ? 64 : key=="load1" ? 65 :
        key=="load2" ? 66 : key=="load3" ? 67 : key=="load4" ? 68 :
        key=="load9" ? 73 : key=="store0" ? 96 : key=="store1" ? 97 :
        key=="store3" ? 99 : key=="store4" ? 100 : key=="store9" ? 105 :
        key=="addr10" ? 42 :
        key=="lit0" ? 160 : key=="lit1" ? 161 : key=="bss0" ? 288 : key=="bss1" ? 289 : key=="bss3" ? 291 : -2);
}
fn armMemory implements ArmMemory {
    return [key] = key=="addr0" ? 32 :
        key=="addr1" ? 33 : key=="addr2" ? 34 :
        key=="addr3" ? 35 : key=="addr4" ? 36 : key=="addr5" ? 37 :
        key=="addr6" ? 38 : key=="addr7" ? 39 : key=="addr8" ? 40 :
        key=="addr12" ? 44 : key=="load0" ? 64 : key=="load1" ? 65 :
        key=="load2" ? 66 : key=="load3" ? 67 : key=="load4" ? 68 :
        key=="load9" ? 73 : key=="store0" ? 96 : key=="store1" ? 97 :
        key=="store3" ? 99 : key=="store4" ? 100 : key=="store9" ? 105 :
        key=="addr10" ? 42 :
        key=="lit0" ? 160 : key=="lit1" ? 161 : key=="bss0" ? 288 : key=="bss1" ? 289 : key=="bss3" ? 291 : -2;
}

// The assembler uses a negative byte count to define a BSS region.
// -2 rejects unknown names at the checked definition boundary.
intent ArmStorage(key:string) -> -4194305..-2 {
    uses [];
    ensures result == (key=="digits" ? -24 : key=="file_block" || key=="decoded" ? -4096 :
        key=="pool_bytes" ? -4194304 : key=="pool_rows" ? -524288 : key=="pool_buckets" ? -524284 :
        key=="captured" ? -4194305 : key=="written" ? -16384 : key=="source_bytes" ? -1048577 :
        key=="io_views" ? -8*1024 : key=="io_buffer" ? -4096-21*1024-1 :
        key=="proof_state" ? -32 : key=="proof_path" ? -4097 :
        key=="pool_last" || key=="pool_end" || key=="current_capture" || key=="pending_bytes" ||
        key=="finishing" || key=="published_bytes" || key=="wipe_start" ||
        key=="argc" || key=="argv" || key=="depth" ? -8 : -2);
}
fn armStorage implements ArmStorage {
    return [key] = key=="digits" ? -24 : key=="file_block" || key=="decoded" ? -4096 :
        key=="pool_bytes" ? -4194304 : key=="pool_rows" ? -524288 : key=="pool_buckets" ? -524284 :
        key=="captured" ? -4194305 : key=="written" ? -16384 : key=="source_bytes" ? -1048577 :
        key=="io_views" ? -8192 : key=="io_buffer" ? -25601 :
        key=="proof_state" ? -32 : key=="proof_path" ? -4097 :
        key=="pool_last" || key=="pool_end" || key=="current_capture" || key=="pending_bytes" ||
        key=="finishing" || key=="published_bytes" || key=="wipe_start" ||
        key=="argc" || key=="argv" || key=="depth" ? -8 : -2;
}

// Check the boundary between two records or between a mnemonic and
// its operand. Literal operands may be empty or start with a space.
intent ArmField(code:string,start:0..4095,end:0..4095,delimiter:32..59) -> string {
    uses [];
    requires start<=end && end<#code &&
        (delimiter==32 ? start<end && code[end:end+1]==" " && (start==0 || code[start-1]==59) :
            delimiter==59 && code[end:end+1]==";" && start>0 && code[start-1]==32);
    ensures result == code[start:end];
}
fn armField implements ArmField {
    return [code,start,end] = code[start:end];
}

// X3 receives a private checked string. X0 and X1 receive the two
// proof banks. Never accept an arbitrary size from a template.
intent ArmScratch(key:string,sizeText:string) -> -4210688..-4097 {
    uses [];
    requires key=="bss3" ? sizeText=="4097" :
        (key=="bss0" || key=="bss1") && sizeText=="4210688";
    ensures result == (key=="bss3" ? -4097 : -4194304-2048*8);
}
fn armScratch implements ArmScratch {
    return [key] = key=="bss3" ? -4097 : -4210688;
}

// A single forward scan streams each compiler template to the assembler.
// Handles are 0..65535. Adding 65536 requests just one lit0 instruction.
// Pass the literal handle separately so spaces, semicolons and empty
// strings are never parsed as assembly or interpolated into a template.
// Resolve labels in the usual table, so the same template can be emitted
// before or after the one MiB boundary.
unverified proc mStream(request) uses [len,byte,armField,armScratch,mPatch,armOctet,armHexNext,armBranch,armMemory,macLiteral,mLiteral,mValues,mSymbols,mDataBytes,mNext,armStorage,bufIndex] {
    [request] var code = request>=65536 ? "lit0 ;" : request;
    [] var i = 0;
    [i,len,code] while (i<len(code)) {
        [i] var start = i;
        [i,byte,code] while (byte(code,i)>32) { [i] i = i+1; }
        [armField,code,start,i] var key = armField(code,start,i,32);
        [i] start = i+1;
        [i,byte,code] while (byte(code,i) && byte(code,i)!=59) { [i] i = i+1; }
        [armField,code,start,i,request] var operand = request>=65536 ? request-65536 : armField(code,start,i,59);
        [i] i = i+1;
        [key] if (key=="hex") {
            [] var j = 0;
            [j,len,operand] while (j<=len(operand)) {
                [mPatch,armOctet,byte,operand,j] mPatch(armOctet(byte(operand,j),byte(operand,j+1)),127);
                [j,armHexNext,operand] j = armHexNext(operand,j);
            }
        } else {
            [key] if (key=="bss") {
                [operand,mPatch,armStorage] mPatch(operand,armStorage(operand));
            } else {
                // The tables have disjoint keys and both return -2 for a miss.
                // Cancel the unused table's -2. Two misses leave -2, rejected
                // by MacDefine before a label or storage can be allocated.
                [armBranch,armMemory,key] var kind = armBranch(key)+armMemory(key)+2;
                [kind] if (kind>=384) {
                    [bufIndex,operand] operand = 71000+bufIndex[operand];
                } else {
                    [kind] if (kind>=256) {
                        [mNext,mPatch,armScratch,key,operand] operand = mPatch(mNext[0],armScratch(key,operand));
                    } else {
                        [kind] if (kind>=128) {
                            // Test the cache before slicing either table at its
                            // cursor. A hit remains valid at full capacity.
                            [mLiteral,operand] if (!mLiteral[operand]) {
                                [macLiteral,mDataBytes,mSymbols,mNext,mLiteral,operand,mValues,len]
                                    macLiteral(mDataBytes,mSymbols[mNext[0],1],mLiteral[operand,1],
                                        mValues[mDataBytes[1],1],mNext,operand,len(operand));
                            }
                            [mLiteral,operand] operand = mLiteral[operand];
                        }
                    }
                }
                [mPatch,operand,kind] mPatch(operand,kind%128);
            }
        }
    }
    [] return 0;
}

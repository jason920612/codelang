// Only --self has this private two-generation cache. Each bank contains
// 2048 row pointers and 4 MiB of records (length, value[16], key).
// The four state words are previous bank, new bank, cursor and pending row.
intent ArmProofGet() -> string {
    uses [];
    ensures result ==
        "bss proof_state;addr8 proof_state;bss0 4210688;hex 000100f9;bss1 4210688;b proof_begin;" +
        "label proof_open;hex 200080d2 c0035fd6;label proof_get;hex fe0f1ff8;bl stream_take;hex fe0741f8;" +
        "hex 000400d1 1f0400f1;b.hi bad;load3 @currentFn;hex 630400d1 7ffc0ff1;b.hi bad;hex 6028008b;addr8 proof_state;" +
        "hex 1f0d00f9 069d40a9 e4600091 8400028b;hex c5105091 9f0005eb;b.hi io_zero;" +
        "hex 041d01a9 c77820f8 e20000f9 ff200039;hex e7600091 030080d2 5f0000f1;b.eq proof_lookup;" +
        "label proof_copy;hex 24686338 e4682338 63040091 7f0002eb;b.lo proof_copy;";
}
fn armProofGet implements ArmProofGet {
    return [] =
        "bss proof_state;addr8 proof_state;bss0 4210688;hex 000100f9;bss1 4210688;b proof_begin;" + // str x0,[x8]

        "label proof_open;hex 200080d2 c0035fd6;" + // mov x0,#1; ret

        // Convert (kind, currentFn) to a row. The captured interface key
        // includes the name. Body hits still require a matching interface.
        "label proof_get;hex fe0f1ff8;bl stream_take;" + // str x30,[sp,#-16]!
        "hex fe0741f8;hex 000400d1 1f0400f1;b.hi bad;" + // ldr x30,[sp],#16; sub x0,x0,#1; cmp x0,#1
        "load3 @currentFn;hex 630400d1 7ffc0ff1;b.hi bad;" + // sub x3,x3,#1; cmp x3,#1023
        "hex 6028008b;" + // add x0,x3,x0,lsl #10

        // Reserve the record in the current bank. Treat a full bank as a
        // miss and discard its paired put. No text handles cross rounds.
        // str xzr,[x8,#24]; ldp x6,x7,[x8,#8]; add x4,x7,#24; add x4,x4,x2; add x5,x6,#4210688; cmp x4,x5
        "addr8 proof_state;hex 1f0d00f9 069d40a9 e4600091 8400028b;hex c5105091 9f0005eb;" +
        "b.hi io_zero;" +
        // stp x4,x7,[x8,#16]; str x7,[x6,x0,lsl #3]; str x2,[x7]; strb wzr,[x7,#8]
        "hex 041d01a9 c77820f8 e20000f9 ff200039;" +
        "hex e7600091 030080d2 5f0000f1;b.eq proof_lookup;" + // add x7,x7,#24; mov x3,#0; cmp x2,#0
        // ldrb w4,[x1,x3]; strb w4,[x7,x3]; add x3,x3,#1; cmp x3,x2
        "label proof_copy;hex 24686338 e4682338 63040091 7f0002eb;b.lo proof_copy;";
}

intent ArmProofLookup() -> string {
    uses [];
    ensures result ==
        "label proof_lookup;hex 060140f9 c67860f8 df0000f1;b.eq io_zero;hex c40040f9 9f0002eb;b.ne io_zero;" +
        "hex c0200091 c6600091 5f0000f1;b.eq cstr;label proof_compare;hex 24144038 c5144038 9f00056b;b.ne io_zero;" +
        "hex 420400f1;b.ne proof_compare;b cstr;label proof_put;addr8 proof_state;hex 070d40f9 ff0000f1;b.eq io_zero;" +
        "hex e00303aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 3f3c00f1;b.hi bad;hex e7200091;" +
        "label proof_value;hex 02144038 e2140038 5f000071;b.ne proof_value;b io_zero;" +
        "label proof_rotate;addr8 proof_state;hex 010140a9 000100f9;label proof_begin;hex 010500f9 020081d2;" +
        "label proof_clear;hex 3f8400f8 420400f1;b.ne proof_clear;hex 017d01a9;";
}
fn armProofLookup implements ArmProofLookup {
    return [] =
        // Only compare with the corresponding record in the completed bank.
        // ldr x6,[x8]; ldr x6,[x6,x0,lsl #3]; cmp x6,#0
        "label proof_lookup;hex 060140f9 c67860f8 df0000f1;b.eq io_zero;" +
        "hex c40040f9 9f0002eb;b.ne io_zero;" + // ldr x4,[x6]; cmp x4,x2
        "hex c0200091 c6600091 5f0000f1;b.eq cstr;" + // add x0,x6,#8; add x6,x6,#24; cmp x2,#0
        "label proof_compare;hex 24144038 c5144038 9f00056b;b.ne io_zero;" + // ldrb w4,[x1],#1; ldrb w5,[x6],#1; cmp w4,w5
        "hex 420400f1;b.ne proof_compare;" + // subs x2,x2,#1
        "b cstr;" +

        // The fourth argument is the value handle. Copy the NUL as well.
        "label proof_put;addr8 proof_state;hex 070d40f9 ff0000f1;b.eq io_zero;" + // ldr x7,[x8,#24]; cmp x7,#0
        "hex e00303aa;hex fe0f1ff8;bl ptr;" + // mov x0,x3; str x30,[sp,#-16]!
        "hex fe0741f8;hex 3f3c00f1;b.hi bad;" + // ldr x30,[sp],#16; cmp x1,#15
        "hex e7200091;" + // add x7,x7,#8
        // ldrb w2,[x0],#1; strb w2,[x7],#1; cmp w2,#0
        "label proof_value;hex 02144038 e2140038 5f000071;b.ne proof_value;" +
        "b io_zero;" +

        // Recycle the older bank only after verification and output succeed.
        "label proof_rotate;addr8 proof_state;hex 010140a9 000100f9;" + // ldp x1,x0,[x8]; str x0,[x8]
        "label proof_begin;hex 010500f9 020081d2;" + // str x1,[x8,#8]; mov x2,#2048
        "label proof_clear;hex 3f8400f8 420400f1;b.ne proof_clear;" + // str xzr,[x1],#8; subs x2,x2,#1
        "hex 017d01a9;"; // stp x1,xzr,[x8,#16]
}

// Run immediately, then accept one request per complete LF or CRLF line.
intent ArmRequest() -> string {
    uses [];
    ensures result ==
        "bss proof_path;b proof_round;label proof_wait;bl flush;lit0 incremental verified=;bl stream_message;" +
        "load0 @pureCount;load1 @proofHits;hex 000001cb;bl rt_warnNum;lit0  proof_hits=;bl stream_message;" +
        "load0 @proofHits;bl rt_warnNum;lit0  bytes=;bl stream_message;load0 published_bytes;bl rt_warnNum;lit0 \n;" +
        "bl stream_message;addr8 proof_path;hex e90308aa 0a054091 0b0080d2;" +
        "label proof_read;hex 000080d2 e10309aa 220080d2 700080d2;hex 011000d4;b.lo proof_bytes;hex 1f1000f1;" +
        "b.eq proof_read;b proof_input_error;label proof_bytes;hex 1f0000f1;b.eq proof_eof;hex 23014039 7f280071;" +
        "b.eq proof_line;hex 7f0100f1;b.ne proof_input;hex 7f340071;b.eq proof_cr;hex 7f000071;b.eq proof_input;" +
        "hex 3f010aeb;b.hs proof_input;hex 29050091;b proof_read;";
}
fn armRequest implements ArmRequest {
    return [] =
        "bss proof_path;b proof_round;" +
        "label proof_wait;bl flush;" +
        "lit0 incremental verified=;bl stream_message;" +
        "load0 @pureCount;load1 @proofHits;hex 000001cb;bl rt_warnNum;" + // sub x0,x0,x1
        "lit0  proof_hits=;bl stream_message;" +
        "load0 @proofHits;bl rt_warnNum;" +
        "lit0  bytes=;bl stream_message;" +
        "load0 published_bytes;bl rt_warnNum;" +
        "lit0 \n;bl stream_message;" +

        // Read a single byte, retrying EINTR. The last byte of the buffer
        // is reserved for the terminator even for a 4096-byte path.
        "addr8 proof_path;hex e90308aa 0a054091 0b0080d2;" + // mov x9,x8; add x10,x8,#4096; mov x11,#0
        // mov x0,#0; mov x1,x9; mov x2,#1; mov x16,#3; svc #0x80
        "label proof_read;hex 000080d2 e10309aa 220080d2 700080d2;hex 011000d4;b.lo proof_bytes;" +
        "hex 1f1000f1;b.eq proof_read;" + // cmp x0,#4
        "b proof_input_error;" +
        "label proof_bytes;hex 1f0000f1;b.eq proof_eof;" + // cmp x0,#0
        "hex 23014039 7f280071;b.eq proof_line;" + // ldrb w3,[x9]; cmp w3,#10
        "hex 7f0100f1;b.ne proof_input;" + // cmp x11,#0
        "hex 7f340071;b.eq proof_cr;" + // cmp w3,#13
        "hex 7f000071;b.eq proof_input;" + // cmp w3,#0
        "hex 3f010aeb;b.hs proof_input;" + // cmp x9,x10
        "hex 29050091;b proof_read;"; // add x9,x9,#1
}

intent ArmRestart() -> string {
    uses [];
    ensures result ==
        "label proof_cr;hex 2b0080d2;b proof_read;label proof_eof;hex 3f0108eb;b.ne proof_input;hex 7f0100f1;" +
        "b.ne proof_input;b sys_exit;label proof_input_error;lit0 cannot read incremental requests\n;b panic;" +
        "label proof_input;lit0 expected a complete incremental request line (up to 4096 bytes)\n;b panic;" +
        "label proof_line;hex 3f010039;addr0 wipe_start;addr1 wipe_end;label proof_wipe;hex 1f8400f8 1f0001eb;" +
        "b.lo proof_wipe;hex e00308aa;bl cstr;store0 @mNextOutput;b proof_rotate;" +
        "label proof_round;bss wipe_start;";
}
fn armRestart implements ArmRestart {
    return [] =
        "label proof_cr;hex 2b0080d2;b proof_read;" + // mov x11,#1
        "label proof_eof;hex 3f0108eb;b.ne proof_input;" + // cmp x9,x8
        "hex 7f0100f1;b.ne proof_input;" + // cmp x11,#0
        "b sys_exit;" +
        "label proof_input_error;lit0 cannot read incremental requests\n;b panic;" +
        "label proof_input;lit0 expected a complete incremental request line (up to 4096 bytes)\n;" +
        "b panic;" +

        // argv, proof_path and the cache banks precede wipe_start. Reset the
        // remaining aligned BSS, including literal handles, before interning.
        "label proof_line;hex 3f010039;addr0 wipe_start;addr1 wipe_end;" + // strb wzr,[x9]
        "label proof_wipe;hex 1f8400f8 1f0001eb;b.lo proof_wipe;" + // str xzr,[x0],#8; cmp x0,x1
        "hex e00308aa;bl cstr;" + // mov x0,x8
        "store0 @mNextOutput;b proof_rotate;" +
        "label proof_round;bss wipe_start;";
}

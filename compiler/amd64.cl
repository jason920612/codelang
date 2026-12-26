// Register codes 0..15 split into one extension bit and three low bits.
// The first byte occupies the most significant position in each result.

// REX.W has R=src[3] and B=dst[3]. ModR/M uses mod=11, reg=src, r/m=dst.
intent PairBytes(dst: 0..15, src: 0..15) -> 18624..19967 {
    uses [];
    ensures result == (72 + 4 * (src / 8) + dst / 8) * 256
                    + (192 + (src % 8) * 8 + dst % 8);
}
fn pairBytes implements PairBytes {
    let rex [src,dst] = 72 + 4 * (src / 8) + dst / 8;
    let modrm [src,dst] = 192 + 8 * (src % 8) + dst % 8;
    return [rex,modrm] = rex * 256 + modrm;
}

// RIP-relative REX and ModR/M, MOV immediate REX and ModR/M,
// MOV imm64 opcode, PUSH and POP. The stack prefix is separate.
intent RegBytes<i64>(reg: 0..15) -> 20272008352256088..21459485323122527 {
    uses [];
    ensures result == ((((72 + 4 * (reg / 8)) * 256 + 5 + 8 * (reg % 8)) * 65536
                      + ((72 + reg / 8) * 256 + 192 + reg % 8)) * 256
                      + 184 + reg % 8) * 65536
                      + ((80 + reg % 8) * 256 + 88 + reg % 8);
}
fn regBytes implements RegBytes {
    let fieldHigh [reg] = reg / 8;
    let fieldLow [reg] = reg % 8;
    let rip [fieldHigh,fieldLow] = (72 + 4 * fieldHigh) * 256 + 5 + 8 * fieldLow;
    let mov [fieldHigh,fieldLow] = (72 + fieldHigh) * 256 + 192 + fieldLow;
    let stack [fieldLow] = (80 + fieldLow) * 256 + 88 + fieldLow;
    return [rip,mov,fieldLow,stack] = ((rip * 65536 + mov) * 256 + 184 + fieldLow) * 65536 + stack;
}

// Second opcode bytes after 0F for Jcc and SETcc.
intent ConditionBytes(cc: 0..15) -> 32912..36767 {
    uses [];
    ensures result == (128 + cc) * 256 + (144 + cc);
}
fn conditionBytes implements ConditionBytes {
    return [cc] = 32912 + 257 * cc;
}

// Register PUSH/POP have implicit 64-bit operands. Only REX.B is needed.
intent StackPrefix(reg: 0..15) -> 0..65 {
    uses [];
    ensures result == (reg < 8 ? 0 : 65);
}
fn stackPrefix implements StackPrefix {
    return [reg] = reg >= 8 ? 65 : 0;
}

// IEEE 754 binary32 in an unsigned word. These functions convert the
// representation. toF32 and truncI64 convert numeric values instead.
intent Encode<i64>(x:f32) -> u32 {
    uses [];
    ensures result==f32Bits(x);
}
fn encode implements Encode { return [x] = f32Bits(x); }

// Negative zero is a finite encoding, but the language stores one zero.
// Reject it here when the original word must round-trip byte for byte.
intent Canonical<i64>(word:u32) -> 0..1 {
    uses [];
    ensures result==(word<=2139095039 || word>2147483648 && word<=4286578687 ? 1 : 0);
}
fn canonical implements Canonical {
    return [word] = word<=2139095039 || word>2147483648 && word<=4286578687 ? 1 : 0;
}

intent Decode<i64>(word:u32) -> f32 {
    uses [];
    requires word<=2139095039 || word>=2147483648 && word<=4286578687;
    ensures result==fromBitsF32(word);
}
fn decode implements Decode { return [word] = fromBitsF32(word); }

intent RoundFloat<i64>(x:f32) -> f32 {
    uses [];
    ensures result==x;
}
fn roundFloat implements RoundFloat {
    return [x] = fromBitsF32(f32Bits(x));
}

intent RoundWord<i64>(word:u32) -> u32 {
    uses [];
    requires word<=2139095039 || word>2147483648 && word<=4286578687;
    ensures result==word;
}
fn roundWord implements RoundWord {
    return [word] = f32Bits(fromBitsF32(word));
}

intent Little16<i64>(bytes[2]:u8) -> u16 {
    uses [];
    ensures result==bytes[0]+256*bytes[1];
}
fn little16 implements Little16 {
    return [bytes] = bytes[0]+256*bytes[1];
}

// Exact byte views. LE puts the least significant byte first.
// Floating point loads reject non-finite encodings and negative zero
// to ensure that a successful load can reproduce the original bytes.
// The destination keeps its old value on failure.

intent LoadU16LE<i64>(bytes[2]:u8) -> u16 {
    uses [];
    ensures result==bytes[0]+bytes[1]*256;
}
fn loadU16LE implements LoadU16LE {
    return [bytes] = bytes[0]+bytes[1]*256;
}

intent StoreU16LE<i64>(value:u16,bytes[2]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=value%256;
    updates bytes[1]=value/256%256;
    ensures result==0;
}
proc storeU16LE implements StoreU16LE {
    [bytes,value] bytes[0]=value%256;
    [bytes,value] bytes[1]=value/256%256;
    [] return 0;
}

intent LoadU16BE<i64>(bytes[2]:u8) -> u16 {
    uses [];
    ensures result==bytes[0]*256+bytes[1];
}
fn loadU16BE implements LoadU16BE {
    return [bytes] = bytes[0]*256+bytes[1];
}

intent StoreU16BE<i64>(value:u16,bytes[2]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=value/256%256;
    updates bytes[1]=value%256;
    ensures result==0;
}
proc storeU16BE implements StoreU16BE {
    [bytes,value] bytes[0]=value/256%256;
    [bytes,value] bytes[1]=value%256;
    [] return 0;
}

intent LoadU32LE<i64>(bytes[4]:u8) -> u32 {
    uses [];
    ensures result==bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216;
}
fn loadU32LE implements LoadU32LE {
    return [bytes] = bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216;
}

intent StoreU32LE<i64>(value:u32,bytes[4]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=value%256;
    updates bytes[1]=value/256%256;
    updates bytes[2]=value/65536%256;
    updates bytes[3]=value/16777216%256;
    ensures result==0;
}
proc storeU32LE implements StoreU32LE {
    [bytes,value] bytes[0]=value%256;
    [bytes,value] bytes[1]=value/256%256;
    [bytes,value] bytes[2]=value/65536%256;
    [bytes,value] bytes[3]=value/16777216%256;
    [] return 0;
}

intent LoadU32BE<i64>(bytes[4]:u8) -> u32 {
    uses [];
    ensures result==bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3];
}
fn loadU32BE implements LoadU32BE {
    return [bytes] = bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3];
}

intent StoreU32BE<i64>(value:u32,bytes[4]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=value/16777216%256;
    updates bytes[1]=value/65536%256;
    updates bytes[2]=value/256%256;
    updates bytes[3]=value%256;
    ensures result==0;
}
proc storeU32BE implements StoreU32BE {
    [bytes,value] bytes[0]=value/16777216%256;
    [bytes,value] bytes[1]=value/65536%256;
    [bytes,value] bytes[2]=value/256%256;
    [bytes,value] bytes[3]=value%256;
    [] return 0;
}

intent LoadF32LE<i64>(bytes[4]:u8,out[1]:f32) -> 0..1 {
    uses [LoadU32LE];
    updates out[0]=(bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)<2139095040 || (bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)>2147483648 && (bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)<4286578688 ?
        fromBitsF32(bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216) : out[0];
    ensures result==((bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)<2139095040 || (bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)>2147483648 && (bytes[0]+bytes[1]*256+bytes[2]*65536+bytes[3]*16777216)<4286578688 ? 1 : 0);
}
proc loadF32LE implements LoadF32LE {
    [loadU32LE,bytes] var word=loadU32LE(bytes);
    [word] if (word<2139095040 || word>2147483648 && word<4286578688) {
        [word,out] out[0]=fromBitsF32(word);
        [] return 1;
    }
    [out] out[0]=out[0];
    [] return 0;
}

intent StoreF32LE<i64>(value:f32,bytes[4]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=f32Bits(value)%256;
    updates bytes[1]=f32Bits(value)/256%256;
    updates bytes[2]=f32Bits(value)/65536%256;
    updates bytes[3]=f32Bits(value)/16777216%256;
    ensures result==0;
}
proc storeF32LE implements StoreF32LE {
    [value] var bits=f32Bits(value);
    [bytes,bits] bytes[0]=bits%256;
    [bytes,bits] bytes[1]=bits/256%256;
    [bytes,bits] bytes[2]=bits/65536%256;
    [bytes,bits] bytes[3]=bits/16777216%256;
    [] return 0;
}

intent LoadF32BE<i64>(bytes[4]:u8,out[1]:f32) -> 0..1 {
    uses [LoadU32BE];
    updates out[0]=(bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])<2139095040 || (bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])>2147483648 && (bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])<4286578688 ?
        fromBitsF32(bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3]) : out[0];
    ensures result==((bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])<2139095040 || (bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])>2147483648 && (bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3])<4286578688 ? 1 : 0);
}
proc loadF32BE implements LoadF32BE {
    [loadU32BE,bytes] var word=loadU32BE(bytes);
    [word] if (word<2139095040 || word>2147483648 && word<4286578688) {
        [word,out] out[0]=fromBitsF32(word);
        [] return 1;
    }
    [out] out[0]=out[0];
    [] return 0;
}

intent StoreF32BE<i64>(value:f32,bytes[4]:u8) -> 0..0 {
    uses [];
    updates bytes[0]=f32Bits(value)/16777216%256;
    updates bytes[1]=f32Bits(value)/65536%256;
    updates bytes[2]=f32Bits(value)/256%256;
    updates bytes[3]=f32Bits(value)%256;
    ensures result==0;
}
proc storeF32BE implements StoreF32BE {
    [value] var bits=f32Bits(value);
    [bytes,bits] bytes[0]=bits/16777216%256;
    [bytes,bits] bytes[1]=bits/65536%256;
    [bytes,bits] bytes[2]=bits/256%256;
    [bytes,bits] bytes[3]=bits%256;
    [] return 0;
}

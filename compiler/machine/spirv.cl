// SPIR-V 1.0. Word count includes the first word. Arithmetic fits in
// one unsigned word even for the longest representable instruction.
intent MachineSpvHeader<i64>(code:0..65535,width:1..65535) -> 65536..4294967295 {
    uses [];
    ensures result==width*65536+code && result/65536==width && result%65536==code;
}
fn mSpvHeader implements MachineSpvHeader {
    return [width,code] = width*65536+code;
}

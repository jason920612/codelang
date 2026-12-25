// All offsets count bytes. Each byte is nonzero and unsigned.
intent ByteCount(text: string) -> 0..4096 {
    uses [];
    ensures result == #text;
}

fn byteCount implements ByteCount {
    return [text] = #text;
}

intent ByteAt(text: string, index: 0..4095) -> 1..255 {
    uses [];
    requires index < #text;
    ensures result == text[index];
}

fn byteAt implements ByteAt {
    return [text, index] = text[index];
}

// Zero signals the empty string. The last byte is only read on
// the nonempty branch. Both the direct read and the call are checked.
intent LastByte(text: string) -> 0..255 {
    uses [ByteAt];
    ensures result == (#text == 0 ? 0 : text[#text - 1]);
}

proc lastByte implements LastByte {
    [text] if (#text == 0) { [] return 0; }
    [text, byteAt] return byteAt(text, #text - 1);
}

// Each call supplies the actual remainder from rounding up. The exact
// reconstruction and the remainder bound prove coverage and minimality
// without enumerating sizes. These helpers are only used in assertions.
intent PageExtent<i64>(fieldSize:0..4294967295, rounded:0..4294967296, tail:0..4095) -> 0..1 {
    uses [];
    requires rounded + tail == fieldSize + 4095;
    ensures result == 1 && fieldSize <= rounded && rounded < fieldSize + 4096;
}
proc pageExtent implements PageExtent {
    [fieldSize,rounded] assert fieldSize <= rounded && rounded < fieldSize + 4096;
    [] return 1;
}

intent FileExtent<i64>(fieldSize:0..4294967295, rounded:0..4294967296, tail:0..511) -> 0..1 {
    uses [];
    requires rounded + tail == fieldSize + 511;
    ensures result == 1 && fieldSize <= rounded && rounded < fieldSize + 512;
}
proc fileExtent implements FileExtent {
    [fieldSize,rounded] assert fieldSize <= rounded && rounded < fieldSize + 512;
    [] return 1;
}

// Page offsets are relative to the start of the executable. The host
// keeps the multiple of 2^32 above this low word, already page aligned.
// Page zero is the header. Windows reserves another page for imports.
intent DataPage<i64>(words[1]:0..4294975488, fieldLow:0..4294967295, windows:0..1) -> 0..0 {
    uses [PageExtent];
    updates words[0] = (fieldLow + 4095) / 4096 * 4096 + (1 + windows) * 4096;
    ensures result == 0;
}
proc dataPage implements DataPage {
    [fieldLow] var rounded:0..4294967296 = (fieldLow + 4095) / 4096 * 4096;
    [pageExtent,fieldLow,rounded] assert pageExtent(fieldLow,rounded,(fieldLow + 4095) % 4096) == 1;
    [rounded] assert rounded % 4096 == 0;
    [words,rounded,windows] words[0] = rounded + (1 + windows) * 4096;
    [] return 0;
}

// PE stores section payloads on 512-byte boundaries. BSS contributes to
// memory only. Use wide intermediates so an oversized image can be
// rejected before encoding any 32-bit field, with no wraparound.
intent PeLayout<i64>(words[7]:0..8589934591, imports:1..4096, code:1..2147483647,
                     data:0..2147483647, zero:0..2147483647, start:8192..2147491840) -> 0..0 {
    uses [PageExtent,FileExtent];
    updates words[0] = (imports + 511) / 512 * 512;
    updates words[1] = (code + 511) / 512 * 512;
    updates words[2] = (data + 511) / 512 * 512;
    updates words[3] = (imports + 511) / 512 * 512 + (data + 511) / 512 * 512;
    updates words[4] = data + zero;
    updates words[5] = start + (data + zero + 4095) / 4096 * 4096;
    updates words[6] = (328 + (data + zero == 0 ? 80 : 120) + 511) / 512 * 512;
    ensures result == 0;
}
proc peLayout implements PeLayout {
    [words,imports] words[0] = (imports + 511) / 512 * 512;
    [words,code] words[1] = (code + 511) / 512 * 512;
    [words,data] words[2] = (data + 511) / 512 * 512;
    [words] words[3] = words[0] + words[2];
    [words,data,zero] words[4] = data + zero;
    [words] var fieldExtent:0..4294967296 = (words[4] + 4095) / 4096 * 4096;
    [pageExtent,words,fieldExtent] assert pageExtent(words[4],fieldExtent,(words[4] + 4095) % 4096) == 1;
    [fieldExtent] assert fieldExtent % 4096 == 0;
    [words,start,fieldExtent] words[5] = start + fieldExtent;
    [words] words[6] = 512;
    [fileExtent,words,imports] assert fileExtent(imports,words[0],(imports + 511) % 512) == 1;
    [words] assert words[0] % 512 == 0;
    [fileExtent,words,code] assert fileExtent(code,words[1],(code + 511) % 512) == 1;
    [words] assert words[1] % 512 == 0;
    [fileExtent,words,data] assert fileExtent(data,words[2],(data + 511) % 512) == 1;
    [words] assert words[2] % 512 == 0;
    [] return 0;
}

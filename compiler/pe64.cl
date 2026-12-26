// PE32+ for the AMD64 console target. Serialize these records in order as
// little-endian 32-bit words. Each output starts at zero, so the update
// clauses also preserve all reserved fields, unused directories and padding.

// DOS signature MZ and the byte offset of the PE signature.
intent PeDos<i64>(words[16]: 0..4294967295) -> 0..0 {
    uses [];
    updates words[0] = 77 + 90 * 256;
    updates words[15] = 16 * 4;
    ensures result == 0;
}
proc peDos implements PeDos {
    [words] words[0] = 23117;
    [words] words[15] = 64;
    [] return 0;
}

// PE signature and COFF header. The data section exists even when its
// entire virtual size is zero-filled. Omit it only for an empty image tail.
intent PeCoff<i64>(words[6]: 0..4294967295, dataSize: 0..2147483647) -> 0..0 {
    uses [];
    updates words[0] = 80 + 69 * 256;
    updates words[1] = 34404 + (dataSize > 0 ? 3 : 2) * 65536;
    updates words[5] = 112 + 16 * 8 + (2 + 32) * 65536;
    ensures result == 0;
}
proc peCoff implements PeCoff {
    [words] words[0] = 17744;
    [words,dataSize] words[1] = dataSize == 0 ? 165476 : 231012;
    [words] words[5] = 2228464;
    [] return 0;
}

// First 64 bytes of the optional header. Code and initialized data use
// file-aligned lengths. Both execution and the code section start at 8192.
intent PeOptional<i64>(words[16]: 0..4294967295, codeBytes: 1..2147483647,
    initBytes: 1..2147483647, bssSize: 0..2147483647,
    imageSize: 1..2147483647, headerSize: 1..2147483647) -> 0..0 {
    uses [];
    updates words[0] = 523 + 65536;
    updates words[1] = codeBytes;
    updates words[2] = initBytes;
    updates words[3] = bssSize;
    updates words[4] = 2 * 4096;
    updates words[5] = 2 * 4096;
    updates words[6] = 5368709120 % 4294967296;
    updates words[7] = 5368709120 / 4294967296;
    updates words[8] = 4096;
    updates words[9] = 512;
    updates words[10] = 6;
    updates words[12] = 6;
    updates words[14] = imageSize;
    updates words[15] = headerSize;
    ensures result == 0;
}
proc peOptional implements PeOptional {
    [words] words[0] = 66059;
    [words,codeBytes] words[1] = codeBytes;
    [words,initBytes] words[2] = initBytes;
    [words,bssSize] words[3] = bssSize;
    [words] words[4] = 8192;
    [words] words[5] = 8192;
    [words] words[6] = 1073741824;
    [words] words[7] = 1;
    [words] words[8] = 4096;
    [words] words[9] = 512;
    [words] words[10] = 6;
    [words] words[12] = 6;
    [words,imageSize] words[14] = imageSize;
    [words,headerSize] words[15] = headerSize;
    [] return 0;
}

// Remaining 48 bytes before the directories. Console subsystem with
// high-entropy VA, dynamic base and NX compatibility. Each size is 64-bit.
intent PeWindows<i64>(words[12]: 0..4294967295) -> 0..0 {
    uses [];
    updates words[1] = 3 + (32 + 64 + 256) * 65536;
    updates words[2] = 16 * 1024 * 1024;
    updates words[4] = 64 * 1024;
    updates words[6] = 1024 * 1024;
    updates words[8] = 4096;
    updates words[11] = 16;
    ensures result == 0;
}
proc peWindows implements PeWindows {
    [words] words[1] = 23068675;
    [words] words[2] = 16777216;
    [words] words[4] = 65536;
    [words] words[6] = 1048576;
    [words] words[8] = 4096;
    [words] words[11] = 16;
    [] return 0;
}

// Directories 0..7 contain imports at index 1 and base relocations at 5.
intent PeDirectories<i64>(words[16]: 0..4294967295, importRva: 1..2147483647,
    importSize: 1..2147483647, relocRva: 1..2147483647, relocSize: 1..2147483647) -> 0..0 {
    uses [];
    updates words[2] = importRva;
    updates words[3] = importSize;
    updates words[10] = relocRva;
    updates words[11] = relocSize;
    ensures result == 0;
}
proc peDirectories implements PeDirectories {
    [words,importRva] words[2] = importRva;
    [words,importSize] words[3] = importSize;
    [words,relocRva] words[10] = relocRva;
    [words,relocSize] words[11] = relocSize;
    [] return 0;
}

// Directories 8..15 contain the import address table at index 12.
intent PeAddresses<i64>(words[16]: 0..4294967295,
    iatRva: 1..2147483647, iatSize: 1..2147483647) -> 0..0 {
    uses [];
    updates words[8] = iatRva;
    updates words[9] = iatSize;
    ensures result == 0;
}
proc peAddresses implements PeAddresses {
    [words,iatRva] words[8] = iatRva;
    [words,iatSize] words[9] = iatSize;
    [] return 0;
}

// Kinds 0, 1 and 2 denote .idata (R), .text (RX) and .data (RW).
// A data section without a file payload is entirely uninitialized.
intent PeSection<i64>(words[10]: 0..4294967295, kind: 0..2,
    virtualSize: 1..2147483647, rva: 1..2147483647,
    rawSize: 0..2147483647, fileOffset: 0..2147483647) -> 0..0 {
    uses [];
    updates words[0] = 46 + 256 * (kind == 0 ? 105 + 256 * (100 + 256 * 97) :
        kind == 1 ? 116 + 256 * (101 + 256 * 120) : 100 + 256 * (97 + 256 * 116));
    updates words[1] = kind == 0 ? 116 + 256 * 97 : kind == 1 ? 116 : 97;
    updates words[2] = virtualSize;
    updates words[3] = rva;
    updates words[4] = rawSize;
    updates words[5] = rawSize > 0 ? fileOffset : 0;
    updates words[9] = 1073741824 + (kind == 0 ? 64 : kind == 1 ? 536870912 + 32 :
        2147483648 + (rawSize == 0 ? 128 : 64));
    ensures result == 0;
}
proc peSection implements PeSection {
    [words,kind] words[0] = kind == 0 ? 1633970478 : kind == 1 ? 2019914798 : 1952539694;
    [words,kind] words[1] = kind == 0 ? 24948 : kind == 1 ? 116 : 97;
    [words,virtualSize] words[2] = virtualSize;
    [words,rva] words[3] = rva;
    [words,rawSize] words[4] = rawSize;
    [words,rawSize,fileOffset] words[5] = rawSize == 0 ? 0 : fileOffset;
    [words,kind,rawSize] words[9] = kind == 0 ? 1073741888 : kind == 1 ? 1610612768 :
        rawSize == 0 ? 3221225600 : 3221225536;
    [] return 0;
}

// Each record starts as zero-filled little-endian 32-bit words. Fields
// omitted from the update list retain their original zero, including the
// high halves of small constants and all section table fields.

// ELF64, little endian, ET_DYN / EM_X86_64. The program header table
// follows this 64-byte header. The five-header shared object has no process entry.
intent ElfHeader<i64>(words[16]: 0..4294967295, fieldCount: 3..5) -> 0..0 {
    uses [];
    updates words[0] = 127 + 69 * 256 + 76 * 65536 + 70 * 16777216;
    updates words[1] = 2 + 256 + 65536;
    updates words[4] = 3 + 62 * 65536;
    updates words[5] = 1;
    updates words[6] = fieldCount==5 ? 0 : 4096;
    updates words[8] = 64;
    updates words[13] = 64 + 56 * 65536;
    updates words[14] = fieldCount;
    ensures result == 0;
}
proc elfHeader implements ElfHeader {
    [words] words[0] = 1179403647;
    [words] words[1] = 65794;
    [words] words[4] = 4063235;
    [words] words[5] = 1;
    [words,fieldCount] words[6] = fieldCount==5 ? 0 : 4096;
    [words] words[8] = 64;
    [words] words[13] = 3670080;
    [words,fieldCount] words[14] = fieldCount;
    [] return 0;
}

// Read-only PT_LOAD covers just the header and program header table.
intent ElfHeaderLoad<i64>(words[14]: 0..4294967295, fieldCount: 3..5) -> 0..0 {
    uses [];
    updates words[0] = 1;
    updates words[1] = 4;
    updates words[8] = 64 + 56 * fieldCount;
    updates words[10] = 64 + 56 * fieldCount;
    updates words[12] = 4096;
    ensures result == 0;
}
proc elfHeaderLoad implements ElfHeaderLoad {
    [words] words[0] = 1;
    [words] words[1] = 4;
    [words,fieldCount] words[8] = 64 + 56 * fieldCount;
    [words,fieldCount] words[10] = 64 + 56 * fieldCount;
    [words] words[12] = 4096;
    [] return 0;
}

// Read-execute PT_LOAD. File offset, virtual and physical addresses
// coincide. The code segment has no uninitialized tail.
intent ElfCode<i64>(words[14]: 0..4294967295, codeSize: 0..9223372036854775807) -> 0..0 {
    uses [];
    updates words[0] = 1;
    updates words[1] = 4 + 1;
    updates words[2] = 4096;
    updates words[4] = 4096;
    updates words[6] = 4096;
    updates words[8] = codeSize % 4294967296;
    updates words[9] = codeSize / 4294967296;
    updates words[10] = codeSize % 4294967296;
    updates words[11] = codeSize / 4294967296;
    updates words[12] = 4096;
    ensures result == 0;
}
proc elfCode implements ElfCode {
    [words] words[0] = 1;
    [words] words[1] = 5;
    [words] words[2] = 4096;
    [words] words[4] = 4096;
    [words] words[6] = 4096;
    [words,codeSize] words[8] = codeSize % 4294967296;
    [words,codeSize] words[9] = codeSize / 4294967296;
    [words,codeSize] words[10] = codeSize % 4294967296;
    [words,codeSize] words[11] = codeSize / 4294967296;
    [words] words[12] = 4096;
    [] return 0;
}

// Read-write PT_LOAD. The caller supplies the page-aligned start and
// memory extent (including BSS) in halves to preserve unsigned bit 63.
intent ElfData<i64>(words[14]: 0..4294967295,
        offsetLow: 0..4294967295, offsetHigh: 0..4294967295,
        fileSize: 0..9223372036854775807,
        memoryLow: 0..4294967295, memoryHigh: 0..4294967295) -> 0..0 {
    uses [];
    updates words[0] = 1;
    updates words[1] = 4 + 2;
    updates words[2] = offsetLow;
    updates words[3] = offsetHigh;
    updates words[4] = offsetLow;
    updates words[5] = offsetHigh;
    updates words[6] = offsetLow;
    updates words[7] = offsetHigh;
    updates words[8] = fileSize % 4294967296;
    updates words[9] = fileSize / 4294967296;
    updates words[10] = memoryLow;
    updates words[11] = memoryHigh;
    updates words[12] = 4096;
    ensures result == 0;
}
proc elfData implements ElfData {
    [words] words[0] = 1;
    [words] words[1] = 6;
    [words,offsetLow] words[2] = offsetLow;
    [words,offsetHigh] words[3] = offsetHigh;
    [words,offsetLow] words[4] = offsetLow;
    [words,offsetHigh] words[5] = offsetHigh;
    [words,offsetLow] words[6] = offsetLow;
    [words,offsetHigh] words[7] = offsetHigh;
    [words,fileSize] words[8] = fileSize % 4294967296;
    [words,fileSize] words[9] = fileSize / 4294967296;
    [words,memoryLow] words[10] = memoryLow;
    [words,memoryHigh] words[11] = memoryHigh;
    [words] words[12] = 4096;
    [] return 0;
}

// PT_GNU_STACK with read and write permission and 16-byte alignment.
intent ElfStack<i64>(words[14]: 0..4294967295) -> 0..0 {
    uses [];
    updates words[0] = 1685382481;
    updates words[1] = 4 + 2;
    updates words[12] = 16;
    ensures result == 0;
}
proc elfStack implements ElfStack {
    [words] words[0] = 1685382481;
    [words] words[1] = 6;
    [words] words[12] = 16;
    [] return 0;
}

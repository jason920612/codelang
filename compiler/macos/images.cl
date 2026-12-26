// Mach-O VM segments use 16 KiB pages. The CodeDirectory separately covers
// 4 KiB slots. Every slot is full because __LINKEDIT starts on a VM page.
intent MacPage<i64>(n:0..4294967295) -> 0..4294967296 {
    uses [];
    ensures result == (n+16383)/16384*16384;
}
fn macPage implements MacPage {
    return [n] = (n+16383)/16384*16384;
}

// The total includes the signature and every 4 KiB digest. Zero means
// the two image banks would overflow, even when the body alone fits.
intent MacSignatureBytes(offset:0..4194304) -> 0..32896 {
    uses [];
    ensures result == (offset+128+32*(offset/4096)>2097152 ? 0 : 128+32*(offset/4096));
}
proc macSignatureBytes implements MacSignatureBytes {
    [offset] return offset+128+32*(offset/4096)>2097152 ? 0 : 128+32*(offset/4096);
}

intent MacDataFile(sizeCell[2]:0..2097152) -> 16384..2097152 {
    uses [];
    updates sizeCell[0] = (sizeCell[0]+7)/8*8;
    ensures result == (sizeCell[0]==0 ? 16384 : (sizeCell[0]+16383)/16384*16384);
}
proc macDataFile implements MacDataFile {
    [sizeCell] var n = sizeCell[0];
    [sizeCell,n] sizeCell[0] = (n+7)/8*8;
    [n] return n==0 ? 16384 : (n+16383)/16384*16384;
}

// Round the text extent and consume a live label cursor exactly once.
// Zero rejects an empty or already linked image without changing the cursor.
intent MacStartLink(nextLabel[1]:-1..262144,position:0..2097152,pageCell[1]:0..2097152) -> 0..2093056 {
    uses [];
    updates pageCell[0] = (position+16383)/16384*16384;
    updates nextLabel[0] = nextLabel[0]>=80000 && position>4096 ? -1 : nextLabel[0];
    ensures result == (nextLabel[0]>=80000 && position>4096 ? position-4096 : 0);
}
proc macStartLink implements MacStartLink {
    [nextLabel,position] var valid = nextLabel[0]>=80000 && position>4096 ? 1 : 0;
    [nextLabel,valid] nextLabel[0] = valid==1 ? -1 : nextLabel[0];
    [pageCell,position] pageCell[0] = (position+16383)/16384*16384;
    [position,valid] return valid==1 ? position-4096 : 0;
}

// Rounded up to 16 KiB, 2 MiB of data plus at most 2147483647 BSS
// bytes occupy at most 2149580800 bytes. Every size fits in one word.
// __TEXT, __DATA and __LINKEDIT all start in the second 4 GiB. Only
// their low address words vary. The section starts at 2^32 + 4096.
intent MacHeaderFields<i64>(fields[15]:0..4294967295, codeSize:1..2093056,
    text:16384..2097152, dataFile:16384..2097152, vmSize:16384..2149580800,
    signature:32768..2097152, sigSize:128..16512, position[2]:0..2097152) -> 0..0 {
    uses [];
    requires text==(4096+codeSize+16383)/16384*16384 && dataFile%16384==0 &&
        vmSize%16384==0 && vmSize>=dataFile && signature==text+dataFile &&
        sigSize==128+32*(signature/4096);
    updates position[0] = 0;
    updates fields[0] = text;
    updates fields[1] = text;
    updates fields[2] = codeSize;
    updates fields[3] = text;
    updates fields[4] = vmSize;
    updates fields[5] = text;
    updates fields[6] = dataFile;
    updates fields[7] = text+vmSize;
    updates fields[8] = (sigSize+16383)/16384*16384;
    updates fields[9] = signature;
    updates fields[10] = sigSize;
    updates fields[11] = signature;
    updates fields[12] = signature;
    updates fields[13] = signature;
    updates fields[14] = sigSize;
    ensures result == 0;
}
proc macHeaderFields implements MacHeaderFields {
    [position] position[0] = 0;
    // __TEXT memory and file sizes, then the size of __text.
    [fields,text] fields[0] = text;
    [fields,text] fields[1] = text;
    [fields,codeSize] fields[2] = codeSize;
    // __DATA and __LINKEDIT each have address, memory size, file
    // offset and file size in that order.
    [fields,text] fields[3] = text;
    [fields,vmSize] fields[4] = vmSize;
    [fields,text] fields[5] = text;
    [fields,dataFile] fields[6] = dataFile;
    [fields,text,vmSize] fields[7] = text+vmSize;
    [fields,sigSize] fields[8] = (sigSize+16383)/16384*16384;
    [fields,signature] fields[9] = signature;
    [fields,sigSize] fields[10] = sigSize;
    // Symbol and string table offsets, then LC_CODE_SIGNATURE.
    [fields,signature] fields[11] = signature;
    [fields,signature] fields[12] = signature;
    [fields,signature] fields[13] = signature;
    [fields,sigSize] fields[14] = sigSize;
    [] return 0;
}

// Each prefix ends just before one dynamic 32-bit word of the Mach-O
// header. The 161 fixed words and 15 fields fill exactly 704 bytes.
// Word groups use little-endian file order and single-space separators.
intent MacHeaderPrefix(index:0..14) -> string {
    uses [];
    ensures result == (index==0 ? "hex cffaedfe 0c000001 00000000 02000000 0c000000 a0020000 85002000 00000000 19000000 48000000 5f5f5041 47455a45 524f0000 00000000 00000000 00000000 00000000 01000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 19000000 98000000 5f5f5445 58540000 00000000 00000000 00000000 01000000;" :
        index==1 ? "hex 00000000 00000000 00000000;" :
        index==2 ? "hex 00000000 05000000 05000000 01000000 00000000 5f5f7465 78740000 00000000 00000000 5f5f5445 58540000 00000000 00000000 00100000 01000000;" :
        index==3 ? "hex 00000000 00100000 02000000 00000000 00000000 00040080 00000000 00000000 00000000 19000000 48000000 5f5f4441 54410000 00000000 00000000;" :
        index==4 || index==8 ? "hex 01000000;" :
        index==7 ? "hex 00000000 03000000 03000000 00000000 00000000 19000000 48000000 5f5f4c49 4e4b4544 49540000 00000000;" :
        index==11 ? "hex 00000000 01000000 01000000 00000000 00000000 0e000000 20000000 0c000000 2f757372 2f6c6962 2f64796c 64000000 00000000 32000000 18000000 01000000 00000b00 00000b00 00000000 28000080 18000000 00100000 00000000 00000001 00000000 0c000000 38000000 18000000 02000000 00000100 00000100 2f757372 2f6c6962 2f6c6962 53797374 656d2e42 2e64796c 69620000 00000000 22000080 30000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 02000000 18000000;" :
        index==13 ? "hex 00000000 0b000000 50000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 1d000000 10000000;" :
        index==14 ? "" :
        "hex 00000000;");
}
proc macHeaderPrefix implements MacHeaderPrefix {
    // ARM64 MH_EXECUTE, 12 commands in 672 bytes. __PAGEZERO spans 4 GiB, then __TEXT.
    [index] if (index==0) { [] return "hex cffaedfe 0c000001 00000000 02000000 0c000000 a0020000 85002000 00000000 19000000 48000000 5f5f5041 47455a45 524f0000 00000000 00000000 00000000 00000000 01000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 19000000 98000000 5f5f5445 58540000 00000000 00000000 00000000 01000000;"; }
    // Upper size and file offset of __TEXT.
    [index] if (index==1) { [] return "hex 00000000 00000000 00000000;"; }
    // RX permissions, one __text section at 2^32 + 4096.
    [index] if (index==2) { [] return "hex 00000000 05000000 05000000 01000000 00000000 5f5f7465 78740000 00000000 00000000 5f5f5445 58540000 00000000 00000000 00100000 01000000;"; }
    // __text size high word, offset, 4-byte alignment, flags, then __DATA.
    [index] if (index==3) { [] return "hex 00000000 00100000 02000000 00000000 00000000 00040080 00000000 00000000 00000000 19000000 48000000 5f5f4441 54410000 00000000 00000000;"; }
    // High address word for __DATA and __LINKEDIT.
    [index] if (index==4 || index==8) { [] return "hex 01000000;"; }
    // RW permissions for __DATA, then __LINKEDIT.
    [index] if (index==7) { [] return "hex 00000000 03000000 03000000 00000000 00000000 19000000 48000000 5f5f4c49 4e4b4544 49540000 00000000;"; }
    // Read-only __LINKEDIT, dyld path, macOS 11 build version, LC_MAIN
    // (entry offset 4096, stack size 16 MiB), libSystem, empty dyld info
    // and the start of the empty symbol table.
    [index] if (index==11) { [] return "hex 00000000 01000000 01000000 00000000 00000000 0e000000 20000000 0c000000 2f757372 2f6c6962 2f64796c 64000000 00000000 32000000 18000000 01000000 00000b00 00000b00 00000000 28000080 18000000 00100000 00000000 00000001 00000000 0c000000 38000000 18000000 02000000 00000100 00000100 2f757372 2f6c6962 2f6c6962 53797374 656d2e42 2e64796c 69620000 00000000 22000080 30000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 02000000 18000000;"; }
    // Empty string and dynamic symbol tables, then LC_CODE_SIGNATURE.
    [index] if (index==13) { [] return "hex 00000000 0b000000 50000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 1d000000 10000000;"; }
    // No gap between signature offset and length.
    [index] if (index==14) { [] return ""; }
    // Upper 32 bits of the remaining file offsets and sizes.
    [] return "hex 00000000;";
}

// The embedded signature contains one CodeDirectory at byte 20.
// Its length excludes the outer header. Each signed slot spans 4 KiB.
// The final variable word is the executable segment's byte limit.
intent MacDirectory<i64>(fields[15]:0..4294967295, offset:32768..2097152,
                         sigSize:128..16512, text:16384..2097152) -> 0..0 {
    uses [];
    requires offset%16384==0 && text%16384==0 && text+16384<=offset &&
        sigSize==128+32*(offset/4096);
    updates fields[0] = sigSize;
    updates fields[1] = sigSize-20;
    updates fields[2] = offset/4096;
    updates fields[3] = offset;
    updates fields[4] = text;
    ensures result == 0;
}
proc macDirectory implements MacDirectory {
    [fields,sigSize] fields[0] = sigSize;
    [fields,sigSize] fields[1] = sigSize-20;
    [fields,offset] fields[2] = offset/4096;
    [fields,offset] fields[3] = offset;
    [fields,text] fields[4] = text;
    [] return 0;
}

// Prefixes contain big-endian words up to each variable field. Version
// 0x20400, flags 0x20002. The identifier and hashes start at 88 and 108
// within the directory. No special slots precede the page hashes.
intent MacDirectoryPrefix(index:0..4) -> string {
    uses [];
    ensures result == (index==0 ? "hex fade0cc0;" :
        index==1 ? "hex 00000001 00000000 00000014 fade0c02;" :
        index==2 ? "hex 00020400 00020002 0000006c 00000058 00000000;" :
        index==3 ? "" :
        "hex 2002000c 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000;");
}
proc macDirectoryPrefix implements MacDirectoryPrefix {
    [index] if (index==0) { [] return "hex fade0cc0;"; }
    [index] if (index==1) { [] return "hex 00000001 00000000 00000014 fade0c02;"; }
    [index] if (index==2) { [] return "hex 00020400 00020002 0000006c 00000058 00000000;"; }
    [index] if (index==3) { [] return ""; }
    // SHA-256, 32 bytes per hash, page shift 12. All optional offsets
    // and the executable segment base are zero.
    [] return "hex 2002000c 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000;";
}

// Rotate right by log2(d) bits. Only the ten SHA-256 rotation
// distances are valid. The result always fits one unsigned word.
intent MacRotate<i64>(x:0..4294967295,d:4..33554432) -> 0..4294967295 {
    uses [];
    requires d==4 || d==64 || d==128 || d==2048 || d==8192 || d==131072 ||
        d==262144 || d==524288 || d==4194304 || d==33554432;
    ensures result == x/d+x%d*(4294967296/d);
}
fn macRotate implements MacRotate {
    return [x,d] = x/d+x%d*(4294967296/d);
}

// The SHA-256 message and CodeDirectory both use big-endian words.
// Read exactly four bytes from one bank. For output, reverse the
// lanes before handing the value to the little-endian image writer.
intent MacReadBig<i64>(bytes[4]:0..255) -> 0..4294967295 {
    uses [];
    ensures result == bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3];
}
fn macReadBig implements MacReadBig {
    return [bytes] = bytes[0]*16777216+bytes[1]*65536+bytes[2]*256+bytes[3];
}

intent MacBig<i64>(word:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result == word%256*16777216+word/256%256*65536+word/65536%256*256+word/16777216;
}
fn macBig implements MacBig {
    return [word] = word%256*16777216+word/256%256*65536+word/65536%256*256+word/16777216;
}

// Each signed page starts a new SHA-256 message, independent of
// the digest of the preceding page.
intent MacInitialState<i64>(words[8]:0..4294967295) -> 0..0 {
    uses [];
    updates words[0] = 1779033703;
    updates words[1] = 3144134277;
    updates words[2] = 1013904242;
    updates words[3] = 2773480762;
    updates words[4] = 1359893119;
    updates words[5] = 2600822924;
    updates words[6] = 528734635;
    updates words[7] = 1541459225;
    ensures result == 0;
}
proc macInitialState implements MacInitialState {
    [words] words[0] = 1779033703;
    [words] words[1] = 3144134277;
    [words] words[2] = 1013904242;
    [words] words[3] = 2773480762;
    [words] words[4] = 1359893119;
    [words] words[5] = 2600822924;
    [words] words[6] = 528734635;
    [words] words[7] = 1541459225;
    [] return 0;
}

// Use the 8-by-8 table from MacRound to XOR groups of three bits.
// The last lane has only two bits. Even an arbitrary in-range table
// cannot make the result overflow a 32-bit word.
intent MacXor<i64>(lanes[64]:0..7,x:0..4294967295,y:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result == lanes[x%8*8+y%8]
        +8*lanes[x/8%8*8+y/8%8]
        +64*lanes[x/64%8*8+y/64%8]
        +512*lanes[x/512%8*8+y/512%8]
        +4096*lanes[x/4096%8*8+y/4096%8]
        +32768*lanes[x/32768%8*8+y/32768%8]
        +262144*lanes[x/262144%8*8+y/262144%8]
        +2097152*lanes[x/2097152%8*8+y/2097152%8]
        +16777216*lanes[x/16777216%8*8+y/16777216%8]
        +134217728*lanes[x/134217728%8*8+y/134217728%8]
        +1073741824*(lanes[x/1073741824*8+y/1073741824]%4);
}
fn macXor implements MacXor {
    return [lanes,x,y] = lanes[x%8*8+y%8]
        +8*lanes[x/8%8*8+y/8%8]
        +64*lanes[x/64%8*8+y/64%8]
        +512*lanes[x/512%8*8+y/512%8]
        +4096*lanes[x/4096%8*8+y/4096%8]
        +32768*lanes[x/32768%8*8+y/32768%8]
        +262144*lanes[x/262144%8*8+y/262144%8]
        +2097152*lanes[x/2097152%8*8+y/2097152%8]
        +16777216*lanes[x/16777216%8*8+y/16777216%8]
        +134217728*lanes[x/134217728%8*8+y/134217728%8]
        +1073741824*(lanes[x/1073741824*8+y/1073741824]%4);
}

// Both tables have exactly 64 entries. For each pair of 3-bit digits
// in n, take the parity at each bit position independently. Each SHA-256
// round constant has eight lowercase hexadecimal digits. Modulo 39, ASCII
// '0'..'9' map to 9..18 and 'a'..'f' to 19..24. Subtract the combined
// bias 0x99999999 modulo 2^32 once, keeping the dividend nonnegative.
intent MacRound<i64>(pair[1]:0..7,key[1]:0..4294967295,words:string,n:0..63,start:0..567) -> 0..0 {
    uses [];
    requires start==9*n &&
        words=="428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2";
    updates pair[0] = (n+n/8)%2+2*((n/2+n/16)%2)+4*((n/4+n/32)%2);
    updates key[0] = (268435456*(words[start]%39)
        +16777216*(words[start+1]%39)
        +1048576*(words[start+2]%39)
        +65536*(words[start+3]%39)
        +4096*(words[start+4]%39)
        +256*(words[start+5]%39)
        +16*(words[start+6]%39)
        +words[start+7]%39+4294967296-2576980377)%4294967296;
    ensures result == 0;
}
proc macRound implements MacRound {
    [pair,n] pair[0] = (n+n/8)%2+2*((n/2+n/16)%2)+4*((n/4+n/32)%2);
    [key,words,start] key[0] = (268435456*(words[start]%39)
        +16777216*(words[start+1]%39)
        +1048576*(words[start+2]%39)
        +65536*(words[start+3]%39)
        +4096*(words[start+4]%39)
        +256*(words[start+5]%39)
        +16*(words[start+6]%39)
        +words[start+7]%39+4294967296-2576980377)%4294967296;
    [] return 0;
}

// Start each block with a private copy (keep=0). Feed the eight working
// words back into the previous digest modulo 2^32 after round 63 (keep=1).
intent MacFeed<i64>(out[8]:0..4294967295,source[8]:0..4294967295,keep:0..1) -> 0..0 {
    uses [];
    updates out[0] = (keep*out[0]+source[0])%4294967296;
    updates out[1] = (keep*out[1]+source[1])%4294967296;
    updates out[2] = (keep*out[2]+source[2])%4294967296;
    updates out[3] = (keep*out[3]+source[3])%4294967296;
    updates out[4] = (keep*out[4]+source[4])%4294967296;
    updates out[5] = (keep*out[5]+source[5])%4294967296;
    updates out[6] = (keep*out[6]+source[6])%4294967296;
    updates out[7] = (keep*out[7]+source[7])%4294967296;
    ensures result == 0;
}
proc macFeed implements MacFeed {
    [] var i:0..8 = 0;
    [i] while (i<8)
        invariant [i] i<=8;
        decreases [i] 8-i;
    {
        [out,source,keep,i] out[i] = (keep*out[i]+source[i])%4294967296;
        [i] i = i+1;
    }
    [] return 0;
}

// One SHA-256 round. X+Y = (X xor Y)+2*(X and Y) gives the choice
// and majority counts. Raw callers supply the rotation and XOR results.
// Check that each subtraction is nonnegative before the first write.
intent MacStep<i64>(work[8]:0..4294967295,keyWord:0..8589934590,
        sumE:0..4294967295,sumA:0..4294967295,
        ef:0..4294967295,eg:0..4294967295,abc:0..4294967295) -> 0..0 {
    uses [];
    requires work[5]+work[6]+eg>=ef && work[0]+work[1]+work[2]>=abc;
    updates work[7] = work[6];
    updates work[6] = work[5];
    updates work[5] = work[4];
    updates work[4] = (work[3]+(work[7]+sumE+(work[5]+work[6]+eg-ef)/2+keyWord))%4294967296;
    updates work[3] = work[2];
    updates work[2] = work[1];
    updates work[1] = work[0];
    updates work[0] = (work[7]+sumE+(work[5]+work[6]+eg-ef)/2+keyWord+
        sumA+(work[0]+work[1]+work[2]-abc)/2)%4294967296;
    ensures result == 0;
}
proc macStep implements MacStep {
    [work,sumE,eg,ef,keyWord] var t = work[7]+sumE+(work[5]+work[6]+eg-ef)/2+keyWord;
    [t,work,sumA,abc] var lead = (t+sumA+(work[0]+work[1]+work[2]-abc)/2)%4294967296;
    [work] work[7] = work[6];
    [work] work[6] = work[5];
    [work] work[5] = work[4];
    [work,t] work[4] = (work[3]+t)%4294967296;
    [work] work[3] = work[2];
    [work] work[2] = work[1];
    [work] work[1] = work[0];
    [work,lead] work[0] = lead;
    [] return 0;
}

// Each signed 4096-byte message ends with one bit and the big-endian
// bit count 32768. All intervening padding bits are zero.
intent MacPadding<i64>(i:0..15) -> 0..2147483648 {
    uses [];
    ensures result == (i==0 ? 2147483648 : i==15 ? 32768 : 0);
}
fn macPadding implements MacPadding {
    return [i] = i==0 ? 2147483648 : i==15 ? 32768 : 0;
}

buffer macFields[15];

buffer macPairs[64];
buffer macK[64];
buffer macState[8];
buffer macW[64];
buffer macWork[8];

// Each page has 64 data blocks and one extra 64-byte padding block.
// Within a block each schedule word is ready just before its own round.
unverified proc macBlock(limit) uses [macState,macW,macK,macXor,macRotate,macPairs,macRound,macInitialState,macFeed,macWork,macStep,mImage,mImage2,macReadBig,macPadding,mPatch,macBig] {
    [] var i = 0;
    [i] while (i<64) {
        [macRound,macPairs,i,macK] macRound(macPairs[i,1],macK[i,1],
            "428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2",i,9*i);
        [i] i = i+1;
    }
    [] var start = 0;
    [start,limit] while (start<limit) {
        [macInitialState,macState] macInitialState(macState);
        [start] var p = start;
        [p,start] while (p<start+4160) {
            [macFeed,macWork,macState] macFeed(macWork,macState,0);
            [] i = 0;
            [i] while (i<64) {
                [i] if (i<16) {
                    [p,start,macW,i,macPadding,macReadBig,mImage,mImage2] macW[i] =
                        p>=start+4096 ? macPadding(i) :
                        p<1048576 ? macReadBig(mImage[p,4]) : macReadBig(mImage2[p-1048576,4]);
                    [p] p = p+4;
                } else {
                    [macW,i] var x = macW[i-15];
                    [macW,i] var y = macW[i-2];
                    [macW,i,macPairs,macXor,macRotate,x,y] macW[i] = (macW[i-16]+
                        macXor(macPairs,macXor(macPairs,macRotate(x,128),macRotate(x,262144)),x/8)+macW[i-7]+
                        macXor(macPairs,macXor(macPairs,macRotate(y,131072),macRotate(y,524288)),y/1024))%4294967296;
                }
                [macWork] var a = macWork[0];
                [macWork] var e = macWork[4];
                [macStep,macWork,macK,macW,i,macPairs,macXor,macRotate,a,e]
                    macStep(macWork,macK[i]+macW[i],
                        macXor(macPairs,macXor(macPairs,macRotate(e,64),macRotate(e,2048)),macRotate(e,33554432)),
                        macXor(macPairs,macXor(macPairs,macRotate(a,4),macRotate(a,8192)),macRotate(a,4194304)),
                        macXor(macPairs,e,macWork[5]),macXor(macPairs,e,macWork[6]),
                        macXor(macPairs,macXor(macPairs,a,macWork[1]),macWork[2]));
                [i] i = i+1;
            }
            [macFeed,macState,macWork] macFeed(macState,macWork,1);
        }
        [] i = 0;
        [i] while (i<8) {
            [mPatch,macBig,macState,i] mPatch(macBig(macState[i]),127);
            [i] i = i+1;
        }
        [start] start = start+4096;
    }
    [] return 0;
}

// Finalize the layout, then emit the header and signature metadata.
// Write the page digests only after all data and relocations are final.
unverified proc macHeader(self) uses [macStartLink,mNext,mPos,mPage,mDataBytes,mPatch,mRefs,macPage,macSignatureBytes,failAt,mValues,byte,len,macDataFile,macBlock,macHeaderFields,macFields,macHeaderPrefix,mStream,max,mZero,macDirectory,macDirectoryPrefix,macBig] {
    [self] if (self) { [mPatch] mPatch("wipe_end",-8); }
    [macStartLink,mNext,mPos,mPage] var codeSize = macStartLink(mNext,mPos[0],mPage);
    [macDataFile,mDataBytes] var dataFile = macDataFile(mDataBytes);
    [mPage,dataFile] var signature = mPage[0]+dataFile;
    [macSignatureBytes,signature] var sigSize = macSignatureBytes(signature);
    [sigSize,codeSize] if (!codeSize || !sigSize) {
        [failAt,codeSize] return failAt(0,"macos-arm64",codeSize ? "image too large" : "empty or already linked image");
    }
    [] var relIndex = 0;
    [relIndex,mPos] while (relIndex<mPos[1]) {
        [mPatch,mRefs,relIndex] mPatch(mRefs[relIndex],159);
        [relIndex] relIndex = relIndex+1;
    }

    [max,macPage,mDataBytes,mZero,dataFile] var vmSize = max(macPage(mDataBytes[0]+mZero[0]),dataFile);
    [macHeaderFields,macFields,codeSize,mPage,dataFile,vmSize,signature,sigSize,mPos]
        var i = macHeaderFields(macFields,codeSize,mPage[0],dataFile,vmSize,signature,sigSize,mPos);
    [i] while (i<15) {
        [mStream,macHeaderPrefix,i] mStream(macHeaderPrefix(i));
        [mPatch,macFields,i] mPatch(macFields[i],127);
        [i] i = i+1;
    }

    [mPos,mPage] mPos[0] = mPage[0];
    [] i = 0;
    [i,mDataBytes] while (i<mDataBytes[1]) {
        [mValues,i] var text = mValues[i];
        [] var j = 0;
        // byte at the length is zero. Include that terminator in the literal.
        [len,text,j] while (j<=len(text)) {
            [byte,mPatch,text,j] mPatch(4294967296+byte(text,j),127);
            [j] j = j+1;
        }
        [i] i = i+1;
    }

    // Signature metadata sits beyond the last signed page.
    [mPos,signature] mPos[0] = signature;
    // The header has been emitted. Reuse its first five field slots.
    [macDirectory,macFields,signature,sigSize,mPage] macDirectory(macFields,signature,sigSize,mPage[0]);
    [] i = 0;
    [i] while (i<5) {
        [mStream,macDirectoryPrefix,i] mStream(macDirectoryPrefix(i));
        [mPatch,macBig,macFields,i] mPatch(macBig(macFields[i]),127);
        [i] i = i+1;
    }
    // Executable segment flag, then the NUL-terminated org.codelang.macosx identifier.
    [mStream] mStream("hex 00000000 00000001 6f72672e 636f6465 6c616e67 2e6d6163 6f737800;");
    [macBlock,signature] macBlock(signature);
    [mPos,signature,sigSize,failAt] return mPos[0]==signature+sigSize ? mPos[0] : failAt(0,"macos-arm64","invalid signature size");
}

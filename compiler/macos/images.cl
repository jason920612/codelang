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

intent MacDataFile(sizeCell[1]:0..2097152) -> 16384..2097152 {
    uses [];
    updates sizeCell[0] = (sizeCell[0]+7)/8*8;
    ensures result == (sizeCell[0]==0 ? 16384 : (sizeCell[0]+16383)/16384*16384);
}
proc macDataFile implements MacDataFile {
    [sizeCell] var n = sizeCell[0];
    [sizeCell,n] sizeCell[0] = (n+7)/8*8;
    [n] return n==0 ? 16384 : (n+16383)/16384*16384;
}

// LC_SEGMENT_64 after the fixed-width name. Split virtual addresses and
// sizes at bit 32. File offsets and lengths fit in the low word. Return
// the command size including the optional __text section.
intent MacSegmentFields<i64>(fields[12]:0..4294967295, vm:0..8589934591,
    memory:0..4294967296, offset:0..2097152, fileSize:0..2097152,
    protection:0..5, sections:0..1) -> 72..152 {
    uses [];
    requires protection==0 || protection==1 || protection==3 || protection==5;
    updates fields[0] = vm%4294967296;
    updates fields[1] = vm/4294967296;
    updates fields[2] = memory%4294967296;
    updates fields[3] = memory/4294967296;
    updates fields[4] = offset;
    updates fields[5] = 0;
    updates fields[6] = fileSize;
    updates fields[7] = 0;
    updates fields[8] = protection;
    updates fields[9] = protection;
    updates fields[10] = sections;
    updates fields[11] = 0;
    ensures result == 72+80*sections;
}
proc macSegmentFields implements MacSegmentFields {
    [fields,vm] fields[0] = vm%4294967296;
    [fields,vm] fields[1] = vm/4294967296;
    [fields,memory] fields[2] = memory%4294967296;
    [fields,memory] fields[3] = memory/4294967296;
    [fields,offset] fields[4] = offset;
    [fields] fields[5] = 0;
    [fields,fileSize] fields[6] = fileSize;
    [fields] fields[7] = 0;
    [fields,protection] fields[8] = protection;
    [fields,protection] fields[9] = protection;
    [fields,sections] fields[10] = sections;
    [fields] fields[11] = 0;
    [sections] return 72+80*sections;
}

// LC_BUILD_VERSION targets macOS 11 with no tool records. LC_MAIN
// stores a 64-bit entry offset of 4096 and a 16 MiB stack size.
intent MacLaunch<i64>(fields[12]:0..4294967295) -> 0..0 {
    uses [];
    updates fields[0] = 50;
    updates fields[1] = 24;
    updates fields[2] = 1;
    updates fields[3] = 720896;
    updates fields[4] = 720896;
    updates fields[5] = 0;
    updates fields[6] = 2147483688;
    updates fields[7] = 24;
    updates fields[8] = 4096;
    updates fields[9] = 0;
    updates fields[10] = 16777216;
    updates fields[11] = 0;
    ensures result == 0;
}
proc macLaunch implements MacLaunch {
    [fields] fields[0] = 50;
    [fields] fields[1] = 24;
    [fields] fields[2] = 1;
    [fields] fields[3] = 720896;
    [fields] fields[4] = 720896;
    [fields] fields[5] = 0;
    [fields] fields[6] = 2147483688;
    [fields] fields[7] = 24;
    [fields] fields[8] = 4096;
    [fields] fields[9] = 0;
    [fields] fields[10] = 16777216;
    [fields] fields[11] = 0;
    [] return 0;
}

// The embedded signature contains one CodeDirectory at byte 20.
// In that directory the identifier starts at 88 and the hashes at 108.
// Version 0x20400, flags 0x20002, no special slots. Word 14 encodes
// SHA-256, 32 bytes per hash and a 12-bit page shift. Word 15 is reserved.
intent MacDirectory<i64>(fields[16]:0..4294967295, offset:0..2097152, sigSize:128..16512) -> 0..0 {
    uses [];
    requires offset%4096==0 && sigSize==128+32*(offset/4096);
    updates fields[0] = 4208856256;
    updates fields[1] = sigSize;
    updates fields[2] = 1;
    updates fields[3] = 0;
    updates fields[4] = 20;
    updates fields[5] = 4208856066;
    updates fields[6] = sigSize-20;
    updates fields[7] = 132096;
    updates fields[8] = 131074;
    updates fields[9] = 108;
    updates fields[10] = 88;
    updates fields[11] = 0;
    updates fields[12] = offset/4096;
    updates fields[13] = offset;
    updates fields[14] = 537001996;
    updates fields[15] = 0;
    ensures result == 0;
}
proc macDirectory implements MacDirectory {
    [fields] fields[0] = 4208856256;
    [fields,sigSize] fields[1] = sigSize;
    [fields] fields[2] = 1;
    [fields] fields[3] = 0;
    [fields] fields[4] = 20;
    [fields] fields[5] = 4208856066;
    [fields,sigSize] fields[6] = sigSize-20;
    [fields] fields[7] = 2*65536+4*256;
    [fields] fields[8] = 2*65536+2;
    [fields] fields[9] = 88+20;
    [fields] fields[10] = 88;
    [fields] fields[11] = 0;
    [fields,offset] fields[12] = offset/4096;
    [fields,offset] fields[13] = offset;
    [fields] fields[14] = 32*16777216+2*65536+12;
    [fields] fields[15] = 0;
    [] return 0;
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

intent MacAddFour<i64>(words[4]:0..4294967295,a:0..4294967295,b:0..4294967295,
    c:0..4294967295,d:0..4294967295) -> 0..0 {
    uses [];
    updates words[0] = (words[0]+a)%4294967296;
    updates words[1] = (words[1]+b)%4294967296;
    updates words[2] = (words[2]+c)%4294967296;
    updates words[3] = (words[3]+d)%4294967296;
    ensures result == 0;
}
proc macAddFour implements MacAddFour {
    [words,a] words[0] = (words[0]+a)%4294967296;
    [words,b] words[1] = (words[1]+b)%4294967296;
    [words,c] words[2] = (words[2]+c)%4294967296;
    [words,d] words[3] = (words[3]+d)%4294967296;
    [] return 0;
}

// Each Mach-O segment name occupies exactly sixteen bytes, NUL padded.
// Four groups of eight hexadecimal digits have three separating spaces.
intent MacSegmentName(index:0..3) -> string {
    uses [];
    ensures result == (index==0 ? "5f5f5041 47455a45 524f0000 00000000" :
        index==1 ? "5f5f5445 58540000 00000000 00000000" :
        index==2 ? "5f5f4441 54410000 00000000 00000000" :
                   "5f5f4c49 4e4b4544 49540000 00000000") && #result==35;
}
proc macSegmentName implements MacSegmentName {
    [index] if (index==0) { [] return "5f5f5041 47455a45 524f0000 00000000"; } // __PAGEZERO
    [index] if (index==1) { [] return "5f5f5445 58540000 00000000 00000000"; } // __TEXT
    [index] if (index==2) { [] return "5f5f4441 54410000 00000000 00000000"; } // __DATA
    [] return "5f5f4c49 4e4b4544 49540000 00000000"; // __LINKEDIT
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

buffer macFields[12];
buffer macDirectoryWords[16];

// Emit one LC_SEGMENT_64 per iteration. Names occupy exactly 16 bytes.
// __TEXT also has an 80-byte __text section. Fixed bytes are grouped
// by little-endian word in the same order as the Mach-O structures.
unverified proc macHeader(codeSize,dataFile,signature,sigSize) uses [mPos,mRaw,mDword,macLaunch,macFields,macSegmentFields,macSegmentName,mPage,macPage,max,mDataBytes,mZero,macDirectory,macDirectoryWords,macBig] {
    [mPos] mPos[0] = 0;
    // MH_MAGIC_64, ARM64, subtype, MH_EXECUTE, 12 commands, 672 bytes, flags, reserved.
    [mRaw] mRaw("cffaedfe 0c000001 00000000 02000000 0c000000 a0020000 85002000 00000000");
    [] var base = 4294967296;
    [mPage] var text = mPage[0];
    [macPage,mDataBytes,mZero,max,dataFile] var vmSize = max(macPage(mDataBytes[0]+mZero[0]),dataFile);
    [] var i = 0;
    [i] while (i<4) {
        [] var commandSize = 0;
        [i] if (i==0) {
            [macSegmentFields,macFields,base] commandSize = macSegmentFields(macFields,0,base,0,0,0,0);
        } else {
            [i] if (i==1) {
                [macSegmentFields,macFields,base,text] commandSize = macSegmentFields(macFields,base,text,0,text,5,1);
            } else {
                [i] if (i==2) {
                    [macSegmentFields,macFields,base,text,vmSize,dataFile] commandSize = macSegmentFields(macFields,base+text,vmSize,text,dataFile,3,0);
                } else {
                    [macSegmentFields,macFields,base,text,vmSize,macPage,sigSize,signature] commandSize = macSegmentFields(macFields,base+text+vmSize,macPage(sigSize),signature,sigSize,1,0);
                }
            }
        }
        [mDword] mDword(25);
        [mDword,commandSize] mDword(commandSize);
        [mRaw,macSegmentName,i] mRaw(macSegmentName(i));
        [] var j = 0;
        [j] while (j<12) {
            [mDword,macFields,j] mDword(macFields[j]);
            [j] j = j+1;
        }
        [i] if (i==1) {
            // __text in __TEXT, at 2^32 + 4096. The size is below 2 MiB.
            [mRaw] mRaw("5f5f7465 78740000 00000000 00000000 5f5f5445 58540000 00000000 00000000 00100000 01000000");
            [mDword,codeSize] mDword(codeSize);
            // Upper size, offset, alignment, relocation fields, flags and reserved.
            [mRaw] mRaw("00000000 00100000 02000000 00000000 00000000 00040080 00000000 00000000 00000000");
        }
        [i] i = i+1;
    }
    // LC_LOAD_DYLINKER, /usr/lib/dyld.
    [mRaw] mRaw("0e000000 20000000 0c000000 2f757372 2f6c6962 2f64796c 64000000 00000000");
    [macLaunch,macFields] macLaunch(macFields);
    [] i = 0;
    [i] while (i<12) {
        [mDword,macFields,i] mDword(macFields[i]);
        [i] i = i+1;
    }

    // LC_LOAD_DYLIB, /usr/lib/libSystem.B.dylib. The following
    // LC_DYLD_INFO_ONLY has ten zero fields. LC_SYMTAB is empty.
    [mRaw] mRaw("0c000000 38000000 18000000 02000000 00000100 00000100 2f757372 2f6c6962 2f6c6962 53797374 656d2e42 2e64796c 69620000 00000000 22000080 30000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 02000000 18000000");
    [mDword,signature] mDword(signature);
    [mDword] mDword(0);
    [mDword,signature] mDword(signature);
    // Empty string table, empty LC_DYSYMTAB, LC_CODE_SIGNATURE.
    [mRaw] mRaw("00000000 0b000000 50000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 00000000 1d000000 10000000");
    [mDword,signature] mDword(signature);
    [mDword,sigSize] mDword(sigSize);

    // Fill the signature metadata outside the signed pages. Emit
    // page digests only after all data and relocation writes.
    [mPos,signature] mPos[0] = signature;
    [macDirectory,macDirectoryWords,signature,sigSize] macDirectory(macDirectoryWords,signature,sigSize);
    [] i = 0;
    [i] while (i<16) {
        [mDword,macBig,macDirectoryWords,i] mDword(macBig(macDirectoryWords[i]));
        [i] i = i+1;
    }
    [mPos,signature] mPos[0] = signature+96;
    [mDword,macBig,text] mDword(macBig(text));
    // Executable segment flag, then the NUL-terminated org.codelang.macosx identifier.
    [mRaw] return mRaw("00000000 00000001 6f72672e 636f6465 6c616e67 2e6d6163 6f737800");
}

buffer macPairs[64];
buffer macK[64];
buffer macState[8];
buffer macW[64];

unverified proc macBlock() uses [macState,macW,macK,macXor,macRotate,macAddFour,macPairs,macRound] {
    [] var i = 0;
    // The first round key is nonzero once both tables are initialized.
    [macK] if (!macK[0]) {
        [i] while (i<64) {
            [macRound,macPairs,i,macK] macRound(macPairs[i,1],macK[i,1],
                "428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2",i,9*i);
            [i] i = i+1;
        }
    }
    [] i = 16;
    [i] while (i<64) {
        [macW,i] var x = macW[i-15];
        [macW,i] var y = macW[i-2];
        [macW,i,macPairs,macXor,macRotate,x,y] macW[i] = (macW[i-16]+
            macXor(macPairs,macXor(macPairs,macRotate(x,128),macRotate(x,262144)),x/8)+macW[i-7]+
            macXor(macPairs,macXor(macPairs,macRotate(y,131072),macRotate(y,524288)),y/1024))%4294967296;
        [i] i = i+1;
    }
    [macState] var a = macState[0];
    [macState] var b = macState[1];
    [macState] var c = macState[2];
    [macState] var d = macState[3];
    [macState] var e = macState[4];
    [macState] var f = macState[5];
    [macState] var g = macState[6];
    [macState] var h = macState[7];
    [] i = 0;
    [i] while (i<64) {
        [macPairs,macXor,macRotate,a] var big0 = macXor(macPairs,macXor(macPairs,macRotate(a,4),macRotate(a,8192)),macRotate(a,4194304));
        // x+y = (x xor y) + 2*(x and y).
        [macPairs,a,b,c,macXor] var majority = (a+b+c-macXor(macPairs,macXor(macPairs,a,b),c))/2;
        [h,macPairs,f,g,macXor,macRotate,e,macK,i,macW] var t = h+
            macXor(macPairs,macXor(macPairs,macRotate(e,64),macRotate(e,2048)),macRotate(e,33554432))+
            (f+g+macXor(macPairs,e,g)-macXor(macPairs,e,f))/2+macK[i]+macW[i];
        [g] h = g;
        [f] g = f;
        [e] f = e;
        [d,t] e = (d+t)%4294967296;
        [c] d = c;
        [b] c = b;
        [a] b = a;
        [t,big0,majority] a = (t+big0+majority)%4294967296;
        [i] i = i+1;
    }
    [macAddFour,macState,a,b,c,d] macAddFour(macState[0,4],a,b,c,d);
    [macAddFour,macState,e,f,g,h] return macAddFour(macState[4,4],e,f,g,h);
}

unverified proc macHash(limit) uses [macInitialState,macState,macW,mImage,mImage2,macReadBig,macBlock,mDword,macBig,macPadding] {
    [] var start = 0;
    [start,limit] while (start<limit) {
        [macInitialState,macState] macInitialState(macState);
        [start] var p = start;
        [p,start] while (p<start+4160) {
            [] var j = 0;
            [j] while (j<16) {
                [p] var q = p%1048576;
                [p,start] if (p>=start+4096) {
                    [macW,j,macPadding] macW[j] = macPadding(j);
                } else {
                    [p] if (p<1048576) {
                        [macW,j,macReadBig,mImage,q] macW[j] = macReadBig(mImage[q,4]);
                    } else {
                        [macW,j,macReadBig,mImage2,q] macW[j] = macReadBig(mImage2[q,4]);
                    }
                }
                [p] p = p+4;
                [j] j = j+1;
            }
            [macBlock] macBlock();
        }
        [] var i = 0;
        [i] while (i<8) {
            [mDword,macBig,macState,i] mDword(macBig(macState[i]));
            [i] i = i+1;
        }
        [start] start = start+4096;
    }
    [] return 0;
}

unverified proc mLink() uses [mNext,mPos,mPage,mDataBytes,mPatch,macHeader,macPage,macSignatureBytes,mError,mValueCount,mValues,mByte,byte,len,macDataFile,macHash] {
    [mPos] var codeSize = mPos[0]-4096;
    [mNext,codeSize] if (mNext[0]<80000 || codeSize<=0) {
        [mError] return mError("empty or already linked image");
    }
    [mNext] mNext[0] = -1;
    [mPage,macPage,mPos] mPage[0] = macPage(mPos[0]);
    [macDataFile,mDataBytes] var dataFile = macDataFile(mDataBytes);
    [mPage,dataFile] var signature = mPage[0]+dataFile;
    [macSignatureBytes,signature] var sigSize = macSignatureBytes(signature);
    [sigSize] if (!sigSize) { [mError] return mError("image too large"); }
    [mPatch] mPatch();
    [macHeader,codeSize,dataFile,signature,sigSize] macHeader(codeSize,dataFile,signature,sigSize);
    [mPos,mPage] mPos[0] = mPage[0];
    [] var i = 0;
    [i,mValueCount] while (i<mValueCount[0]) {
        [mValues,i] var text = mValues[i];
        [] var j = 0;
        [len,text,j] while (j<len(text)) {
            [byte,mByte,text,j] mByte(byte(text,j));
            [j] j = j+1;
        }
        [mByte] mByte(0);
        [i] i = i+1;
    }
    [mPos,signature] mPos[0] = signature+128;
    [macHash,signature] macHash(signature);
    [mPos,signature,sigSize] if (mPos[0]!=signature+sigSize) { [mError] return mError("invalid signature size"); }
    [mPos] return mPos[0];
}

// Mach-O VM segments use 16 KiB pages. The CodeDirectory separately covers
// 4 KiB slots. Every slot is full because __LINKEDIT starts on a VM page.
intent MacPage<i64>(n:0..4294967295) -> 0..4294967296 {
    uses [];
    ensures result == (n+16383)/16384*16384;
}
fn macPage implements MacPage {
    return [n] = (n+16383)/16384*16384;
}

intent MacSignatureBytes(offset:0..2097152) -> 128..16512 {
    uses [];
    ensures result == 128+32*(offset/4096);
}
fn macSignatureBytes implements MacSignatureBytes {
    return [offset] = 128+32*(offset/4096);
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

unverified proc macText(s) uses [len,byte,mByte] {
    [] var i = 0;
    [i,len,s] while (i<len(s)) {
        [mByte,byte,s,i] mByte(byte(s,i));
        [i] i = i+1;
    }
    [mByte] return mByte(0);
}

buffer macFields[12];
unverified proc macSegment(segmentName,vm,memory,offset,fileSize,protection,sections) uses [mDword,macSegmentFields,macFields,mPos,macText] {
    [mDword] mDword(25);
    [macSegmentFields,macFields,vm,memory,offset,fileSize,protection,sections]
        var commandSize = macSegmentFields(macFields,vm,memory,offset,fileSize,protection,sections);
    [mDword,commandSize] mDword(commandSize);
    [mPos] var nameOffset = mPos[0];
    [macText,segmentName] macText(segmentName);
    [mPos,nameOffset] mPos[0] = nameOffset+16;
    [] var i = 0;
    [i] while (i<12) {
        [mDword,macFields,i] mDword(macFields[i]);
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc macHeader(codeSize,dataFile,vmSize,signature,sigSize) uses [mPos,mDword,macLaunch,macFields,macSegment,macText,mPage,macPage] {
    [mPos] mPos[0] = 0;
    [mDword] mDword(4277009103);
    [mDword] mDword(16777228);
    [mDword] mDword(0);
    [mDword] mDword(2);
    [mDword] mDword(12);
    [mDword] mDword(672);
    [mDword] mDword(2097285);
    [mDword] mDword(0);
    [] var base = 4294967296;
    [mPage] var text = mPage[0];
    [macSegment,base] macSegment("__PAGEZERO",0,base,0,0,0,0);
    [macSegment,base,text] macSegment("__TEXT",base,text,0,text,5,1);
    [macText] macText("__text");
    [mPos] mPos[0] = 192;
    [macText] macText("__TEXT");
    [mPos] mPos[0] = 208;
    // __text address = 2^32 + 4096. The size is below 2 MiB.
    [mDword] mDword(4096);
    [mDword] mDword(1);
    [mDword,codeSize] mDword(codeSize);
    [mDword] mDword(0);
    [mDword] mDword(4096);
    [mDword] mDword(2);
    [mPos] mPos[0] = 240;
    [mDword] mDword(2147484672);
    [mPos] mPos[0] = 256;
    [macSegment,base,text,vmSize,dataFile] macSegment("__DATA",base+text,vmSize,text,dataFile,3,0);
    [macSegment,base,text,vmSize,macPage,sigSize,signature] macSegment("__LINKEDIT",base+text+vmSize,macPage(sigSize),signature,sigSize,1,0);

    // LC_LOAD_DYLINKER, LC_BUILD_VERSION (macOS 11), LC_MAIN.
    [mDword] mDword(14);
    [mDword] mDword(32);
    [mDword] mDword(12);
    [macText] macText("/usr/lib/dyld");
    [mPos] mPos[0] = 432;
    [macLaunch,macFields] macLaunch(macFields);
    [] var i = 0;
    [i] while (i<12) {
        [mDword,macFields,i] mDword(macFields[i]);
        [i] i = i+1;
    }

    // LC_LOAD_DYLIB for process startup.
    [mDword] mDword(12);
    [mDword] mDword(56);
    [mDword] mDword(24);
    [mDword] mDword(2);
    [mDword] mDword(65536);
    [mDword] mDword(65536);
    [macText] macText("/usr/lib/libSystem.B.dylib");

    // All addresses are PC-relative. Explicitly describe empty dyld
    // fixups and symbol tables so older dyld versions do not attempt
    // to walk missing legacy relocation records.
    [mPos] mPos[0] = 536;
    [mDword] mDword(2147483682); // LC_DYLD_INFO_ONLY
    [mDword] mDword(48);
    [mPos] mPos[0] = 584;
    [mDword] mDword(2); // LC_SYMTAB
    [mDword] mDword(24);
    [mDword,signature] mDword(signature);
    [mDword] mDword(0);
    [mDword,signature] mDword(signature);
    [mDword] mDword(0);
    [mDword] mDword(11); // LC_DYSYMTAB
    [mDword] mDword(80);
    [mPos] mPos[0] = 688;
    [mDword] mDword(29); // LC_CODE_SIGNATURE
    [mDword] mDword(16);
    [mDword,signature] mDword(signature);
    [mDword,sigSize] return mDword(sigSize);
}

// SHA-256 for the ad hoc signature. All state and schedule words are
// nonnegative 32-bit residues. A byte lookup implements exclusive or.
buffer macBytes[65536];
buffer macState[8];
buffer macK[64];
buffer macW[64];

unverified proc macTables() uses [macBytes,macK,byte] {
    [] var i = 1;
    [i] while (i<65536) {
        [macBytes,i] macBytes[i] = 2*macBytes[i/512*256+i%256/2]+(i/256+i)%2;
        [i] i = i+1;
    }
    [] var constants = "428a2f9871374491b5c0fbcfe9b5dba53956c25b59f111f1923f82a4ab1c5ed5d807aa9812835b01243185be550c7dc372be5d7480deb1fe9bdc06a7c19bf174e49b69c1efbe47860fc19dc6240ca1cc2de92c6f4a7484aa5cb0a9dc76f988da983e5152a831c66db00327c8bf597fc7c6e00bf3d5a7914706ca63511429296727b70a852e1b21384d2c6dfc53380d13650a7354766a0abb81c2c92e92722c85a2bfe8a1a81a664bc24b8b70c76c51a3d192e819d6990624f40e3585106aa07019a4c1161e376c082748774c34b0bcb5391c0cb34ed8aa4a5b9cca4f682e6ff3748f82ee78a5636f84c878148cc7020890befffaa4506cebbef9a3f7c67178f2";
    [] i = 0;
    [i] while (i<512) {
        [byte,constants,i] var c = byte(constants,i);
        [macK,i,c] macK[i/8] = 16*macK[i/8]+c-(c<58 ? 48 : 87);
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc macXor(x,y) uses [macBytes] {
    [macBytes,x,y] return macBytes[x%256*256+y%256]+256*macBytes[x/256%256*256+y/256%256]
        +65536*macBytes[x/65536%256*256+y/65536%256]+16777216*macBytes[x/16777216*256+y/16777216];
}

unverified proc macBlock() uses [macState,macW,macK,macXor,macRotate] {
    [] var i = 16;
    [i] while (i<64) {
        [macW,i] var x = macW[i-15];
        [macW,i] var y = macW[i-2];
        [macXor,macRotate,x] var s0 = macXor(macXor(macRotate(x,128),macRotate(x,262144)),x/8);
        [macXor,macRotate,y] var s1 = macXor(macXor(macRotate(y,131072),macRotate(y,524288)),y/1024);
        [macW,i,s0,s1] macW[i] = (macW[i-16]+s0+macW[i-7]+s1)%4294967296;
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
        [macXor,macRotate,e] var big1 = macXor(macXor(macRotate(e,64),macRotate(e,2048)),macRotate(e,33554432));
        [macXor,macRotate,a] var big0 = macXor(macXor(macRotate(a,4),macRotate(a,8192)),macRotate(a,4194304));
        // x+y = (x xor y) + 2*(x and y).
        [f,g,macXor,e] var choose = (f+g+macXor(e,g)-macXor(e,f))/2;
        [a,b,c,macXor] var majority = (a+b+c-macXor(macXor(a,b),c))/2;
        [h,big1,choose,macK,i,macW] var t = h+big1+choose+macK[i]+macW[i];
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
    [macState,a] macState[0] = (macState[0]+a)%4294967296;
    [macState,b] macState[1] = (macState[1]+b)%4294967296;
    [macState,c] macState[2] = (macState[2]+c)%4294967296;
    [macState,d] macState[3] = (macState[3]+d)%4294967296;
    [macState,e] macState[4] = (macState[4]+e)%4294967296;
    [macState,f] macState[5] = (macState[5]+f)%4294967296;
    [macState,g] macState[6] = (macState[6]+g)%4294967296;
    [macState,h] macState[7] = (macState[7]+h)%4294967296;
    [] return 0;
}

unverified proc macHash(start) uses [macInitialState,macState,macW,mImage,mImage2,macReadBig,macBlock,mDword,macBig] {
    [macInitialState,macState] macInitialState(macState);
    [start] var p = start;
    [p,start] while (p<start+4096) {
        [] var j = 0;
        [j] while (j<16) {
            [p] var q = p%1048576;
            [p] if (p<1048576) {
                [macW,j,macReadBig,mImage,q] macW[j] = macReadBig(mImage[q,4]);
            } else {
                [macW,j,macReadBig,mImage2,q] macW[j] = macReadBig(mImage2[q,4]);
            }
            [p] p = p+4;
            [j] j = j+1;
        }
        [macBlock] macBlock();
    }
    // Final block: one high bit, zero padding, then 4096 * 8 bits.
    [macW] macW[0] = 2147483648;
    [] var i = 1;
    [i] while (i<15) {
        [macW,i] macW[i] = 0;
        [i] i = i+1;
    }
    [macW] macW[15] = 32768;
    [macBlock] macBlock();
    [] i = 0;
    [i] while (i<8) {
        [mDword,macBig,macState,i] mDword(macBig(macState[i]));
        [i] i = i+1;
    }
    [] return 0;
}

buffer macDirectoryWords[16];

// Single embedded CodeDirectory v0x20400. All fields are big endian.
// The identifier is independent of the destination path and generation.
unverified proc macSign(offset,sigSize) uses [mPos,macDirectory,macDirectoryWords,mDword,macBig,mPage,macText,macTables,macHash] {
    [mPos,offset] mPos[0] = offset;
    [macDirectory,macDirectoryWords,offset,sigSize] macDirectory(macDirectoryWords,offset,sigSize);
    [] var i = 0;
    [i] while (i<16) {
        [mDword,macBig,macDirectoryWords,i] mDword(macBig(macDirectoryWords[i]));
        [i] i = i+1;
    }
    // The high words of the executable segment limit and flags are zero.
    [mPos,offset] mPos[0] = offset+96;
    [mDword,macBig,mPage] mDword(macBig(mPage[0]));
    [mDword] mDword(0);
    [mDword,macBig] mDword(macBig(1));
    [macText] macText("org.codelang.macosx");
    [macTables] macTables();
    [] var p = 0;
    [p,offset] while (p<offset) {
        [macHash,p] macHash(p);
        [p] p = p+4096;
    }
    [] return 0;
}

unverified proc mLink() uses [mNext,mPos,mPage,mDataBytes,mZero,mPatch,macHeader,macPage,macSignatureBytes,mError,mValueCount,mValues,macText,macSign] {
    [mPos] var codeSize = mPos[0]-4096;
    [mNext,codeSize] if (mNext[0]<80000 || codeSize<=0) {
        [mError] return mError("empty or already linked image");
    }
    [mNext] mNext[0] = -1;
    [mPage,macPage,mPos] mPage[0] = macPage(mPos[0]);
    [mDataBytes] mDataBytes[0] = (mDataBytes[0]+7)/8*8;
    [macPage,mDataBytes] var dataFile = macPage(mDataBytes[0] ? mDataBytes[0] : 1);
    [mPage,dataFile] var signature = mPage[0]+dataFile;
    [signature] if (signature>2097152) { [mError] return mError("image too large"); }
    [macSignatureBytes,signature] var sigSize = macSignatureBytes(signature);
    [signature,sigSize] if (signature+sigSize>2097152) { [mError] return mError("image too large"); }
    [macPage,mDataBytes,mZero] var vmSize = macPage(mDataBytes[0]+mZero[0]);
    [vmSize,dataFile] if (vmSize<dataFile) { [dataFile] vmSize = dataFile; }
    [mPatch] mPatch();
    [macHeader,codeSize,dataFile,vmSize,signature,sigSize] macHeader(codeSize,dataFile,vmSize,signature,sigSize);
    [mPos,mPage] mPos[0] = mPage[0];
    [] var i = 0;
    [i,mValueCount] while (i<mValueCount[0]) {
        [macText,mValues,i] macText(mValues[i]);
        [i] i = i+1;
    }
    [macSign,signature,sigSize] macSign(signature,sigSize);
    [mPos,signature,sigSize] if (mPos[0]!=signature+sigSize) { [mError] return mError("invalid signature size"); }
    [mPos] return mPos[0];
}

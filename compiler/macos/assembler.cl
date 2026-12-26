// Reuse the condition IDs of the existing lowering and runtime interface.
// AArch64 compares encode unsigned borrow as !C. Parity is unsupported.
intent A64Condition(cc:0..15) -> 0..15 {
    uses [];
    ensures result == (cc<2 ? cc+6 : cc<4 ? 5-cc : cc<6 ? cc-4 :
        cc<8 ? 15-cc : cc<10 ? cc-4 : cc<12 ? 15 : cc<14 ? 23-cc : 27-cc);
}
fn a64Condition implements A64Condition {
    return [cc] = cc<2 ? cc+6 : cc<4 ? 5-cc : cc<6 ? cc-4 :
        cc<8 ? 15-cc : cc<10 ? cc-4 : cc<12 ? 15 : cc<14 ? 23-cc : 27-cc;
}

// ADRP uses signed page deltas in units of 4096 bytes, independent of
// the Mach-O segment alignment. immlo is in bits 30:29, immhi in 23:5.
intent A64Page<i64>(disp:-1048576..1048575, reg:0..30) -> 0..4294967295 {
    uses [];
    ensures result == 2415919104 + (disp+2097152)%4*536870912
         + (disp+2097152)%2097152/4*32 + reg;
}
fn a64Page implements A64Page {
    return [disp,reg] = 2415919104 + (disp+2097152)%4*536870912
         + (disp+2097152)%2097152/4*32 + reg;
}

// Both B/BL and B.cond measure words from the instruction itself.
intent A64Branch<i64>(disp:-524288..524287, kind:0..15) -> 0..4294967295 {
    uses [];
    requires kind>=14 || (disp>=-262144 && disp<262144);
    ensures result == (kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864);
}
fn a64Branch implements A64Branch {
    return [disp,kind] = kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864;
}

// Shared operand conventions: move, compare, test, add and subtract.
// ADDS and SUBS leave signed overflow available for the following guard.
// A negative result rejects an unknown opcode before emission.
intent A64Register<i64>(opcode:0..255, dst:0..30, src:0..30) -> -1..4294967295 {
    uses [];
    ensures result == (opcode==137 ? 2852127712+65536*src+dst :
        opcode==57 ? 3942645791+65536*src+32*dst :
        opcode==133 ? 3925868575+65536*src+32*dst :
        opcode==1 ? 2868903936+65536*src+33*dst :
        opcode==41 ? 3942645760+65536*src+33*dst : -1);
}
proc a64Register implements A64Register {
    [src] var rm = 65536*src;
    [opcode] if (opcode==137) { [rm,dst] return 2852127712+rm+dst; }
    [opcode] if (opcode==57) { [rm,dst] return 3942645791+rm+32*dst; }
    [opcode] if (opcode==133) { [rm,dst] return 3925868575+rm+32*dst; }
    [opcode] if (opcode==1) { [rm,dst] return 2868903936+rm+33*dst; }
    [opcode] if (opcode==41) { [rm,dst] return 3942645760+rm+33*dst; }
    [] return -1;
}

intent A64AddressKind(opcode:0..255, reg:0..30) -> -1..126 {
    uses [];
    ensures result == (opcode==141 ? 32+reg : opcode==139 ? 64+reg : opcode==137 ? 96+reg : -1);
}
fn a64AddressKind implements A64AddressKind {
    return [opcode,reg] = opcode==141 ? 32+reg : opcode==139 ? 64+reg : opcode==137 ? 96+reg : -1;
}

// Keep 7 bits for the kind and 18 for the symbol. A branch needs
// one aligned instruction. An ADRP pair must fit both words.
intent A64Relocation<i64>(p:0..2097152, label:-9223372036854775808..9223372036854775807,
                          kind:0..126) -> -1..70368744177663 {
    uses [];
    requires kind<16 || (kind>=32 && kind%32!=31);
    ensures result == (label<0 || label>=262144 || p%4!=0 ||
        p>(kind<16 ? 2097148 : 2097144) ? -1 : (p*262144+label)*128+kind);
}
proc a64Relocation implements A64Relocation {
    [label,p,kind] if (label<0 || label>=262144 || p%4!=0 ||
        p>(kind<16 ? 2097148 : 2097144)) { [] return -1; }
    [p,label,kind] return (p*262144+label)*128+kind;
}

// The ADRP destination is also the base of the following instruction.
// A store cannot clobber its source. For STR X16 choose X17 instead.
intent A64Base<i64>(kind:32..126) -> 0..30 {
    uses [];
    requires kind%32!=31;
    ensures result == (kind<96 ? kind%32 : kind==112 ? 17 : 16);
}
fn a64Base implements A64Base {
    return [kind] = kind<96 ? kind%32 : kind==112 ? 17 : 16;
}

// ADD uses an unscaled offset. LDR and STR encode units of eight bytes.
intent A64PageUse<i64>(kind:32..126, pageOff:0..4095) -> 0..4294967295 {
    uses [A64Base];
    requires kind%32!=31 && (kind<64 || pageOff%8==0);
    ensures result == (kind<64 ? 2432696320+pageOff*1024 :
        (kind<96 ? 4181721088 : 4177526784)+pageOff*128)
        + (kind<96 ? kind%32 : kind==112 ? 17 : 16)*32 + kind%32;
}
fn a64PageUse implements A64PageUse {
    let inst [kind,pageOff] = kind<64 ? 2432696320+pageOff*1024 :
        (kind<96 ? 4181721088 : 4177526784)+pageOff*128;
    return [inst,a64Base,kind] = inst+a64Base(kind)*32+kind%32;
}

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"macos-arm64",msg);
}

unverified proc mInit(platform) uses [mNext,mPos,mError] {
    [mNext,platform] if (mNext[0] || platform!=2) { [mError] return mError("invalid initialization"); }
    [mNext] mNext[0] = 80000;
    [mPos] mPos[0] = 4096;
    [] return 0;
}

// MOVZ or MOVN initializes all four lanes. Replace only differing lanes
// with MOVK. Taking the one's complement avoids negating INT64_MIN.
unverified proc mImm(reg,value) uses [mDword] {
    [value] var v = value<0 ? -1-value : value;
    [value] var base = value<0 ? 2457862144 : 3531603968;
    [] var shift = 0;
    [v,base] while (v || base!=4068474880) {
        [v] var half = v%65536;
        [half,v] if (half || !v) {
            [base,value] if (base==4068474880 && value<0) { [half] half = 65535-half; }
            [mDword,base,reg,half,shift] mDword(base+reg+32*half+shift);
            [] base = 4068474880;
        }
        [v] v = v/65536;
        [shift] shift = shift+2097152;
    }
    [] return 0;
}

unverified proc mRR(opcode,dst,src) uses [a64Register,mError,mDword] {
    [a64Register,opcode,dst,src] var word = a64Register(opcode,dst,src);
    [word] if (word<0) { [mError] return mError("unsupported register operation"); }
    [mDword,word] return mDword(word);
}

// Every argument and temporary occupies a 16-byte stack slot. SP stays
// aligned even when an earlier operand is live across another call.
unverified proc mPush(reg) uses [mDword] {
    [mDword,reg] return mDword(4162785248+reg);
}
unverified proc mPop(reg) uses [mDword] {
    [mDword,reg] return mDword(4165011424+reg);
}

// One record holds the instruction offset, symbol and relocation kind.
// 0..13 are condition codes, 14 is B, 15 is BL. ADRP pairs encode
// address/load/store as 32/64/96 plus the register number.
unverified proc mRel(label,kind) uses [mPos,a64Relocation,mRefs,mRefCount,mError] {
    [mPos] var p = mPos[0];
    [a64Relocation,p,label,kind] var ref = a64Relocation(p,label,kind);
    [ref] if (ref<0) { [mError] return mError("invalid instruction offset or symbol"); }
    [mRefs,mRefCount,ref] mRefs[mRefCount[0]] = ref;
    [mRefCount] mRefCount[0] = mRefCount[0]+1;
    [mPos,p,kind] mPos[0] = p+(kind<16 ? 4 : 8);
    [] return 0;
}

unverified proc mRip(opcode,reg,label) uses [a64AddressKind,mRel,mError] {
    [a64AddressKind,opcode,reg] var kind = a64AddressKind(opcode,reg);
    [kind,mError,mRel,label] return kind<0 ? mError("invalid address operation") : mRel(label,kind);
}

unverified proc mJump(label) uses [mRel] {
    [mRel,label] return mRel(label,14);
}

unverified proc mCall(label) uses [mRel] {
    [mRel,label] return mRel(label,15);
}

// A conditional branch reaches only +/-1 MiB. For a possible distant
// destination, branch over a full-range B on the inverse condition.
unverified proc mIf(cc,label) uses [a64Condition,mSymbols,mPos,mRel,mDword,mJump,mError] {
    [a64Condition,cc] var cond = a64Condition(cc);
    [cond] if (cond==15) { [mError] return mError("unsupported condition"); }
    [mSymbols,label] var sym = mSymbols[label];
    [sym,mPos] if (sym ? sym/4>=mPos[0]-1048576 : mPos[0]>=1048576) {
        [mRel,label,cond] return mRel(label,cond);
    }
    [mDword,cond] mDword(1409286208+cond+1-2*(cond%2));
    [mJump,label] return mJump(label);
}

unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mPutWord,mError,a64Branch,a64Page,a64Base,a64PageUse] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/33554432;
        [ref] var kind = ref%128;
        [mSymbols,ref] var sym = mSymbols[ref/128%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [kind] if (kind<16) {
            [sym] if (sym%4!=1 || sym/4%4) { [mError] return mError("invalid branch destination"); }
            [mPutWord,p,a64Branch,sym,kind] mPutWord(p,a64Branch((sym/4-p)/4,kind));
        } else {
            [sym,mPage,mDataBytes] var address = sym/4 + (sym%4==1 ? 0 : mPage[0]+(sym%4==2 ? mDataBytes[0] : 0));
            [a64Base,kind] var rn = a64Base(kind);
            [mPutWord,p,a64Page,address,rn] mPutWord(p,a64Page(address/4096-p/4096,rn));
            [address] var pageOff = address%4096;
            [kind,pageOff] if (kind>=64 && pageOff%8) { [mError] return mError("unaligned load or store"); }
            [mPutWord,p,a64PageUse,kind,pageOff] mPutWord(p+4,a64PageUse(kind,pageOff));
        }
        [i] i = i+1;
    }
    [] return 0;
}

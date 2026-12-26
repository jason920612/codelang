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

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"macos-arm64",msg);
}

unverified proc mInit(platform) uses [mNext,mPos,mBias,mError] {
    [mNext,platform] if (mNext[0] || platform!=2) { [mError] return mError("invalid initialization"); }
    [mNext] mNext[0] = 80000;
    [mPos] mPos[0] = 4096;
    [mBias] mBias[0] = 0;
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

// Shared operand conventions: move, compare, test, add and subtract.
// ADDS and SUBS leave signed overflow available for the following guard.
unverified proc mRR(opcode,dst,src) uses [mDword,mError] {
    [src] var rm = src*65536;
    [opcode] if (opcode==137) { [mDword,rm,dst] return mDword(2852127712+rm+dst); }
    [opcode] if (opcode==57 || opcode==133) {
        [mDword,opcode,rm,dst] return mDword((opcode==57 ? 3942645791 : 3925868575)+rm+32*dst);
    }
    [opcode] if (opcode!=1 && opcode!=41) { [mError] return mError("unsupported register operation"); }
    [mDword,opcode,rm,dst] return mDword((opcode==1 ? 2868903936 : 3942645760)+rm+33*dst);
}

// Every argument and temporary occupies a 16-byte stack slot. SP stays
// aligned even when an earlier operand is live across another call.
unverified proc mPush(reg) uses [mDword] {
    [mDword,reg] return mDword(4162785248+reg);
}
unverified proc mPop(reg) uses [mDword] {
    [mDword,reg] return mDword(4165011424+reg);
}

// CSET X0,cond aliases CSINC X0,XZR,XZR,!cond.
unverified proc mBool(cc) uses [mDword,a64Condition,mError] {
    [a64Condition,cc] var cond = a64Condition(cc);
    [cond] if (cond==15) { [mError] return mError("unsupported condition"); }
    [mDword,cond] return mDword(2594113504+(cond+1-2*(cond%2))*4096);
}

// One record holds the instruction offset, symbol and relocation kind.
// 0..13 are condition codes, 14 is B, 15 is BL. ADRP pairs encode
// address/load/store as 32/64/96 plus the register number.
unverified proc mRel(label,kind) uses [mPos,mRefs,mRefCount,mError] {
    [mPos] var p = mPos[0];
    [kind] var end = kind<16 ? 4 : 8;
    [label,p,end] if (label<0 || label>=262144 || p%4 || p>2097152-end) {
        [mError] return mError("invalid instruction offset or symbol");
    }
    [mRefs,mRefCount,p,label,kind] mRefs[mRefCount[0]] = (p*262144+label)*128+kind;
    [mRefCount] mRefCount[0] = mRefCount[0]+1;
    [mPos,p,end] mPos[0] = p+end;
    [] return 0;
}

unverified proc mRip(opcode,reg,label) uses [mRel,mError] {
    [opcode,reg] if ((opcode!=141 && opcode!=139 && opcode!=137) || reg<0 || reg>30) {
        [mError] return mError("invalid address operation");
    }
    [mRel,opcode,reg,label] return mRel(label,(opcode==141 ? 32 : opcode==139 ? 64 : 96)+reg);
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

unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mPutWord,mError,a64Branch,a64Page] {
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
            [kind] var reg = kind%32;
            // A store must preserve its input. Only it needs a scratch register.
            [kind,reg] var rn = kind<96 ? reg : reg==16 ? 17 : 16;
            [mPutWord,p,a64Page,address,rn] mPutWord(p,a64Page(address/4096-p/4096,rn));
            [address] var pageOff = address%4096;
            [kind,pageOff] if (kind>=64 && pageOff%8) { [mError] return mError("unaligned load or store"); }
            [kind,pageOff] var inst = kind<64 ? 2432696320+pageOff*1024 :
                (kind<96 ? 4181721088 : 4177526784)+pageOff*128;
            [mPutWord,p,inst,rn,reg] mPutWord(p+4,inst+rn*32+reg);
        }
        [i] i = i+1;
    }
    [] return 0;
}

// Normalize before extracting bytes. In particular this never negates INT64_MIN.
intent MachineWord<i64>(x:-9223372036854775808..9223372036854775807) -> 0..4294967295 {
    uses [];
    ensures result == (x%4294967296+4294967296)%4294967296;
}
fn mWord implements MachineWord {
    return [x] = (x%4294967296+4294967296)%4294967296;
}

// Emit code in place at its final file offset. The PE text RVA is 7168
// bytes above that offset. In ELF the two coordinates coincide.
buffer mWindows[1];
buffer mImage[1048576];
buffer mImage2[1048576];
buffer mPos[1];
buffer mBias[1];
buffer mNext[1];
buffer mSymbols[262144];
buffer mRefs[524288];
buffer mRefCount[1];
buffer mZero[1];
buffer mLiteral[65536];
buffer mValues[65536];
buffer mValueCount[1];
buffer mDataBytes[1];
buffer mPage[1];

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"amd64",msg);
}

unverified proc mInit(windows) uses [mNext,mWindows,mImports,mPos,mBias,mError] {
    [mNext,windows] if (mNext[0] || windows<0 || windows>1) { [mError] return mError("invalid initialization"); }
    [mNext] mNext[0] = 80000;
    [mWindows,windows] mWindows[0] = windows;
    [windows] if (windows) { [mImports] mImports(); }
    [mPos,windows] mPos[0] = windows ? 1024 : 4096;
    [mBias,windows] mBias[0] = windows ? 7168 : 0;
    [] return 0;
}

unverified proc mByte(x) uses [mPos,mImage,mImage2,mError] {
    [mPos] var p = mPos[0];
    [x,p] if (x<0 || x>255 || p<0 || p>=2097152) { [mError] return mError("invalid byte or image too large"); }
    [p] if (p<1048576) { [mImage,p,x] mImage[p] = x; }
    else { [mImage2,p,x] mImage2[p-1048576] = x; }
    [mPos,p] mPos[0] = p+1;
    [] return 0;
}

unverified proc mDword(x) uses [mWord,mByte] {
    [mWord,x] var v = mWord(x);
    [mByte,v] mByte(v%256);
    [mByte,v] mByte(v/256%256);
    [mByte,v] mByte(v/65536%256);
    [mByte,v] return mByte(v/16777216);
}

unverified proc mPutWord(p,x) uses [mPos,mDword] {
    [mPos] var saved = mPos[0];
    [mPos,p] mPos[0] = p;
    [mDword,x] mDword(x);
    [mPos,saved] mPos[0] = saved;
    [] return 0;
}

unverified proc mRaw(hex) uses [byte,len,mByte,mError] {
    [] var i = 0;
    [] var half = -1;
    [len,hex] var n = len(hex);
    [i,n] while (i<n) {
        [byte,hex,i] var c = byte(hex,i);
        [c] if (c!=32 && (c<9 || c>13)) {
            [c] var d = c>=48 && c<=57 ? c-48 : (c>=97 && c<=102 ? c-87 : -1);
            [d] if (d<0) { [mError] return mError("invalid hex"); }
            [half] if (half<0) { [d] half = d; }
            else { [mByte,half,d] mByte(16*half+d); [] half = -1; }
        }
        [i] i = i+1;
    }
    [half] if (half>=0) { [mError] return mError("incomplete hex"); }
    [] return 0;
}

unverified proc mImm(reg,value) uses [regBytes,mByte,mWord,mDword] {
    [regBytes,reg] var regRow = regBytes(reg);
    [mByte,regRow] mByte(regRow/4294967296%256);
    [value] if (value>=-2147483648 && value<=2147483647) {
        [mByte] mByte(199);
        [mByte,regRow] mByte(regRow/16777216%256);
        [mDword,value] return mDword(value);
    }
    [mByte,regRow] mByte(regRow/65536%256);
    [mDword,value] mDword(value);
    [mDword,value,mWord] return mDword((value-mWord(value))/4294967296);
}

unverified proc mRR(opcode,dst,src) uses [pairBytes,mByte] {
    [pairBytes,dst,src] var pair = pairBytes(dst,src);
    [mByte,pair] mByte(pair/256);
    [mByte,opcode] mByte(opcode);
    [mByte,pair] return mByte(pair%256);
}

unverified proc mRip(opcode,reg,label) uses [regBytes,mByte,mRel] {
    [regBytes,reg] var pair = regBytes(reg)/1099511627776;
    [mByte,pair] mByte(pair/256);
    [mByte,opcode] mByte(opcode);
    [mByte,pair] mByte(pair%256);
    [mRel,label] return mRel(label);
}

unverified proc mPush(reg) uses [stackPrefix,regBytes,mByte] {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [prefix] if (prefix) { [mByte,prefix] mByte(prefix); }
    [mByte,regBytes,reg] return mByte(regBytes(reg)/256%256);
}

unverified proc mPop(reg) uses [stackPrefix,regBytes,mByte] {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [prefix] if (prefix) { [mByte,prefix] mByte(prefix); }
    [mByte,regBytes,reg] return mByte(regBytes(reg)%256);
}

unverified proc mBool(cc) uses [mByte,conditionBytes,mRaw] {
    [mByte] mByte(15);
    [mByte,conditionBytes,cc] mByte(conditionBytes(cc)%256);
    [mRaw] return mRaw("c0 0f b6 c0");
}

unverified proc mIf(cc,label) uses [mByte,conditionBytes,mRel] {
    [mByte] mByte(15);
    [mByte,conditionBytes,cc] mByte(conditionBytes(cc)/256);
    [mRel,label] return mRel(label);
}

unverified proc mJump(label) uses [mByte,mRel] {
    [mByte] mByte(233);
    [mRel,label] return mRel(label);
}

unverified proc mCall(label) uses [mByte,mRel] {
    [mByte] mByte(232);
    [mRel,label] return mRel(label);
}

// Labels below 80000 are reserved for interned names and front-end IDs.
unverified proc mFresh() uses [mNext,mError] {
    [mNext] var id = mNext[0];
    [id] if (id<80000 || id>=262144) { [mError] return mError("label limit"); }
    [mNext,id] mNext[0] = id+1;
    [id] return id;
}

// Low two bits: 1 = code RVA, 2 = BSS offset, 3 = data offset.
// Zero is reserved for unresolved symbols, including forward references.
unverified proc mDefine(label,binding) uses [mSymbols,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]) { [mError] return mError("invalid or duplicate label"); }
    [mSymbols,label,binding] mSymbols[label] = binding;
    [] return 0;
}

unverified proc mMark(label) uses [mDefine,mPos,mBias] {
    [mDefine,label,mPos,mBias] return mDefine(label,4*(mPos[0]+mBias[0])+1);
}

unverified proc mAlias(name,label) uses [mSymbols,mDefine,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]%4!=2) { [mError] return mError("invalid BSS alias"); }
    [mDefine,name,mSymbols,label] return mDefine(name,mSymbols[label]);
}

unverified proc mBss(nbytes) uses [mZero,mFresh,mDefine,mError] {
    [mZero] var base = (mZero[0]+7)/8*8;
    [base,nbytes] if (nbytes<=0 || nbytes>2147483647-base) { [mError] return mError("invalid BSS size"); }
    [mFresh] var id = mFresh();
    [mDefine,id,base] mDefine(id,base*4+2);
    [mZero,base,nbytes] mZero[0] = base+nbytes;
    [id] return id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mDefine,mFresh,len,mError] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [len,text] var n = len(text)+1;
    [n,mDataBytes] if (n>2097152-mDataBytes[0]) { [mError] return mError("literal data too large"); }
    [mFresh] var id = mFresh();
    [mDefine,id,mDataBytes] mDefine(id,4*mDataBytes[0]+3);
    [mDataBytes,n] mDataBytes[0] = mDataBytes[0]+n;
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,mValueCount,text] mValues[mValueCount[0]] = text;
    [mValueCount] mValueCount[0] = mValueCount[0]+1;
    [id] return id;
}

// Each fixup occupies four bytes in the image and one packed record here.
unverified proc mRel(label) uses [mPos,mRefs,mRefCount,mError] {
    [mPos] var p = mPos[0];
    [label,p] if (label<0 || label>=262144 || p>2097148) { [mError] return mError("invalid displacement"); }
    [mRefs,mRefCount,p,label] mRefs[mRefCount[0]] = p*262144+label;
    [mRefCount] mRefCount[0] = mRefCount[0]+1;
    [mPos,p] mPos[0] = p+4;
    [] return 0;
}

unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mBias,mPutWord,mError] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/262144;
        [mSymbols,ref] var sym = mSymbols[ref%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [sym,mPage,mDataBytes] var base = sym%4==1 ? 0 : mPage[0]+(sym%4==2 ? mDataBytes[0] : 0);
        [base,sym,p,mBias] var deltaBytes = base+sym/4-(p+mBias[0]+4);
        [deltaBytes] if (deltaBytes< -2147483648 || deltaBytes>2147483647) { [mError] return mError("displacement out of range"); }
        [mPutWord,p,deltaBytes] mPutWord(p,deltaBytes);
        [i] i = i+1;
    }
    [] return 0;
}

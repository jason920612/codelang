// Reserve exactly one anonymous label. The endpoint is a valid cursor,
// but cannot be handed out as an ID. Lower numbers belong to named labels.
intent MachineFresh(nextLabel[2]:0..2147483647) -> 80000..262143 {
    uses [];
    requires nextLabel[0]>=80000 && nextLabel[0]<262144;
    updates nextLabel[0] = nextLabel[0]+1;
    ensures result == nextLabel[0];
}
proc mFresh implements MachineFresh {
    [nextLabel] var id = nextLabel[0];
    [nextLabel,id] nextLabel[0] = id+1;
    [id] return id;
}

// Only an unresolved symbol may be bound. Tag 1 denotes code, 2 denotes
// BSS and 3 denotes data. Every offset must fit in 31 bits.
intent MachineDefine<i64>(cell[1]:0..8589934591, binding:1..8589934591) -> 0..0 {
    uses [];
    requires cell[0]==0 && binding%4!=0;
    updates cell[0] = binding;
    ensures result == 0;
}
proc mDefine implements MachineDefine {
    [cell,binding] cell[0] = binding;
    [] return 0;
}

// The remainder determines how much of the seven-byte padding is unused.
intent MachineAlignment<i64>(prior:0..2147483647, rounded:0..2147483648, tail:0..7) -> 1..1 {
    uses [];
    requires rounded+tail==prior+7;
    ensures result==1 && rounded>=prior && rounded<prior+8;
}
proc mAlignment implements MachineAlignment {
    [rounded,prior] assert rounded>=prior && rounded<prior+8;
    [] return 1;
}

// An ordinary size requests an anonymous symbol. Attach a name in the
// high bits to bind a reserved symbol directly, without a second label.
intent MachineBssKey<i64>(name:1..79999, nbytes:1..2147483647) -> 2147483649..171798691839999 {
    uses [];
    ensures result==name*2147483648+nbytes && result/2147483648==name && result%2147483648==nbytes;
}
proc mBssKey implements MachineBssKey {
    [name,nbytes] return name*2147483648+nbytes;
}

// Reject zero lengths and names from the anonymous namespace.
intent MachineNamed<i64>(name:0..262143, nbytes:0..2147483647) -> 0..171798691839999 {
    uses [MachineBssKey];
    ensures result==(name<1 || name>=80000 || nbytes<1 ? 0 : name*2147483648+nbytes);
}
proc mNamed implements MachineNamed {
    [name,nbytes] if (name<1 || name>=80000 || nbytes<1) { [] return 0; }
    [mBssKey,name,nbytes] return mBssKey(name,nbytes);
}

// The linker borrows one cell only. Zero is never a valid label.
// It gives an exhausted anonymous request an in-bounds, unchanged cell.
intent MachineBssSlot<i64>(cursors[2]:0..2147483647, request:0..171798691839999) -> 0..262143 {
    uses [];
    ensures result==(request>=2147483648 ? request/2147483648 :
        cursors[0]>=80000 && cursors[0]<262144 ? cursors[0] : 0);
}
fn mBssSlot implements MachineBssSlot {
    return [request,cursors] = request>=2147483648 ? request/2147483648 :
        cursors[0]>=80000 && cursors[0]<262144 ? cursors[0] : 0;
}

// cursors[0] is the next anonymous ID, cursors[1] the first unused byte.
// Bind the aligned BSS address once. Return an anonymous ID, zero for
// a name, or -1 on failure with both cursors and the binding preserved.
intent MachineReserve<i64>(cursors[2]:0..2147483647, symbolCell[1]:0..8589934591,
                           request:0..171798691839999) -> -1..262143 {
    uses [MachineAlignment,MachineDefine,MachineBssSlot,MachineFresh];
    updates cursors[0] = symbolCell[0]!=0 || request%2147483648<1 ||
        (cursors[1]+7)/8*8>2147483647-request%2147483648 ||
        request>=2147483648 || cursors[0]<80000 || cursors[0]>=262144 ?
        cursors[0] : cursors[0]+1;
    updates cursors[1] = symbolCell[0]!=0 || request%2147483648<1 ||
        (cursors[1]+7)/8*8>2147483647-request%2147483648 ||
        request<2147483648 && (cursors[0]<80000 || cursors[0]>=262144) ?
        cursors[1] : (cursors[1]+7)/8*8+request%2147483648;
    updates symbolCell[0] = symbolCell[0]!=0 || request%2147483648<1 ||
        (cursors[1]+7)/8*8>2147483647-request%2147483648 ||
        request<2147483648 && (cursors[0]<80000 || cursors[0]>=262144) ?
        symbolCell[0] : (cursors[1]+7)/8*8*4+2;
    ensures result==(symbolCell[0]!=0 || request%2147483648<1 ||
        (cursors[1]+7)/8*8>2147483647-request%2147483648 ||
        request<2147483648 && (cursors[0]<80000 || cursors[0]>=262144) ?
        -1 : request<2147483648 ? cursors[0] : 0);
}
proc mReserve implements MachineReserve {
    [request] var nbytes = request%2147483648;
    [cursors] var base = (cursors[1]+7)/8*8;
    [mAlignment,cursors,base] assert mAlignment(cursors[1],base,(cursors[1]+7)%8)==1;
    [base] assert base%8==0;
    [symbolCell,nbytes,base,mBssSlot,cursors,request] if (symbolCell[0]!=0 || nbytes==0 ||
            base>2147483647-nbytes || mBssSlot(cursors,request)==0) {
        [cursors] cursors[0] = cursors[0];
        [cursors] cursors[1] = cursors[1];
        [symbolCell] symbolCell[0] = symbolCell[0];
        [] return -1;
    }
    [cursors,base,nbytes] cursors[1] = base+nbytes;
    [mDefine,symbolCell,base] var ok = mDefine(symbolCell,base*4+2);
    [request] if (request<2147483648) {
        [mFresh,cursors] return mFresh(cursors);
    }
    [cursors] cursors[0] = cursors[0];
    [] return 0;
    proof { split request at 2147483648; }
}

// Borrow only the byte cursor and the named output binding. Keep a
// separate byte for LF outside [RDI,R15). LEA R15,[RDI+disp32] encodes
// the usable length in the same transition that reserves the storage.
// A zero packet reports a collision or overflow without either write.
intent MachineBegin<i64>(endPos[1]:0..2147483647, binding[1]:0..8589934591,
        window:20..65536) -> 0..144115188075855871 {
    uses [MachineAlignment,MachineDefine];
    updates endPos[0] = binding[0]!=0 || (endPos[0]+7)/8*8>2147483646-window ?
        endPos[0] : (endPos[0]+7)/8*8+window+1;
    updates binding[0] = binding[0]!=0 || (endPos[0]+7)/8*8>2147483646-window ?
        binding[0] : (endPos[0]+7)/8*8*4+2;
    ensures result==(binding[0]!=0 || (endPos[0]+7)/8*8>2147483646-window ? 0 :
        (4294967296+window)*16777216+12553548) &&
        (result==0 || result/72057594037927936==1 && result/16777216==4294967296+window && result%16777216==12553548);
}
proc mBegin implements MachineBegin {
    [endPos] var start = (endPos[0]+7)/8*8;
    [mAlignment,endPos,start] assert mAlignment(endPos[0],start,(endPos[0]+7)%8)==1;
    [start] assert start%8==0;
    [binding,start,window] if (binding[0]!=0 || start>2147483646-window) {
        [binding] binding[0]=binding[0];
        [endPos] endPos[0]=endPos[0];
        [] return 0;
    }
    [mDefine,binding,start] var status=mDefine(binding,start*4+2);
    [endPos,start,window] endPos[0]=start+window+1;
    [binding,endPos,window] assert binding[0]/4+window+1==endPos[0];
    [window] return (4294967296+window)*16777216+(191*65536+141*256+76);
}

// Keep the text lookup, output order, data cursor and label binding
// consistent. Length includes the terminating NUL even for empty text.
intent MachineInsertText<i64>(lookup[1]:0..262143, valueCell[1]:0..65535,
    items[1]:0..65536, dataBytes[1]:0..8388608, cursorCell[2]:0..2147483647,
    symbolCell[1]:0..8589934591, key:0..65535, bytes:1..4097) -> 80000..262143 {
    uses [MachineFresh,MachineDefine];
    requires lookup[0]==0 && items[0]<65536 && dataBytes[0]+bytes<=8388608 &&
        cursorCell[0]>=80000 && cursorCell[0]<262144 && symbolCell[0]==0;
    updates lookup[0] = cursorCell[0];
    updates valueCell[0] = key;
    updates items[0] = items[0]+1;
    updates dataBytes[0] = dataBytes[0]+bytes;
    updates cursorCell[0] = cursorCell[0]+1;
    updates symbolCell[0] = dataBytes[0]*4+3;
    ensures result==cursorCell[0];
}
proc mInsertText implements MachineInsertText {
    [mFresh,cursorCell] var id = mFresh(cursorCell);
    [mDefine,symbolCell,dataBytes] var ok = mDefine(symbolCell,dataBytes[0]*4+3);
    [lookup,id] lookup[0] = id;
    [valueCell,key] valueCell[0] = key;
    [items] items[0] = items[0]+1;
    [dataBytes,bytes] dataBytes[0] = dataBytes[0]+bytes;
    [id] return id;
}

// The low 18 bits identify this build's symbol. The next 23 hold the
// displacement site in the two image banks. The high 17 are used only
// when converting a completed fragment into a reusable cache entry.
intent MachineReferencePlace<i64>(record:0..288230376151711743) -> 0..8388607 {
    uses [];
    ensures result==record/262144%8388608;
}
fn mRefPlace implements MachineReferencePlace {
    return [record] = record/262144%8388608;
}

// Only anonymous data symbols carry a hint. Its meaning follows the
// symbol's binding: allocation size for BSS, expression ID for text.
intent MachineResource<i64>(symbol:80000..262143, hint:1..131071) -> 342144..34359738367 {
    uses [];
    ensures result==hint*262144+symbol && result%262144==symbol && result/262144==hint;
}
proc mResource implements MachineResource {
    [symbol,hint] return hint*262144+symbol;
}

intent MachineRelative<i64>(position[1]:0..8388608, total[1]:0..524288,
                             record[1]:0..288230376151711743, reference:0..34359738367) -> 0..0 {
    uses [MachineReferencePlace];
    requires position[0]<=8388604 && total[0]<524288 && record[0]==0 &&
        (reference<262144 || reference%262144>=80000);
    updates record[0] = (reference/262144*8388608+position[0])*262144+reference%262144;
    updates total[0] = total[0]+1;
    updates position[0] = position[0]+4;
    ensures result == 0;
}
proc mRel implements MachineRelative {
    [reference] var hint = reference/262144;
    [reference] var label = reference%262144;
    [record,position,hint,label] record[0] = (hint*8388608+position[0])*262144+label;
    [record,label] assert record[0]%262144==label;
    [mRefPlace,record,position] assert mRefPlace(record[0])==position[0];
    [record,hint] assert record[0]/262144/8388608==hint;
    [total] total[0] = total[0]+1;
    [position] position[0] = position[0]+4;
    [] return 0;
}

// A RIP-relative address uses the byte after the displacement as its
// origin. The most negative possible delta is -(8388608+7168). Reserve
// INT32_MAX+1 for the only remaining failure, a distant positive target.
intent MachineDestination<i64>(binding:1..8589934591, page:0..8396800, data:0..8388608) -> 0..2164269055 {
    uses [];
    requires binding%4!=0;
    ensures result == binding/4 + (binding%4==1 ? 0 : binding%4==2 ? page+data : page);
}
fn mDestination implements MachineDestination {
    let base [binding,page,data] = binding%4==1 ? 0 : page+(binding%4==2 ? data : 0);
    return [binding,base] = binding/4+base;
}

intent MachineDelta<i64>(address:0..2164269055, place:0..8388604, bias:0..7168) -> -8395776..2147483648 {
    uses [];
    ensures result == (address>2147483647+place+bias+4 ? 2147483648 : address-(place+bias+4));
}
proc mDelta implements MachineDelta {
    [address,place,bias] var displacement = address-place-bias-4;
    [displacement] return displacement>2147483647 ? 2147483648 : displacement;
}

// Code labels use virtual addresses. Unlike data and BSS their
// bindings already include the target-specific text bias.
intent MachineBindCode<i64>(cell[1]:0..8589934591, position:0..8388608, bias:0..7168) -> 0..0 {
    uses [MachineDefine,MachineDestination];
    requires cell[0]==0;
    updates cell[0] = 4*(position+bias)+1;
    ensures result==0;
}
proc mBindCode implements MachineBindCode {
    [position,bias] var address = position+bias;
    [mDefine,cell,address] var status = mDefine(cell,address*4+1);
    [cell,mDestination,address] assert cell[0]%4==1 && mDestination(cell[0],0,0)==address;
    [status] return status;
}

// Keep the file cursor separate from the biased virtual address.
// A four-byte patch must fit completely in the emitted code. Both a
// truncated site and a distant target leave the write cursor unchanged.
intent MachinePatchSite<i64>(position[1]:0..8388608, site:0..8388607,
        end:0..8388608, address:0..2164269055, bias:0..7168) -> -8395776..2147483649 {
    uses [MachineDelta];
    updates position[0] = site+4>end || address>2147483647+site+bias+4 ? position[0] : site;
    ensures result==(site+4>end ? 2147483649 :
        address>2147483647+site+bias+4 ? 2147483648 : address-(site+bias+4));
}
proc mPatchSite implements MachinePatchSite {
    [site,end] if (site+4>end) { [position] position[0]=position[0]; [] return 2147483649; }
    [site] assert site<=8388604;
    [mDelta,address,site,bias] var disp = mDelta(address,site,bias);
    [disp] if (disp==2147483648) { [position] position[0]=position[0]; [] return 2147483648; }
    [position,site] position[0]=site;
    [position,end] assert position[0]+4<=end;
    [position,bias,disp,address] assert position[0]+bias+4+disp==address;
    [disp] return disp;
}

intent MachinePatchError<i64>(failure:2147483648..2147483649) -> string {
    uses [];
    ensures result==(failure==2147483648 ? "displacement out of range" : "invalid relocation site");
}
fn mPatchError implements MachinePatchError {
    return [failure] = failure==2147483649 ? "invalid relocation site" : "displacement out of range";
}

unverified proc mMark(label) uses [mBindCode,mPos,mBias,mSymbols] {
    [mBindCode,label,mPos,mBias,mSymbols] return mBindCode(mSymbols[label,1],mPos[0],mBias[0]);
}

unverified proc mBss(request) uses [mReserve,mBssSlot,mNext,mSymbols,mError] {
    [mReserve,mNext,mSymbols,mBssSlot,request] var id =
        mReserve(mNext,mSymbols[mBssSlot(mNext,request),1],request);
    [id,mError] return id<0 ? mError("invalid BSS reservation") : id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mInsertText,len,mError,mNext,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [len,text] var n = len(text)+1;
    [n,mDataBytes] if (n>8388608-mDataBytes[0]) { [mError] return mError("literal data too large"); }
    [mInsertText,mLiteral,text,mValues,mValueCount,mDataBytes,mNext,mSymbols,n] return mInsertText(
        mLiteral[text,1],mValues[mValueCount[0],1],mValueCount,mDataBytes,mNext,mSymbols[mNext[0],1],text,n);
}

unverified proc mPatch() uses [mRefPlace,mRefs,mRefCount,mSymbols,mPage,mDataBytes,mBias,mPatchSite,mPatchError,mDestination,mEmit,mWordPacket,mPos,mError] {
    [mPos] var saved = mPos[0];
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [mSymbols,ref] var sym = mSymbols[ref%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [mPatchSite,mPos,mRefPlace,ref,saved,mDestination,sym,mPage,mDataBytes,mBias] var deltaBytes =
            mPatchSite(mPos,mRefPlace(ref),saved,mDestination(sym,mPage[0],mDataBytes[0]),mBias[0]);
        [deltaBytes] if (deltaBytes>2147483647) { [mError,mPatchError,deltaBytes] return mError(mPatchError(deltaBytes)); }
        [mEmit,mWordPacket,deltaBytes] mEmit(mWordPacket(deltaBytes));
        [i] i = i+1;
    }
    [mPos,saved] mPos[0] = saved;
    [] return 0;
}

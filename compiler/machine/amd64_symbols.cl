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
intent MachineReferencePlace<i64>(record:0..576460752303423487) -> 0..8388607 {
    uses [];
    ensures result==record/262144%8388608;
}
fn mRefPlace implements MachineReferencePlace {
    return [record] = record/262144%8388608;
}

// A resource hint and the patch offset must never participate in the
// symbol lookup. The full label range fits the current symbol table.
intent MachineRefLabel<i64>(record:0..576460752303423487) -> 0..262143 {
    uses [];
    ensures result==record%262144;
}
fn mRefLabel implements MachineRefLabel {
    return [record] = record%262144;
}

// Only anonymous data symbols carry a hint. Its meaning follows the
// symbol's binding: allocation size for BSS, expression ID for text.
intent MachineResource<i64>(symbol:80000..262143, hint:1..262143) -> 342144..68719476735 {
    uses [];
    ensures result==hint*262144+symbol && result%262144==symbol && result/262144==hint;
}
proc mResource implements MachineResource {
    [symbol,hint] return hint*262144+symbol;
}

intent MachineRelative<i64>(position[1]:0..8388608, total[1]:0..524288,
                             record[1]:0..576460752303423487, reference:0..68719476735) -> 0..0 {
    uses [MachineReferencePlace,MachineRefLabel];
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
    [record,label,mRefLabel] assert mRefLabel(record[0])==label;
    [mRefPlace,record,position] assert mRefPlace(record[0])==position[0];
    [record,hint] assert record[0]/262144/8388608==hint;
    [total] total[0] = total[0]+1;
    [position] position[0] = position[0]+4;
    [] return 0;
}

// Tag 1 is a code RVA. Literals start at page, BSS starts at page+data.
// Tag zero is unresolved, including a nonempty binding with no kind.
// It must not be interpreted as a literal address.
intent MachineDestination<i64>(binding:0..8589934591, page:0..8396800, data:0..8388608) -> -1..2164269055 {
    uses [];
    ensures result == (binding%4==0 ? -1 : binding/4 + (binding%4==1 ? 0 : binding%4==2 ? page+data : page));
}
fn mDestination implements MachineDestination {
    let base [binding,page,data] = binding%4==1 ? 0 : page+(binding%4==2 ? data : 0);
    return [binding,base] = binding%4==0 ? -1 : binding/4+base;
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

// A RIP-relative displacement starts after its four-byte field. The
// most negative possible value is -(8388608+7168). The three values
// above INT32_MAX distinguish a distant target, a short field and an
// unresolved symbol. No failure may commit bytes or a new cursor.
intent MachinePatchSite<i64>(site:0..8388607,
        end:0..8388608, address:-1..2164269055, bias:0..7168) -> -8395776..2147483650 {
    uses [];
    ensures (result>2147483647 || site+4<=end) && result==(address<0 ? 2147483650 : site+4>end ? 2147483649 :
        address>2147483647+site+bias+4 ? 2147483648 : address-(site+bias+4));
}
proc mPatchSite implements MachinePatchSite {
    [address] if (address<0) { [] return 2147483650; }
    [site,end] if (site+4>end) { [] return 2147483649; }
    [site] assert site<=8388604;
    [address,site,bias] var disp = address-site-bias-4;
    [disp] if (disp>2147483647) { [] return 2147483648; }
    [site,bias,disp,address] assert site+bias+4+disp==address;
    [disp] return disp;
}

// Preserve the bound when decoding the full reference, including a
// possible resource hint. The cursor is committed by mPatchBytes.
intent MachinePatchRecord<i64>(record:0..576460752303423487,
        end:0..8388608, address:-1..2164269055, bias:0..7168) -> -8395776..2147483650 {
    uses [MachinePatchSite];
    ensures (result>2147483647 || record/262144%8388608+4<=end) &&
        result==(address<0 ? 2147483650 : record/262144%8388608+4>end ? 2147483649 :
        address>2147483647+record/262144%8388608+bias+4 ? 2147483648 : address-(record/262144%8388608+bias+4));
}
proc mPatchRecord implements MachinePatchRecord {
    [mPatchSite,record,end,address,bias] return mPatchSite(record/262144%8388608,end,address,bias);
}

intent MachinePatchError(failure:-3..-1) -> string {
    uses [];
    ensures result==(failure== -1 ? "displacement out of range" :
        failure== -2 ? "invalid relocation site" : "unresolved label");
}
fn mPatchError implements MachinePatchError {
    return [failure] = failure== -3 ? "unresolved label" :
        failure== -2 ? "invalid relocation site" : "displacement out of range";
}

// The first MiB stores one byte per cell. A four-byte field ending
// exactly at that boundary fits. For every other plane, borrow the
// first four cells without changing their values and replay a packet.
intent MachinePatchIndex<i64>(record:0..576460752303423487) -> 0..1048572 {
    uses [];
    ensures result==(record/262144%8388608+4<=1048576 ? record/262144%8388608 : 0) && result+4<=1048576;
}
fn mPatchIndex implements MachinePatchIndex {
    let site [record] = record/262144%8388608;
    return [site] = site<=1048572 ? site : 0;
}

// Negative results select a diagnostic. Zero commits all four bytes,
// and a positive result leaves the borrowed cells intact for replay.
intent MachinePatchBytes<i64>(position[1]:0..8388608, cells[4]:0..255, record:0..576460752303423487,
        disp:-8395776..2147483650) -> -3..8589934591 {
    uses [MachinePatchIndex];
    requires disp>2147483647 || record/262144%8388608<=8388604;
    updates position[0] = disp>2147483647 ? position[0] :
        record/262144%8388608+(record/262144%8388608<=1048572 ? 4 : 0);
    updates cells[0] = disp<=2147483647 && record/262144%8388608<=1048572 ?
        (disp<0 ? disp+4294967296 : disp)%256 : cells[0];
    updates cells[1] = disp<=2147483647 && record/262144%8388608<=1048572 ?
        (disp<0 ? disp+4294967296 : disp)/256%256 : cells[1];
    updates cells[2] = disp<=2147483647 && record/262144%8388608<=1048572 ?
        (disp<0 ? disp+4294967296 : disp)/256/256%256 : cells[2];
    updates cells[3] = disp<=2147483647 && record/262144%8388608<=1048572 ?
        (disp<0 ? disp+4294967296 : disp)/256/256/256 : cells[3];
    ensures result==(disp>2147483647 ? 2147483647-disp : record/262144%8388608<=1048572 ? 0 :
        4294967296+(disp<0 ? disp+4294967296 : disp));
}
proc mPatchBytes implements MachinePatchBytes {
    [record] var site=record/262144%8388608;
    [site,disp] if (site>1048572 || disp>2147483647) {
        [position,disp,site] position[0] = disp>2147483647 ? position[0] : site;
        [disp,position] assert disp>2147483647 || position[0]+4<=8388608;
        [cells] cells[0]=cells[0];
        [cells] cells[1]=cells[1];
        [cells] cells[2]=cells[2];
        [cells] cells[3]=cells[3];
        [disp] if (disp>2147483647) { [disp] return 2147483647-disp; }
        [disp] var replay = disp<0 ? 8589934592+disp : 4294967296+disp;
        [replay] assert replay/4294967296==1;
        [replay,disp] assert (replay>=6442450944 ? replay-8589934592 : replay-4294967296)==disp;
        [replay] return replay;
    }
    [position,site] position[0] = site+4;
    [site,mPatchIndex,record] assert mPatchIndex(record)==site;
    [disp] var bits = disp<0 ? disp+4294967296 : disp;
    [bits,disp] assert (bits>=2147483648 ? bits-4294967296 : bits)==disp;
    [bits] var a = bits/256;
    [a] var b = a/256;
    [b] var c = b/256;
    [cells,bits] cells[0]=bits%256;
    [cells,a] cells[1]=a%256;
    [cells,b] cells[2]=b%256;
    [cells,c] cells[3]=c;
    [cells,bits] assert ((cells[3]*256+cells[2])*256+cells[1])*256+cells[0]==bits;
    [] return 0;
    proof { split disp at 2147483648; }
}

intent MachineMark<i64>(label: 0..262143) -> 0..0 {
    uses [MachineBindCode, MachineError];
    effects [mSymbols, mPos, mBias, failAt];
    ensures result == 0;
}
proc mMark implements MachineMark {
    [mSymbols, label] if (mSymbols[label] != 0) {
        [mError] return mError("duplicate label");
    }
    [mBindCode, label, mPos, mBias, mSymbols] return mBindCode(mSymbols[label, 1], mPos[0], mBias[0]);
}

intent MachinePatch<i64>() -> 0..0 {
    uses [MachineRefLabel, MachineDestination, MachinePatchRecord, MachineWordPacket, MachineEmit, MachineError];
    effects [mPos, mRefCount, mRefs, mImage, mImage2, mSymbols, mPage, mDataBytes, mBias, failAt];
    ensures result == 0;
}
proc mPatch implements MachinePatch {
    [mPos] var saved: 0..8388608 = mPos[0];
    [mPage] if (mPage[0] > 8396800) {
        [mError] return mError("invalid relocation page");
    }
    [] var i: 0..524288 = 0;
    [i, mRefCount] while (i < mRefCount[0])
        invariant [i, mRefCount] i >= 0 && i <= mRefCount[0];
        decreases [mRefCount, i] mRefCount[0] - i;
    {
        [mRefs, i] var ref: 0..576460752303423487 = mRefs[i];
        [mPatchRecord, ref, saved, mDestination, mSymbols, mRefLabel, mPage, mDataBytes, mBias] var disp: -8395776..2147483650 =
            mPatchRecord(ref, saved, mDestination(mSymbols[mRefLabel(ref)], mPage[0], mDataBytes[0]), mBias[0]);
        [disp] if (disp > 2147483647) {
            [mError, disp] return mError(disp == 2147483650 ? "unresolved label" :
                disp == 2147483649 ? "invalid relocation site" : "displacement out of range");
        }
        [mPos, ref] mPos[0] = ref / 262144 % 8388608;
        [mEmit, mWordPacket, disp] mEmit(mWordPacket(disp));
        [i] i = i + 1;
    }
    [mPos, saved] mPos[0] = saved;
    [] return 0;
}

intent MachineBss<i64>(request: 0..171798691839999) -> 0..262143 {
    uses [MachineReserve, MachineBssSlot, MachineError];
    effects [mNext, mSymbols, failAt];
    ensures result >= 0;
}
proc mBss implements MachineBss {
    [mReserve, mNext, mSymbols, mBssSlot, request] var id: -1..262143 =
        mReserve(mNext, mSymbols[mBssSlot(mNext, request), 1], request);
    [id] if (id < 0) {
        [mError] return mError("invalid BSS reservation");
    }
    [id] return id;
}

intent MachineLit<i64>(text: 0..65535) -> 0..262143 {
    uses [MachineInsertText, MachineError];
    effects [mLiteral, mValues, mValueCount, mDataBytes, mNext, mSymbols, len, failAt];
    ensures result >= 0;
}
proc mLit implements MachineLit {
    [mLiteral, text] if (mLiteral[text] != 0) {
        [mLiteral, text] return mLiteral[text];
    }
    [len, text] var n: 1..2147483648 = len(text) + 1;
    [n, mDataBytes] if (n > 4097 || n > 8388608 - mDataBytes[0]) {
        [mError] return mError("literal data too large");
    }
    [mValueCount] var vc: 0..65536 = mValueCount[0];
    [mNext] var lbl: 0..2147483647 = mNext[0];
    [vc, lbl] if (vc >= 65536 || lbl < 80000 || lbl >= 262144) {
        [mError] return mError("literal table full");
    }
    [mSymbols, lbl] if (mSymbols[lbl] != 0) {
        [mError] return mError("duplicate literal label");
    }
    [mInsertText, mLiteral, text, mValues, vc, mValueCount, mDataBytes, mNext, mSymbols, lbl, n] return mInsertText(
        mLiteral[text, 1], mValues[vc, 1], mValueCount, mDataBytes, mNext, mSymbols[lbl, 1], text, n);
}

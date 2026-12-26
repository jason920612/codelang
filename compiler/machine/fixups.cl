// The low 18 bits identify this build's symbol. The next 21 hold the
// displacement site in the two image banks. The high 17 are used only
// when converting a completed fragment into a reusable cache entry.
intent MachineReferencePlace<i64>(record:0..72057594037927935) -> 0..2097151 {
    uses [];
    ensures result==record/262144%2097152;
}
fn mRefPlace implements MachineReferencePlace {
    return [record] = record/262144%2097152;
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

intent MachineRelative<i64>(position[1]:0..2097152, total[1]:0..524288,
                             record[1]:0..72057594037927935, reference:0..34359738367) -> 0..0 {
    uses [MachineReferencePlace];
    requires position[0]<=2097148 && total[0]<524288 && record[0]==0 &&
        (reference<262144 || reference%262144>=80000);
    updates record[0] = (reference/262144*2097152+position[0])*262144+reference%262144;
    updates total[0] = total[0]+1;
    updates position[0] = position[0]+4;
    ensures result == 0;
}
proc mRel implements MachineRelative {
    [reference] var hint = reference/262144;
    [reference] var label = reference%262144;
    [record,position,hint,label] record[0] = (hint*2097152+position[0])*262144+label;
    [record,label] assert record[0]%262144==label;
    [mRefPlace,record,position] assert mRefPlace(record[0])==position[0];
    [record,hint] assert record[0]/262144/2097152==hint;
    [total] total[0] = total[0]+1;
    [position] position[0] = position[0]+4;
    [] return 0;
}

// A RIP-relative address uses the byte after the displacement as its
// origin. The most negative possible delta is -(2097152+7168). Reserve
// INT32_MAX+1 for the only remaining failure, a distant positive target.
intent MachineDestination<i64>(binding:1..8589934591, page:0..2105344, data:0..2097152) -> 0..2151686143 {
    uses [];
    requires binding%4!=0;
    ensures result == binding/4 + (binding%4==1 ? 0 : binding%4==2 ? page+data : page);
}
fn mDestination implements MachineDestination {
    let base [binding,page,data] = binding%4==1 ? 0 : page+(binding%4==2 ? data : 0);
    return [binding,base] = binding/4+base;
}

intent MachineDelta<i64>(address:0..2151686143, place:0..2097148, bias:0..7168) -> -2104320..2147483648 {
    uses [];
    ensures result == (address>2147483647+place+bias+4 ? 2147483648 : address-(place+bias+4));
}
proc mDelta implements MachineDelta {
    [address,place,bias] var displacement = address-place-bias-4;
    [displacement] return displacement>2147483647 ? 2147483648 : displacement;
}

unverified proc mPatch() uses [mRefPlace,mRefs,mRefCount,mSymbols,mPage,mDataBytes,mBias,mDelta,mDestination,mPutWord,mError] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [mRefPlace,ref] var p = mRefPlace(ref);
        [mSymbols,ref] var sym = mSymbols[ref%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [mDelta,mDestination,sym,mPage,mDataBytes,p,mBias] var deltaBytes =
            mDelta(mDestination(sym,mPage[0],mDataBytes[0]),p,mBias[0]);
        [deltaBytes] if (deltaBytes==2147483648) { [mError] return mError("displacement out of range"); }
        [mPutWord,p,deltaBytes] mPutWord(p,deltaBytes);
        [i] i = i+1;
    }
    [] return 0;
}

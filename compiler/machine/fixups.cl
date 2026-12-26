// One AMD64 RIP-relative displacement occupies four bytes. The
// 18-bit symbol ID occupies the low bits of the relocation record.
intent MachineRelative<i64>(position[1]:0..2097152, total[1]:0..524288,
                             record[1]:0..549755813887, label:0..262143) -> 0..0 {
    uses [];
    requires position[0]<=2097148 && total[0]<524288 && record[0]==0;
    updates record[0] = position[0]*262144+label;
    updates total[0] = total[0]+1;
    updates position[0] = position[0]+4;
    ensures result == 0;
}
proc mRel implements MachineRelative {
    [record,position,label] record[0] = position[0]*262144+label;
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

unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mBias,mDelta,mDestination,mPutWord,mError] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/262144;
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

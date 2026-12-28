intent MachineArithFault(isChecked:0..1, k:string) -> string {
    uses [];
    ensures result == (isChecked==1 ? "bad" :
        k=="/" ? "fault:invalid division" :
        k=="%" ? "fault:invalid remainder" :
        k=="+" ? "fault:addition overflow" :
        k=="*" ? "fault:multiplication overflow" :
        "fault:subtraction overflow");
}
fn mArithFault implements MachineArithFault {
    return [isChecked,k] = isChecked==1 ? "bad" :
        k=="/" ? "fault:invalid division" :
        k=="%" ? "fault:invalid remainder" :
        k=="+" ? "fault:addition overflow" :
        k=="*" ? "fault:multiplication overflow" :
        "fault:subtraction overflow";
}

// RAX holds a finite binary64 key. Round to binary32 and widen exactly,
// retaining a single representation for zero. RCX is preserved for guards.
intent MachineSingleKey() -> string {
    uses [];
    ensures result=="48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 f2 0f 5a c0 f3 0f 5a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0";
}
fn mSingleKey implements MachineSingleKey {
    return [] = "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 f2 0f 5a c0 f3 0f 5a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0";
}

// A scalar unary operation has zero, one or two branches to "bad".
// -1 continues through integer negation or the binary operator path.
intent MachineUnaryChecks(k:string) -> -1..2 {
    uses [];
    ensures result==(k=="toF32" || k=="fromBitsF32" || k=="truncI64" ? 2 :
        k=="sqrt" || k=="s:sqrt" ? 1 :
        k=="!" || k=="s:f64" || k=="i:f32" || k=="f32Bits" ||
        k=="toF64" || k=="fneg" || k=="sneg" ? 0 : -1);
}
proc mUnaryChecks implements MachineUnaryChecks {
    [k] if (k=="toF32" || k=="fromBitsF32" || k=="truncI64") { [] return 2; }
    [k] if (k=="sqrt" || k=="s:sqrt") { [] return 1; }
    [k] return k=="!" || k=="s:f64" || k=="i:f32" || k=="f32Bits" ||
        k=="toF64" || k=="fneg" || k=="sneg" ? 0 : -1;
}

// Narrowing checks the rounded key. Truncation accepts -2^63 but
// excludes +2^63. A raw f32 word has two unsigned upper bounds:
// first the complete word, then the magnitude after clearing its sign.
intent MachineUnaryTest(k:string, second:0..1) -> string {
    uses [MachineSingleKey];
    ensures result==(second==1 ? (k=="fromBitsF32" ? "66 0f 6e c0 25 ff ff ff 7f" : "") :
        k=="sqrt" || k=="s:sqrt" ? "48 85 c0" :
        k=="toF32" ? "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 f2 0f 5a c0 f3 0f 5a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0" : "");
}
proc mUnaryTest implements MachineUnaryTest {
    [second] if (second==1) { [k] return k=="fromBitsF32" ? "66 0f 6e c0 25 ff ff ff 7f" : ""; }
    [k] if (k=="toF32") { [mSingleKey] return mSingleKey(); }
    [k] return k=="sqrt" || k=="s:sqrt" ? "48 85 c0" : "";
}

intent MachineUnaryLimit<i64>(k:string, second:0..1) -> -5183643170566569984..5183643170566569984 {
    uses [];
    requires k=="toF32" || k=="fromBitsF32" || k=="truncI64";
    ensures result==(k=="fromBitsF32" ? (second==0 ? 4294967295 : 2139095039) :
        k=="toF32" ? (second==0 ? -5183643170566569984 : 5183643170566569984) :
        second==0 ? -4890909195324358656 : 4890909195324358655);
}
proc mUnaryLimit implements MachineUnaryLimit {
    [k] if (k=="fromBitsF32") { [second] return second==0 ? 4294967295 : 2139095039; }
    [k] if (k=="toF32") { [second] return second==0 ? -5183643170566569984 : 5183643170566569984; }
    [second] return second==0 ? -4890909195324358656 : 4890909195324358655;
}

intent MachineUnaryBranch(k:string, second:0..1) -> string {
    uses [];
    ensures result==(k=="sqrt" || k=="s:sqrt" ? "jl" : k=="fromBitsF32" ? "cmp rax rcx ja" :
        second==0 ? "cmp rax rcx jl" : "cmp rax rcx jg");
}
fn mUnaryBranch implements MachineUnaryBranch {
    return [k,second] = k=="sqrt" || k=="s:sqrt" ? "jl" : k=="fromBitsF32" ? "cmp rax rcx ja" :
        second==0 ? "cmp rax rcx jl" : "cmp rax rcx jg";
}

// Final instruction sequence after any checks. Short-circuit raw results
// use SETNE instead of SETE. IDIV leaves the remainder in RDX. Binary32
// already carries a widened key. Negating a key negates the value exactly.
intent MachineScalarResult(k:string) -> string {
    uses [];
    ensures result==(k=="!" ? "48 85 c0 0f 94 c0 0f b6 c0" :
        k=="&&" || k=="||" ? "48 85 c0 0f 95 c0 0f b6 c0" :
        k=="/" ? "48 99 48 f7 f9" : k=="%" ? "48 99 48 f7 f9 48 89 d0" :
        k=="fneg" || k=="sneg" ? "48 f7 d8" :
        k=="i:f32" ? "f3 48 0f 2a c0 f3 0f 5a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0" :
        k=="fromBitsF32" ? "f3 0f 5a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0" :
        k=="toF64" ? "f2 48 0f 2a c0 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0" :
        k=="f32Bits" ? "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 f2 0f 5a c0 66 0f 7e c0" :
        k=="truncI64" ? "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 f2 48 0f 2c c0" :
        k=="sqrt" ? "66 48 0f 6e c0 f2 0f 51 c0 66 48 0f 7e c0" :
        k=="s:sqrt" ? "66 48 0f 6e c0 f2 0f 5a c0 f3 0f 51 c0 f3 0f 5a c0 66 48 0f 7e c0" : "");
}
fn mScalarResult implements MachineScalarResult {
    let toKey [] = "66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f 48 31 d0 48 29 d0";
    let fromKey [] = "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 ";
    return [k,toKey,fromKey] = k=="!" ? "48 85 c0 0f 94 c0 0f b6 c0" :
        k=="&&" || k=="||" ? "48 85 c0 0f 95 c0 0f b6 c0" :
        k=="/" ? "48 99 48 f7 f9" : k=="%" ? "48 99 48 f7 f9 48 89 d0" :
        k=="fneg" || k=="sneg" ? "48 f7 d8" :
        k=="i:f32" ? "f3 48 0f 2a c0 f3 0f 5a c0 "+toKey :
        k=="fromBitsF32" ? "f3 0f 5a c0 "+toKey :
        k=="toF64" ? "f2 48 0f 2a c0 "+toKey :
        k=="f32Bits" ? fromKey+"f2 0f 5a c0 66 0f 7e c0" :
        k=="truncI64" ? fromKey+"f2 48 0f 2c c0" :
        k=="sqrt" ? "66 48 0f 6e c0 f2 0f 51 c0 66 48 0f 7e c0" :
        k=="s:sqrt" ? "66 48 0f 6e c0 f2 0f 5a c0 f3 0f 51 c0 f3 0f 5a c0 66 48 0f 7e c0" : "";
}

// NEG RAX, IMUL RAX,RCX, ADD RAX,RCX and SUB RAX,RCX leave OF for JO.
intent MachineIntOp<i64>(k:string) -> 16777216..8589934591 {
    uses [MachineRegisters];
    requires k=="neg" || k=="*" || k=="+" || k=="-";
    ensures result==(k=="neg" ? ((256+216)*256+247)*256+72 :
        k=="*" ? (((256+193)*256+175)*256+15)*256+72 :
        ((256+200)*256+(k=="+" ? 1 : 41))*256+72);
}
proc mIntOp implements MachineIntOp {
    [k] if (k=="neg") { [mRR] return mRR(247,0,3); }
    [k] if (k=="*") { [] return 4294967296+193*16777216+175*65536+15*256+72; }
    [mRR,k] return mRR(k=="+" ? 1 : 41,0,1);
}

// Startup checks the handler once. An ordinary dispatch relies on
// that invariant only for the handler itself. Raw tail transfers always
// require the predicate, even if the handler identifier were to match.
intent MachineCallGuard(callee:1..1408, handler:0..1408, predicate:0..262143,
                        mode:0..2) -> 0..262143 {
    uses [EventGuard];
    ensures result==(mode==2 ? predicate : mode==1 ? (callee==handler ? predicate : 0) :
        (callee==handler ? 0 : predicate));
}
proc mCallGuard implements MachineCallGuard {
    [mode] if (mode==2) { [predicate] return predicate; }
    [mEventGuard,callee,handler,predicate,mode] return mEventGuard(callee,handler,predicate,1-mode);
}

// A named call drops its arguments after the call with ADD RSP,imm8.
// Builtins consume those same slots before the call, popping in reverse
// order into R8 (41 58), RDX, RCX and RAX. A bare marker emits no bytes.
intent MachineCallFrame<i64>(n:0..8, intrinsic:0..1) -> 1..2199023255551 {
    uses [MachinePop];
    requires intrinsic==0 || n<=4;
    ensures result==(n==0 ? 1 : intrinsic==0 ? 4294967296+72+131*256+196*65536+8*n*16777216 :
        n==1 ? 256+88 : n==2 ? (256+88)*256+89 : n==3 ? ((256+88)*256+89)*256+90 :
        ((((256+88)*256+89)*256+90)*256+88)*256+65);
}
proc mCallFrame implements MachineCallFrame {
    [n] if (n==0) { [] return 1; }
    [intrinsic] if (intrinsic==0) { [n] return (((256+n*8)*256+196)*256+131)*256+72; }
    [mPop] var pops = mPop(0);
    [n] if (n>=2) { [pops,mPop] pops = pops*256+mPop(1)-256; }
    [n] if (n>=3) { [pops,mPop] pops = pops*256+mPop(2)-256; }
    [n] if (n==4) { [pops,mPop] pops = pops*65536+mPop(8)-65536; }
    [pops] return pops;
}

// Decode the ordered keys in RAX and RCX into XMM0 and XMM1. Binary32
// computes in that precision and widens exactly. Return the magnitude
// in RAX and the sign mask in RDX for the common finite-result check.
intent MachineRealBinary(code:1..14) -> string {
    uses [];
    requires code<=4 || code>=11;
    ensures result=="48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 "+
        "48 89 ca 48 c1 fa 3f 48 31 d1 48 29 d1 48 c1 e2 3f 48 09 d1 66 48 0f 6e c9 "+
        (code==1 ? "f2 0f 58 c1" : code==2 ? "f2 0f 5c c1" : code==3 ? "f2 0f 59 c1" : code==4 ? "f2 0f 5e c1" :
        code==11 ? "f2 0f 5a c0 f2 0f 5a c9 f3 0f 58 c1 f3 0f 5a c0" :
        code==12 ? "f2 0f 5a c0 f2 0f 5a c9 f3 0f 5c c1 f3 0f 5a c0" :
        code==13 ? "f2 0f 5a c0 f2 0f 5a c9 f3 0f 59 c1 f3 0f 5a c0" :
                   "f2 0f 5a c0 f2 0f 5a c9 f3 0f 5e c1 f3 0f 5a c0")+
        " 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f";
}
fn mRealBinary implements MachineRealBinary {
    let operation [code] = code>=11 ? code-10 : code;
    let opByte [operation] = operation==1 ? "58" : operation==2 ? "5c" : operation==3 ? "59" : "5e";
    let opText [code,opByte] = code<10 ? "f2 0f "+opByte+" c1" :
        "f2 0f 5a c0 f2 0f 5a c9 f3 0f "+opByte+" c1 f3 0f 5a c0";
    return [opText] = "48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0 "+
        "48 89 ca 48 c1 fa 3f 48 31 d1 48 29 d1 48 c1 e2 3f 48 09 d1 66 48 0f 6e c9 "+opText+
        " 66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f";
}

// The checked each-loop already requires an exact unit-stride store.
// SIMD may only broadcast real literals or read that same element.
// Other operators keep the ordinary scalar evaluation order.
intent MachinePairTerm(kind:string, real:0..1, sameOwner:0..1,
                       directIndex:0..1, sameCursor:0..1) -> 0..2 {
    uses [RealOperator];
    ensures result==(kind=="num" ? real : kind=="at" ?
        (real==1 && sameOwner==1 && directIndex==1 && sameCursor==1 ? 1 : 0) :
        (kind=="f+" || kind=="f-" || kind=="f*" || kind=="f/" || kind=="fneg" ? 2 : 0));
}
proc mPairTerm implements MachinePairTerm {
    [kind] if (kind=="num") { [real] return real; }
    [kind] if (kind=="at") {
        [real,sameOwner,directIndex,sameCursor] return real==1 && sameOwner==1 && directIndex==1 && sameCursor==1 ? 1 : 0;
    }
    [realOperator,kind] return realOperator(kind,0)==0 ? 0 : 2;
}

// Unaligned MOVDQU between XMM0 and [R8]. F3 precedes the REX.B
// override. The high marker belongs to the emitter, not the image.
intent MachinePairMemory<i64>(store:0..1) -> 1099511627776..2199023255551 {
    uses [];
    ensures result==1099511627776+243+65*256+15*65536+(111+16*store)*16777216;
}
proc mPairMemory implements MachinePairMemory {
    [store] var opcode = store==1 ? 127 : 111;
    [opcode] return (((65536+opcode)*256+15)*256+65)*256+243;
}

// R9 counts elements, R8 advances by 2*8 bytes. Select CMP R9,2,
// ADD R8,16 or SUB R9,2. Only the unsigned >=2 path executes a pair.
intent MachinePairCounter<i64>(step:0..2) -> 4294967296..8589934591 {
    uses [];
    ensures result==4294967296+73+131*256+(step==0 ? 249 : step==1 ? 192 : 233)*65536+
        (step==1 ? 16 : 2)*16777216;
}
proc mPairCounter implements MachinePairCounter {
    [step] var modrm = step==1 ? 192 : step==2 ? 233 : 249;
    [step] var amount = step==1 ? 16 : 2;
    [modrm,amount] return (((256+amount)*256+modrm)*256+131)*256+73;
}

// Each generation has two reserved cells, a 4096-entry directory
// and a contiguous payload. Only directory entries with a matching
// key from the last completed session may be read. The next session
// starts after proof_rotate, with the old payload still intact.
intent MachineCacheStart(cacheState[2]:0..524288) -> 0..0 {
    uses [];
    requires cacheState[0]==0 || cacheState[0]==524288;
    updates cacheState[0]=524288-cacheState[0];
    updates cacheState[1]=4098;
    ensures result==0;
}
proc mCacheStart implements MachineCacheStart {
    [cacheState] cacheState[0]=524288-cacheState[0];
    // The publisher uses a single bit to select its bank.
    [cacheState] assert cacheState[0]/524288*524288==cacheState[0];
    [cacheState] cacheState[1]=4098;
    [] return 0;
}

// Directory slots start at 2. Swapping banks never changes object IDs.
intent MachineCacheSlot(bank:0..524288, id:1..4096, previous:0..1) -> 2..528385 {
    uses [];
    requires bank==0 || bank==524288;
    ensures result==(previous==1 ? 524288-bank : bank)+1+id &&
        (result<=4097 || result>=524290);
}
fn mCacheSlot implements MachineCacheSlot {
    return [bank,id,previous] = (previous==1 ? 524288-bank : bank)+1+id;
}

// Each bank reserves two cursor slots and 4096 directory entries.
// Its final four cells can hold one header and one packet. Never
// count the other bank, the directory or a partial header as room.
intent MachineCacheCapacity(base:0..1048575) -> 0..16382 {
    uses [];
    ensures result==(base<524288 ? (base<4098 || base>=524285 ? 0 :
        base<=507903 ? 16382 : 524285-base) :
        (base<528386 || base>=1048573 ? 0 : base<=1032191 ? 16382 : 1048573-base)) &&
        (result==0 || (base<524288 ? base>=4098 && base+3+result<=524288 :
            base>=528386 && base+3+result<=1048576));
}
proc mCacheCapacity implements MachineCacheCapacity {
    [base] var offset=base<524288 ? base : base-524288;
    [offset] if (offset<4098 || offset>=524285) { [] return 0; }
    [offset] return offset<=507903 ? 16382 : 524285-offset;
    proof { split base at 524288; }
}

// The writer cursor is relative to the current bank. At 524288 it
// aliases offset zero of the upper bank, which also has zero room.
// Clear the old directory entry even when we cannot retain a fragment.
intent MachineCacheRoom(slotCell[1]:0..1048575, writeAt:4098..524288) -> 0..16382 {
    uses [MachineCacheCapacity];
    updates slotCell[0]=0;
    ensures result==(writeAt>=524285 ? 0 : writeAt+16385<=524288 ? 16382 : 524285-writeAt) &&
        (result==0 || writeAt+3+result<=524288);
}
proc mCacheRoom implements MachineCacheRoom {
    [slotCell] slotCell[0]=0;
    [mCacheCapacity,writeAt] return mCacheCapacity(writeAt);
}

// Read the bytes in reverse address order. The leading 1 survives
// zero octets. Emission consumes exactly the last byte prepended.
intent MachineCacheByte<i64>(packet:1..562949953421311, octet:0..255) -> 256..144115188075855871 {
    uses [];
    ensures result==packet*256+octet && result/256==packet && result%256==octet;
}
fn mCacheByte implements MachineCacheByte {
    return [packet,octet] = packet*256+octet;
}

// The reference list is in emission order. A marker stands for exactly
// four bytes. No ordinary packet may straddle the next reference.
intent MachineCacheStep(pos:0..114673, boundary:-8388608..8388607, sizeBytes:1..114674) -> -1..7 {
    uses [];
    requires pos<sizeBytes;
    ensures result==(boundary<pos || boundary>sizeBytes ? -1 :
        boundary==pos ? (pos+4<=sizeBytes ? 0 : -1) :
        boundary-pos<7 ? boundary-pos : 7) &&
        (result<0 || (result==0 ? pos+4<=sizeBytes : pos+result<=boundary && boundary<=sizeBytes));
}
proc mCacheStep implements MachineCacheStep {
    [pos,boundary,sizeBytes] if (boundary<pos || boundary>sizeBytes) { [] return -1; }
    [pos,boundary] if (boundary==pos) { [pos,sizeBytes] return pos+4>sizeBytes ? -1 : 0; }
    [pos,boundary] return boundary-pos>7 ? 7 : boundary-pos;
}

// Intern handles cannot cross requests. A checked body calls only these
// runtime symbols. Encode names even if a separate build has not emitted
// the runtime yet. An unknown name prevents reuse of this fragment.
intent MachineRuntimeCode(name:string) -> -9..0 {
    uses [];
    ensures result==(name=="bad" ? -1 : name=="length" ? -2 : name=="copy" ? -3 :
        name=="compare" ? -4 : name=="join" ? -5 : name=="span" ? -6 :
        name=="alloc" ? -7 : name=="free" ? -8 : name=="try_heap" ? -9 : 0);
}
fn mRuntimeCode implements MachineRuntimeCode {
    return [name] = name=="bad" ? -1 : name=="length" ? -2 : name=="copy" ? -3 :
        name=="compare" ? -4 : name=="join" ? -5 : name=="span" ? -6 :
        name=="alloc" ? -7 : name=="free" ? -8 : name=="try_heap" ? -9 : 0;
}

intent MachineRuntimeName(code:-9..-1) -> string {
    uses [MachineRuntimeCode];
    ensures result==(code== -1 ? "bad" : code== -2 ? "length" : code== -3 ? "copy" :
        code== -4 ? "compare" : code== -5 ? "join" : code== -6 ? "span" :
        code== -7 ? "alloc" : code== -8 ? "free" : "try_heap");
}
proc mRuntimeName implements MachineRuntimeName {
    [code] var name:string = code== -1 ? "bad" : code== -2 ? "length" : code== -3 ? "copy" :
        code== -4 ? "compare" : code== -5 ? "join" : code== -6 ? "span" :
        code== -7 ? "alloc" : code== -8 ? "free" : "try_heap";
    [mRuntimeCode,name,code] assert mRuntimeCode(name)==code;
    [name] return name;
}

// A positive answer selects a literal expression in the current body.
// A negative answer requests fresh storage. Zero rejects the marker.
// The anchor is the first RHS or first declared dataflow root. Leaves
// of that expression (and a first assignment target) can precede it.
intent MachineResourceAt(marker:-862142..-100001, anchor:1..262143) -> -8192..262143 {
    uses [];
    ensures result==(marker>= -108192 ? marker+100000 :
        anchor-marker-600000>=1 && anchor-marker-600000<=262143 ? anchor-marker-600000 : 0);
}
proc mResourceAt implements MachineResourceAt {
    [marker] if (marker>= -108192) { [marker] return marker+100000; }
    [anchor,marker] var e = anchor-marker-600000;
    [e] return e<=0 || e>262143 ? 0 : e;
}

intent MachineDataMarker(tag:0..3, hint:0..262143, anchor:1..262143) -> -862142..0 {
    uses [MachineResourceAt];
    ensures result==(hint==0 ? 0 : tag==3 ? anchor-hint-600000 :
        tag==2 && hint<=8192 ? -100000-hint : 0)
        && (result==0 || (result>= -108192 && result<= -100001) || result<= -337858);
}
proc mDataMarker implements MachineDataMarker {
    [hint] if (hint==0) { [] return 0; }
    [tag] if (tag==3) {
        [anchor,hint] var textMark = anchor-hint-600000;
        [mResourceAt,textMark,anchor,hint] assert mResourceAt(textMark,anchor)==hint;
        [textMark] return textMark;
    }
    [tag,hint] if (tag!=2 || hint>8192) { [] return 0; }
    [hint] var areaMark = -100000-hint;
    [mResourceAt,areaMark,anchor,hint] assert mResourceAt(areaMark,anchor)== -hint;
    [areaMark] return areaMark;
}

// Count definitions, including unreferenced branch endpoints. Replaying
// data references allocates their labels afresh, with current deduplication.
intent MachineCountCode(total[1]:0..182144, label:80000..262143, tag:0..3) -> 80001..262144 {
    uses [];
    requires total[0]<=label-80000;
    updates total[0] = tag==1 ? total[0]+1 : total[0];
    ensures result==label+1 && total[0]+(tag==1 ? 1 : 0)<=result-80000;
}
proc mCountCode implements MachineCountCode {
    [total,tag] total[0] = tag==1 ? total[0]+1 : total[0];
    [label] return label+1;
}

// A local displacement must stay inside this fragment. Reserve zero
// for a cache miss, so an unhandled reference cannot turn into a byte.
// The low 18 bits are the label and the next 23 the patch site.
// Split at 2^41 to isolate data references. All function IDs are
// below the first local label, which is at least 80000.
intent MachineMarker<i64>(record:0..576460752303423487, first:80000..262144,
    binding:0..8589934591, imageBase:0..8395776, place:0..114670, bytes:4..114674, anchor:1..262143) -> -2114674..0 {
    uses [MachineDataMarker];
    requires record%262144>=65536 && place+3<bytes;
    ensures result == (record>=2199023255552 ?
        (binding%4==3 ? anchor-record/2199023255552-600000 :
        binding%4==2 && record/2199023255552<=8192 ? -100000-record/2199023255552 : 0) :
        record%262144<first ? (record%262144>65536 && record%262144<=69632 ? -(record%262144) : 0) :
        binding%4==1 && binding/4-imageBase>=0 && binding/4-imageBase<=bytes ?
        binding/4-imageBase-place-4-2000000 : 0)
        && (result==0 || (result>= -69632 && result<= -65537) ||
            (result>= -862142 && result<= -337858) || (result>= -108192 && result<= -100001) ||
            (result>= -2114674 && result<= -1885326));
}
proc mMarker implements MachineMarker {
    [record] if (record>=2199023255552) {
        [mDataMarker,binding,record,anchor] return mDataMarker(binding%4,record/2199023255552,anchor);
    }
    [record] var label = record%262144;
    [label,first] if (label<first) {
        [label] return label>65536 && label<=69632 ? -label : 0;
    }
    [binding] if (binding%4!=1) { [] return 0; }
    [binding,imageBase] var destination = binding/4-imageBase;
    [destination,bytes] if (destination<0 || destination>bytes) { [] return 0; }
    [destination,place] return destination-place-4-2000000;
    proof { split record at 2199023255552; }
}

// Each saved header is followed by at least one packet. Adding the
// current bank maps the previous payload to the upper half in both
// directions. A stale pointer into our own bank is never a hit.
intent MachineCacheBase<i64>(bank:0..524288, hit:0..65535, same:0..1,
        saved:-2114674..144115188075855871) -> 0..1048572 {
    uses [];
    requires bank==0 || bank==524288;
    ensures result==(hit>0 && same==1 && saved>=528386-bank && saved<=1048572-bank ? saved : 0)
        && (result==0 || result>=524288-bank+4098 && result+3<1048576-bank);
}
fn mCacheBase implements MachineCacheBase {
    return [hit,same,saved,bank] = hit>0 && same==1 && saved>=528386-bank &&
        saved<=1048572-bank ? saved : 0;
    proof { split bank at 1; }
}

// Keep all three header cells and the packets in the same bank.
intent MachineCacheSpan<i64>(base:4098..1048572,
        n:-2114674..144115188075855871) -> 0..16382 {
    uses [];
    ensures result==(n<1 || n>16382 || base+3+n>(base<524288 ? 524288 : 1048576) ? 0 : n) &&
        (result==0 || base+3+result<=(base<524288 ? 524288 : 1048576));
}
fn mCacheSpan implements MachineCacheSpan {
    return [n,base] = n<1 || n>16382 || base+3+n>(base<524288 ? 524288 : 1048576) ? 0 : n;
    proof { split base at 524288; }
}

// A stored packet represents one to seven bytes of the image.
intent MachineCacheSize<i64>(start:0..8388608,
        n:0..16382, sizeBytes:-2114674..144115188075855871) -> 0..16382 {
    uses [];
    ensures result==(sizeBytes<n || sizeBytes>7*n || start+sizeBytes>8388608 ? 0 : n);
}
fn mCacheSize implements MachineCacheSize {
    return [n,sizeBytes,start] = sizeBytes<n || sizeBytes>7*n || start+sizeBytes>8388608 ? 0 : n;
}

// Accept a packet count only if the published byte length agrees with
// its encoding, the remaining bank space and the current image cursor.
intent MachineCacheAdmit<i64>(header[3]:-2114674..144115188075855871,
        room:0..16382, start:0..8388608) -> 0..16382 {
    uses [MachineCacheSize];
    ensures result==(header[2]>=1 && header[2]<=room &&
        header[0]>=header[2] && header[0]<=7*header[2] && start+header[0]<=8388608 ? header[2] : 0);
}
proc mCacheAdmit implements MachineCacheAdmit {
    [header] var nPackets=header[2];
    [nPackets,room] if (nPackets<1 || nPackets>room) { [] return 0; }
    [mCacheSize,start,nPackets,header] return mCacheSize(start,nPackets,header[0]);
    proof { split room at 1; }
}

// Publish the byte length, label budget and packet count together.
// Prove that the next reader will accept this header on a key hit.
// A failed publication leaves the cursor and header intact, clears the
// directory entry and supplies an empty value for the paired cache key.
intent MachineCachePublish<i64>(writeAt[1]:4098..524288, slotCell[1]:0..1048575,
        header[3]:-2114674..144115188075855871, bankBit:0..1,
        nPackets:1..16382, sizeBytes:1..114674, labels:0..182144, start:0..8388608) -> string {
    uses [MachineCacheBase,MachineCacheSpan,MachineCacheSize];
    updates header[0]=writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? sizeBytes : header[0];
    updates header[1]=writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? labels : header[1];
    updates header[2]=writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? nPackets : header[2];
    updates slotCell[0]=writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? bankBit*524288+writeAt[0] : 0;
    updates writeAt[0]=writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? writeAt[0]+3+nPackets : writeAt[0];
    ensures result==(writeAt[0]+3+nPackets<=524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608 ? "1" : "") &&
        (result=="" || bankBit*524288+writeAt[0]+2+nPackets<=1048575);
}
proc mCachePublish implements MachineCachePublish {
    // The last occupied cell is two header offsets plus the packet count.
    [writeAt,nPackets,sizeBytes,start] if (writeAt[0]+2+nPackets<524288 && sizeBytes>=nPackets &&
        sizeBytes<=7*nPackets && start+sizeBytes<=8388608) {
        [bankBit] var bank=bankBit==1 ? 524288 : 0;
        [bank,writeAt] var base=bank+writeAt[0];
        [mCacheBase,bank,base] assert mCacheBase(524288-bank,1,1,base)==base;
        [mCacheSpan,base,nPackets] assert mCacheSpan(base,nPackets)==nPackets;
        [mCacheSize,start,nPackets,sizeBytes] assert mCacheSize(start,nPackets,sizeBytes)==nPackets;
        [header,sizeBytes] header[0]=sizeBytes;
        [header,labels] header[1]=labels;
        [header,nPackets] header[2]=nPackets;
        [slotCell,base] slotCell[0]=base;
        [writeAt,nPackets] writeAt[0]=writeAt[0]+3+nPackets;
        [] return "1";
    }
    [header] header[0]=header[0];
    [header] header[1]=header[1];
    [header] header[2]=header[2];
    [slotCell] slotCell[0]=0;
    [writeAt] writeAt[0]=writeAt[0];
    [] return "";
}

// Only a hit with enough anonymous labels advances the cursor.
// Return the admitted packet count, or zero to compile this body again.
intent MachineReuseLabels<i64>(nextLabel[2]:0..2147483647, used:-2114674..144115188075855871,
        packets:0..16382) -> 0..16382 {
    uses [];
    requires nextLabel[0]>=80000 && nextLabel[0]<=262144;
    updates nextLabel[0] = used>=0 && nextLabel[0]+used<=262144 && packets>0 ?
        nextLabel[0]+used : nextLabel[0];
    ensures result==(used>=0 && nextLabel[0]+used<=262144 ? packets : 0);
}
proc mReuseLabels implements MachineReuseLabels {
    [packets,used,nextLabel] if (used>=0 && nextLabel[0]+used<=262144 && packets>0) {
        [nextLabel,used] nextLabel[0]=nextLabel[0]+used;
        [packets] return packets;
    }
    [nextLabel] nextLabel[0]=nextLabel[0];
    [] return 0;
}

// Signed x86 condition codes. Zero is not a comparison here.
intent MachineCondition(k: string) -> 0..15 {
    uses [];
    ensures result == (k=="==" ? 4 : k=="!=" ? 5 : k=="<" ? 12 :
        k==">=" ? 13 : k=="<=" ? 14 : k==">" ? 15 : 0);
}
fn mCondition implements MachineCondition {
    return [k] = k=="==" ? 4 : k=="!=" ? 5 : k=="<" ? 12 :
        k==">=" ? 13 : k=="<=" ? 14 : k==">" ? 15 : 0;
}

// Positive codes go straight to SETcc. Negative codes select a scalar
// SSE operation. Unary negation has already consumed fneg and sneg.
intent MachineBinaryCode(k:string) -> -14..15 {
    uses [MachineCondition,RealOperator];
    requires k!="fneg" && k!="sneg";
    ensures result==(k=="==" ? 4 : k=="!=" ? 5 : k=="<" ? 12 :
        k==">=" ? 13 : k=="<=" ? 14 : k==">" ? 15 :
        k=="f+" ? -1 : k=="f-" ? -2 : k=="f*" ? -3 : k=="f/" ? -4 :
        k=="s+" ? -11 : k=="s-" ? -12 : k=="s*" ? -13 : k=="s/" ? -14 : 0);
}
proc mBinaryCode implements MachineBinaryCode {
    [mCondition,k] var cc = mCondition(k);
    [cc] if (cc>0) { [cc] return cc; }
    [realOperator,k] return -realOperator(k,1);
}

// An index expression may read the cell just written by the first lane.
// Only pair literal indices. A different array may broadcast one cell.
intent MachineLaneStep<i64>(first:string, second:string, x:-9223372036854775808..9223372036854775807,
        y:-9223372036854775808..9223372036854775807, broadcast:0..1) -> 0..1 {
    uses [];
    ensures result==(first=="num" && second=="num" && x>=0 && x<1024 && y>=0 && y<1024 &&
        (y==x+1 || broadcast==1 && y==x) ? 1 : 0);
}
proc mStep implements MachineLaneStep {
    [first,second] if (first!="num" || second!="num") { [] return 0; }
    [x,y] if (x<0 || x>=1024 || y<0 || y>=1024) { [] return 0; }
    [x,y,broadcast] return y==x+1 || broadcast==1 && y==x ? 1 : 0;
}

// --symbols reuses the session's code cache instead of reserving a
// second arena. Its cursor starts at one, leaving zero for "disabled".
// The last pair is a saturation sentinel. A saturated map cannot link.
// tag is a function name, 0 for a line or 65536 for the exclusive end.
intent SourcePoint<i64>(nextPair[1]:1..1048575,pair[2]:0..9223372036854775807,
        offset:0..8388608,bias:0..7168,site:0..129048577,tag:0..65536) -> 0..0 {
    uses [];
    updates nextPair[0]=nextPair[0]<1048574 ? nextPair[0]+2 : 1048575;
    updates pair[0]=(offset+bias)*134217728+site;
    updates pair[1]=tag;
    ensures result==0;
}
proc mSourcePoint implements SourcePoint {
    [pair,offset,bias,site] pair[0]=(offset+bias)*134217728+site;
    [pair,offset,bias,site] assert pair[0]/134217728==offset+bias && pair[0]%134217728==site;
    [pair,tag] pair[1]=tag;
    [nextPair] nextPair[0]=nextPair[0]<1048574 ? nextPair[0]+2 : 1048575;
    [] return 0;
}

intent SourceMarker(line:0..2097152,tag:0..65536) -> 0..8388610 {
    uses [];
    ensures result==line*4+(tag==0 ? 0 : tag==65536 ? 2 : 1) &&
        result/4==line && result%4==(tag==0 ? 0 : tag==65536 ? 2 : 1);
}
fn mSourceMarker implements SourceMarker {
    return [line,tag] = line*4+(tag==0 ? 0 : tag==65536 ? 2 : 1);
}

// Packed binary64 arithmetic on two keys in XMM0 and XMM1. Restore XMM0
// from the stack, decode both lanes to IEEE 754, apply the SSE2 op,
// prepare the encoded key, load the max-finite bound into RCX, and move
// the low lane into RAX for the caller's range check.
intent MachineVectorOp(kind:string) -> string {
    uses [RealOperator];
    ensures result=="660f6fc8f30f6f04244883c410660f70d0f5660f72e21f660fefc2660ffbc2660f73f23f660febc2660f70d9f5660f72e31f660fefcb660ffbcb660f73f33f660febcb"+
        (kind=="f+" ? "660f58c1" : kind=="f-" ? "660f5cc1" : kind=="f*" ? "660f59c1" : "660f5ec1")+
        "660f70d0f5660f72e21f660f73f001660f73d00148b9ffffffffffffef7f66480f7ec0";
}
proc mVectorOp implements MachineVectorOp {
    [realOperator,kind] var opCode = realOperator(kind,0);
    [opCode] var alu: string = opCode==1 ? "660f58c1" : opCode==2 ? "660f5cc1" :
        opCode==3 ? "660f59c1" : "660f5ec1";
    [alu] return "660f6fc8f30f6f04244883c410660f70d0f5660f72e21f660fefc2660ffbc2660f73f23f660febc2660f70d9f5660f72e31f660fefcb660ffbcb660f73f33f660febcb"+
        alu+"660f70d0f5660f72e21f660f73f001660f73d00148b9ffffffffffffef7f66480f7ec0";
}

// An indexed store must finish checking its destination before evaluating
// its RHS. Check the entire slice as an unsigned offset <= length - width.
// Checked arrays hold a pointer in a frame slot. Raw buffers have a label.
buffer mHeapUse[1]: 0..1;
buffer mHistory[1048576]: -9223372036854775808..9223372036854775807;
buffer mShaderMem[286752]: 0..4294967297;
buffer mHeapLive[64]: 0..8589934591;

intent MachineNewLabel<i64>() -> 80000..262143 {
    uses [MachineFresh, MachineError];
    effects [mNext, failAt];
    ensures result >= 80000 && result <= 262143;
}
proc mNewLabel implements MachineNewLabel {
    [mNext] if (mNext[0] < 80000 || mNext[0] >= 262144) {
        [mError] mError("label limit");
        [] return 80000;
    }
    [mFresh, mNext] return mFresh(mNext);
}

intent MachineShaderIssue<i64>(at: 0..129048577, code: 0..65535, detail: 0..65535) -> 0..0 {
    uses [SourceOwner, SourceNumber, GenericKey, GenericReport];
    effects [warn, warnNum, len, files, mSourcePages, mRecords, mModuleName, mFileModule, failAt];
    ensures result == 0;
}
proc mShaderIssue implements MachineShaderIssue {
    [mSourcePages, at] var tag: 0..65568 = mSourcePages[at / 32768];
    [mSourceOwner, at, tag] var owner: 0..1024 = mSourceOwner(at, tag);
    [warn, files, owner] warn(files[owner]);
    [warn] warn(":");
    [warnNum, mSourceNumber, at, tag] warnNum(mSourceNumber(at, tag));
    [warn] warn(": ");
    [mRecords] if (mRecords["@generic"] != 0) {
        [mModuleName, mFileModule, owner] var instance: 0..65535 = mModuleName[mFileModule[owner]];
        [instance, len] if (instance != 0 && len(instance) > 0 && len(instance) <= 63) {
            [mGenericKey, instance] var gk: 0..65535 = mGenericKey(instance);
            [mRecords, gk] var descriptor: -9223372036854775808..9223372036854775807 = mRecords[gk];
            [descriptor] if (descriptor > 0) {
                [descriptor] var elem: 0..65535 = descriptor % 65536;
                [descriptor] var fld: 0..9223372036854775807 = descriptor / 65536;
                [fld, elem, len] if (fld <= 65535 && len(elem) > 0 && len(elem) <= 63 && len(fld) <= 63) {
                    [warn, mGenericReport, instance, elem, fld] warn(mGenericReport(instance, elem, fld, 0));
                }
            }
        }
    }
    [failAt, code, detail] return failAt(0, code, detail);
}

// The store writes cell `cell` of declaration `written`. The second lane
// must not read what the first lane wrote: a read of that array is a
// lane read at the written index itself. Repeated operands are binary64
// scalars or elements of other arrays.
intent MachineLane<i64>(a: 0..262143, b: 0..262143, written: 0..28168, cell: 0..262143) -> 0..1 {
    uses [MachinePairTerm, RealOperator, MachineLaneStep, MachineLane];
    effects [op, val, slot, target, extent, child, count, realText, realExpr];
    diverges;
    ensures result >= 0 && result <= 1;
}
proc mLane implements MachineLane {
    [op, a] var k: 0..65535 = op[a];
    [realExpr, a, b] if (realExpr[a] == 2 || b != 0 && realExpr[b] == 2) { [] return 0; }
    [realExpr, a] var ra: 0..1 = realExpr[a] == 1 ? 1 : 0;
    [target, a] var ta: -1..65535 = target[a];
    [b] if (b == 0) {
        [child, a] var index: 0..262143 = child[a * 8];
        [child, cell] var cellIdx: 0..262143 = child[cell * 8];
        [mPairTerm, k, ra, ta, written, op, index, slot, cellIdx] var term: 0..2 = mPairTerm(
            k, ra, ta == written ? 1 : 0, op[index] == "id" ? 1 : 0, slot[index] == slot[cellIdx] ? 1 : 0);
        [term] if (term < 2) { [term] return term; }
        [mLane, index, written, cell] if (mLane(index, 0, written, cell) == 0) { [] return 0; }
        [count, a] if (count[a] == 1) { [] return 1; }
        [mLane, child, a, written, cell] return mLane(child[a * 8 + 1], 0, written, cell);
    }
    [k, op, b] if (k != op[b]) { [] return 0; }
    [k] if (k == "num") {
        [val, a, b, realText] return val[a] == val[b] && realText[a] != 0 && realText[b] != 0 ? 1 : 0;
    }
    [k] if (k == "id") {
        [ta] if (ta < 0 || ta > 28168) { [] return 0; }
        [slot, a, b, ra, extent, ta] return slot[a] == slot[b] && ra == 1 && extent[ta] == 0 ? 1 : 0;
    }
    [k] if (k == "at") {
        [ta, target, b] if (ta != target[b] || ta < 0 || ta > 28168) { [] return 0; }
        [extent, ta, ra] if (extent[ta] == 0 || ra == 0) { [] return 0; }
        [child, a] var x: 0..262143 = child[a * 8];
        [child, b] var y: 0..262143 = child[b * 8];
        [child, cell] var cx: 0..262143 = child[cell * 8];
        [ta, written] var other: 0..1 = ta != written ? 1 : 0;
        [other, val, x, cx] if (other == 0 && val[x] != val[cx]) { [] return 0; }
        [mStep, op, x, y, val, other] return mStep(op[x], op[y], val[x], val[y], other);
    }
    [realOperator, k] if (realOperator(k, 0) == 0) { [] return 0; }
    [mLane, child, a, b, written, cell] if (mLane(child[a * 8], child[b * 8], written, cell) == 0) { [] return 0; }
    [count, a] if (count[a] < 2) { [] return 1; }
    [mLane, child, a, b, written, cell] return mLane(child[a * 8 + 1], child[b * 8 + 1], written, cell);
}

intent MachineExprShaderArg<i64>(api: 2..4, e: 0..131071, k: 0..65535, id: 1..143359, pos: -1..8) -> -1..131071 {
    uses [MachineShaderArgument, MachineShaderIssue, MachineShaderError, MachineError];
    effects [child, loc, mShaderMem, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, len, failAt];
    ensures result >= -1 && result <= 131071;
}
proc mExprShaderArg implements MachineExprShaderArg {
    [pos, id] if (pos < 0 || id > 141311) { [mError] mError("shader limit"); [] return -1; }
    [child, e, pos] var opnd: 0..262143 = child[e * 8 + pos];
    [opnd] if (opnd > 131071) { [mError] mError("shader limit"); [] return -1; }
    [mShaderMem, id, pos] var fl: 0..4294967297 = mShaderMem[(id + 1 + pos) * 2];
    [mShaderMem, id, pos] var fh: 0..4294967297 = mShaderMem[(id + 1 + pos) * 2 + 1];
    [fl, fh] if (fl > 4294967295 || fh > 4294967295) {
        [mShaderIssue, loc, e, mShaderError, api, k] mShaderIssue(loc[e], mShaderError(api, 3), k);
        [] return -1;
    }
    [] var frm[2]: 0..4294967295 = 0;
    [frm, fl] frm[0] = fl;
    [frm, fh] frm[1] = fh;
    [mShaderArgument, mShaderMem, opnd, frm] if (mShaderArgument(mShaderMem[opnd * 2, 2], frm) == 0) {
        [mShaderIssue, loc, e, mShaderError, api, k] mShaderIssue(loc[e], mShaderError(api, 3), k);
        [] return -1;
    }
    [opnd] return opnd;
}

intent MachineExprShaderStep<i64>(api: 2..4, e: 0..131071, k: 0..65535, n: 0..8,
        lastRow: 1..131071, routines: 1..1024, id: 1..143359, pos: -1..8) -> 0..1 {
    uses [MachineShaderPart, MachineExprShaderArg, MachineSpvRoutine, MachineShaderBound, MachineRecord, MachineCString, MachineShaderText, MachineShaderHex, MachineError];
    effects [child, loc, mShaderMem, mWords, mPos, mImage, mImage2, mFlags, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, len, failAt];
    ensures result >= 0 && result <= 1;
}
proc mExprShaderStep implements MachineExprShaderStep {
    [mShaderPart, e, pos, n] var piece: 1..7 = mShaderPart(e, pos, n);
    [e, id, pos] var operand: 0..143368 = e != 0 ? e : id + 1 + pos;
    [piece] if (piece == 6) {
        [mExprShaderArg, api, e, k, id, pos] var argId: -1..131071 = mExprShaderArg(api, e, k, id, pos);
        [argId] if (argId < 0) { [] return 1; }
        [argId] operand = argId;
    }
    [api] if (api == 2) {
        [id, operand] if (id > 141311 || operand > 141320) { [mError] mError("shader limit"); [] return 1; }
        [mSpvRoutine, mWords, piece, id, lastRow, routines, mShaderBound, n, operand] var amount: 0..5 =
            mSpvRoutine(mWords[0, 5], piece, id, mShaderBound(lastRow, routines, 1), n, operand);
        [mRecord, amount] mRecord(amount);
        [] return 0;
    }
    [mCString, mShaderText, mShaderHex, piece, id, operand, pos, api, mPos] mCString(
        mShaderText(piece, mShaderHex(id, "0123456789abcdef"),
            mShaderHex(operand, "0123456789abcdef"), pos > 0 ? 1 : 0, api == 3 && mPos[0] == 0 ? 1 : 0));
    [] return 0;
}

intent MachineExprShaderLoop<i64>(api: 2..4, e: 0..131071, k: 0..65535, n: 0..8,
        lastRow: 1..131071, routines: 1..1024, id: 1..143359) -> 0..0 {
    uses [MachineExprShaderStep];
    effects [child, loc, mShaderMem, mWords, mPos, mImage, mImage2, mFlags, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, len, failAt];
    ensures result == 0;
}
proc mExprShaderLoop implements MachineExprShaderLoop {
    [] var pos: -1..9 = -1;
    [pos, n] while (pos <= n)
        invariant [pos, n] pos >= -1 && pos <= n + 1 && n >= 0 && n <= 8;
        decreases [n, pos] n + 1 - pos;
    {
        [mExprShaderStep, api, e, k, n, lastRow, routines, id, pos] if (mExprShaderStep(api, e, k, n, lastRow, routines, id, pos) != 0) {
            [] return 0;
        }
        [pos] pos = pos + 1;
    }
    [] return 0;
}

intent MachineExprShader<i64>(f: 1..1408, e: 0..262143, api: 2..4) -> 0..0 {
    uses [MachineShaderBase, MachineExprShaderLoop, MachineError];
    effects [op, target, count, arity, spec, eTop, outLo, outHi, child, loc, nf, mShaderMem, mWords, mPos, mImage, mImage2, mFlags, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, len, failAt];
    ensures result == 0;
}
proc mExprShader implements MachineExprShader {
    [op, e] var k: 0..65535 = op[e];
    [target, e] var g: -1..65535 = target[e];
    [count, e, arity, f] var n: 0..8 = e != 0 ? count[e] : arity[f];
    [e, g, f] var routine: -1..65535 = e != 0 ? g : f;
    [eTop] var lastRow: 0..262143 = eTop[0];
    [nf] var routines: 0..1408 = nf[0];
    [e, lastRow, routines, routine] if (e > 131071 || lastRow < 1 || lastRow > 131071 || routines < 1 || routines > 1024 || routine < 1 || routine > 1024) {
        [mError] return mError("shader limit");
    }
    [mShaderBase, lastRow, routine] var id: 1..143359 = mShaderBase(lastRow, routine, 0);
    [e] if (e != 0) {
        [g] if (g < 0 || g > 1408) { [mError] return mError("shader target"); }
        [spec, g] var sg: 0..1408 = spec[g];
        [outLo, sg] var loOut: -9223372036854775808..9223372036854775807 = outLo[sg];
        [outHi, sg] var hiOut: -9223372036854775808..9223372036854775807 = outHi[sg];
        [loOut, hiOut] if (loOut >= 0 && loOut <= hiOut && hiOut <= 4294967297) {
            [mShaderMem, e, loOut] mShaderMem[e * 2] = loOut;
            [mShaderMem, e, hiOut] mShaderMem[e * 2 + 1] = hiOut;
        } else {
            [mShaderMem, e] mShaderMem[e * 2] = 4294967297;
            [mShaderMem, e] mShaderMem[e * 2 + 1] = 0;
        }
    }
    [mExprShaderLoop, api, e, k, n, lastRow, routines, id] return mExprShaderLoop(api, e, k, n, lastRow, routines, id);
}

intent MachineExprCallNamed<i64>(s: 0..1408, pure: 0..1, g: 1..1408, sg: 0..1408,
        idx: -1..63, args: 0..8) -> 0..0 {
    uses [MachineEmit, MachineCallFrame, MachineRip, ModuleLinkId, MachineResource, MachineBss, MachineError];
    effects [outUnit, mLinkSlot, mPos, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, byte, len, failAt];
    ensures result == 0;
}
proc mExprCallNamed implements MachineExprCallNamed {
    [mLinkSlot, g] var slotId: 0..4096 = mLinkSlot[g];
    [sg] if (sg == 0) { [] slotId = 0; }
    [mLinkId, g, slotId] var lid: 1..4096 = mLinkId(g, slotId);
    [lid] var label: 0..68719476735 = 65536 + lid;
    [sg, s, idx] if (sg != 0 && (s == 0 || idx != 0)) {
        [s, idx, g] label = (s != 0 || idx == 0 ? 67000 : 69000) + g;
    }
    [mRip, label] mRip("call", label);
    [mEmit, mCallFrame, args] mEmit(mCallFrame(args, 0));
    [pure, outUnit, sg] if (pure != 0 && outUnit[sg] == "$string") {
        [mBss] var bss: 0..262143 = mBss(4097);
        [bss] if (bss < 80000) { [mError] return mError("invalid string buffer"); }
        [mRip, mResource, bss] mRip("lea rdi", mResource(bss, 4097));
        [mRip] mRip("call", "copy");
    }
    [] return 0;
}

intent MachineExprCallEmit<i64>(s: 0..1408, pure: 0..1, g: -1..65535, idx: -1..63,
        v: -9223372036854775808..9223372036854775807, e8: 0..2097144, n: 0..8) -> 0..0 {
    uses [MachineExprCallNamed, MachineEmit, MachinePush, MachineLocal, MachineCallFrame, MachineRip, MachineBuiltin, MachineError];
    effects [slot, child, arity, spec, outUnit, mLinkSlot, mPos, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, byte, len, failAt];
    ensures result == 0;
}
proc mExprCallEmit implements MachineExprCallEmit {
    [g] if (g < 0 || g > 1408) { [mError] return mError("invalid call target"); }
    [spec, g] var sg: 0..1408 = spec[g];
    [arity, g] var ag: 0..8 = arity[g];
    [n] var args: 0..8 = n;
    [s, n, ag] if (s != 0 && n < ag) {
        [slot, child, e8, n] var dstSlot: -1..63 = slot[child[e8 + n]];
        [dstSlot] if (dstSlot < 0) { [mError] return mError("invalid call destination"); }
        [mEmit, mLocal, dstSlot] mEmit(mLocal(dstSlot, 0));
        [mEmit, mPush] mEmit(mPush(0));
        [args] args = args + 1;
    }
    [g] if (g == 0) {
        [args] if (args > 4) { [mError] return mError("invalid builtin"); }
        [v] if (v < 0 || v > 65535) { [mError] return mError("invalid builtin"); }
        [len, v] var nv: 0..2147483647 = len(v);
        [nv] if (nv == 0 || nv > 63) { [mError] return mError("invalid builtin"); }
        [mEmit, mCallFrame, args] mEmit(mCallFrame(args, 1));
        [mRip, mBuiltin, v] return mRip("call", mBuiltin(v));
    }
    [mExprCallNamed, s, pure, g, sg, idx, args] return mExprCallNamed(s, pure, g, sg, idx, args);
}

intent MachineExprCall<i64>(f: 1..1408, e: 0..262143) -> 0..0 {
    uses [MachineExpr, MachineExprCallEmit, MachineEmit, MachinePush];
    effects [op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mExprCall implements MachineExprCall {
    [spec, f] var s: 0..1408 = spec[f];
    [s, effectList] var pure: 0..1 = s != 0 && effectList[s] == 0 ? 1 : 0;
    [val, e] var v: -9223372036854775808..9223372036854775807 = val[e];
    [target, e] var g: -1..65535 = target[e];
    [slot, e] var idx: -1..63 = slot[e];
    [count, e, arity, f] var n: 0..8 = e != 0 ? count[e] : arity[f];
    [e] var e8: 0..2097144 = e * 8;
    [] var j: 0..8 = 0;
    [j, n] while (j < n)
        invariant [j, n] j >= 0 && j <= n && n >= 0 && n <= 8;
        decreases [n, j] n - j;
    {
        [mExpr, f, child, e8, j] mExpr(f, child[e8 + j]);
        [mEmit, mPush] mEmit(mPush(0));
        [j] j = j + 1;
    }
    [mExprCallEmit, s, pure, g, idx, v, e8, n] return mExprCallEmit(s, pure, g, idx, v, e8, n);
}

intent MachineExprUnary<i64>(k: 0..65535, checks: 0..2) -> 0..0 {
    uses [MachineRaw, MachineImm, MachineRip, MachineUnaryTest, MachineUnaryLimit, MachineUnaryBranch, MachineScalarResult];
    effects [byte, len, mPos, mImage, mImage2, mRefCount, mRefs, failAt];
    ensures result == 0;
}
proc mExprUnary implements MachineExprUnary {
    [] var pass: 0..2 = 0;
    [pass, checks] while (pass < checks)
        invariant [pass, checks] pass >= 0 && pass <= checks && checks <= 2;
        decreases [checks, pass] checks - pass;
    {
        [mRaw, mUnaryTest, k, pass] mRaw(mUnaryTest(k, pass));
        [checks, k] if (checks == 2 && (k == "toF32" || k == "fromBitsF32" || k == "truncI64")) {
            [mImm, mUnaryLimit, k, pass] mImm(1, mUnaryLimit(k, pass));
        }
        [mRip, mUnaryBranch, k, pass] mRip(mUnaryBranch(k, pass), "bad");
        [pass] pass = pass + 1;
    }
    [mRaw, mScalarResult, k] return mRaw(mScalarResult(k));
}

intent MachineExprDiv<i64>(s: 0..1408, narrowInt: 0..1, k: 0..65535) -> 0..0 {
    uses [MachineArithFault, MachineNewLabel, MachineRip, MachineRaw, MachineImm, MachineEmit, MachineRegisters, MachineMark, MachineScalarResult];
    effects [mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mExprDiv implements MachineExprDiv {
    [mArithFault, s, k] var fault: 0..65535 = mArithFault(s != 0 ? 1 : 0, k);
    [mNewLabel] var safe: 80000..262143 = mNewLabel();
    [mRip, fault] mRip("test rcx je", fault);
    [mRaw] mRaw("48 83 f9 ff");
    [mRip, safe] mRip("jne", safe);
    [mImm, narrowInt] mImm(2, narrowInt != 0 ? -2147483648 : -9223372036854775808);
    [mEmit, mRR] mEmit(mRR(57, 0, 2));
    [mRip, fault] mRip("je", fault);
    [mMark, safe] mMark(safe);
    [mRaw, mScalarResult, k] return mRaw(mScalarResult(k));
}

intent MachineExprOp<i64>(f: 1..1408, k: 0..65535, s: 0..1408, narrowInt: 0..1, idx: -1..63, y: 0..262143) -> 0..0 {
    uses [MachineExpr, MachineExprUnary, MachineExprDiv, MachineUnaryChecks, MachineRaw, MachineImm, MachineRip, MachineEmit, MachinePush, MachinePop, MachineLocal, MachineRegisters, MachineResource, MachineBss, MachineBinaryCode, MachineBoolean, MachineRealBinary, MachineArithFault, MachineIntOp, MachineError];
    effects [op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mExprOp implements MachineExprOp {
    [mUnaryChecks, k] var checks: -1..2 = mUnaryChecks(k);
    [checks] if (checks >= 0) {
        [mExprUnary, k, checks] return mExprUnary(k, checks);
    }
    [k] if (k != "neg") {
        [mEmit, mPush] mEmit(mPush(0));
        [mExpr, f, y] mExpr(f, y);
        [mEmit, mRR] mEmit(mRR(137, 1, 0));
        [k] if (k == "span") {
            [idx] if (idx < 0) { [mError] return mError("invalid span"); }
            [mEmit, mLocal, idx] mEmit(mLocal(idx, 0));
            [mEmit, mRR] mEmit(mRR(137, 6, 0));
        }
        [mEmit, mPop] mEmit(mPop(0));
        [k, idx] if (k == "span" || k == "+" && idx == 3) {
            [mBss] var bss: 0..262143 = mBss(4097);
            [bss] if (bss < 80000) { [mError] return mError("invalid string buffer"); }
            [mRip, mResource, bss] mRip("lea rdi", mResource(bss, 4097));
            [mRip, k] return mRip("call", k == "span" ? "span" : "join");
        }
        [k] if (k != "fneg" && k != "sneg") {
            [mBinaryCode, k] var code: -14..15 = mBinaryCode(k);
            [code] if (code > 0) {
                [idx] if (idx != 0) { [mRip] mRip("call", "compare"); }
                else { [mEmit, mRR] mEmit(mRR(57, 0, 1)); }
                [mEmit, mBool, code] return mEmit(mBool(code));
            }
            [code] if (code < 0) {
                [code] var rc: 1..14 = -code;
                [rc] if (rc <= 4 || rc >= 11) {
                    [mRaw, mRealBinary, rc] mRaw(mRealBinary(rc));
                }
                [mImm] mImm(1, 9218868437227405311);
                [mRip] mRip("cmp rax rcx ja", "bad");
                [mRaw] return mRaw("48 31 d0 48 29 d0");
            }
        }
        [k] if (k == "/" || k == "%") {
            [mExprDiv, s, narrowInt, k] return mExprDiv(s, narrowInt, k);
        }
    }
    [k] if (k != "neg" && k != "*" && k != "+" && k != "-") {
        [mError] return mError("invalid operator");
    }
    [mEmit, mIntOp, k] mEmit(mIntOp(k));
    [mRip, mArithFault, s, k] mRip("jo", mArithFault(s != 0 ? 1 : 0, k));
    [narrowInt] if (narrowInt != 0) {
        [mRaw] mRaw("48 63 c8");
        [mRip] mRip("cmp rax rcx jne", "bad");
    }
    [] return 0;
}

intent MachineAddressBounds<i64>(s: 0..1408, d: 0..28168, named: 0..1, sw: -1..63, w: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [MachineEmit, MachineImm, MachineRip, MachineSlotLoad, MachineRegisters, MachineIndexGuard, MachineError];
    effects [lengthName, lengthSlot, extent, size, mPos, mImage, mImage2, mRefCount, mRefs, failAt];
    ensures result == 0;
}
proc mAddressBounds implements MachineAddressBounds {
    [lengthName, d] var ld: 0..65535 = lengthName[d];
    [s, ld, named] if (s != 0 && (ld != 0 || named != 0)) {
        [named] if (named != 0) {
            [sw] if (sw < 0) { [mError] return mError("invalid width slot"); }
            [mEmit, mSlotLoad, sw] mEmit(mSlotLoad(sw, 2));
        } else { [mImm, w] mImm(2, w); }
        [ld] if (ld != 0) {
            [mEmit, mSlotLoad, lengthSlot, d] mEmit(mSlotLoad(lengthSlot[d], 1));
        } else { [mImm, extent, d] mImm(1, extent[d]); }
        [mEmit, mRR] mEmit(mRR(41, 1, 2));
        [mRip] mRip("jb", "bad");
        [mRip] return mRip("cmp rax rcx ja", "bad");
    }
    [s, d] if (s == 0 && d > 512) { [mError] return mError("invalid buffer index"); }
    [s, extent, size, d] var cap: 0..2097152 = s != 0 ? extent[d] : size[d];
    [cap, w] if (cap < 1 || w < 1 || w > 1024 || w > cap) { [mError] return mError("invalid index guard"); }
    [mEmit, mIndexGuard, cap, w] mEmit(mIndexGuard(cap, w));
    [mRip, s] return mRip("ja", s != 0 ? "bad" : "fault:buffer bounds");
}

// An indexed store must finish checking its destination before evaluating
// its RHS. Check the entire slice as an unsigned offset <= length - width.
// Checked arrays hold a pointer in a frame slot. Raw buffers have a label.
intent MachineAddress<i64>(f: 1..1408, e: 0..262143) -> 0..0 {
    uses [MachineExpr, MachineAddressBounds, MachineEmit, MachineRip, MachineSlotLoad, MachineRaw, MachineError];
    effects [op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mAddress implements MachineAddress {
    [target, e] var d: -1..65535 = target[e];
    [op, e, child] var width: 0..262143 = op[e] == "slice" ? child[e * 8 + 1] : 0;
    [width, op] var named: 0..1 = op[width] == "id" ? 1 : 0;
    [width, val] var w: -9223372036854775808..9223372036854775807 = width != 0 ? val[width] : 1;
    [spec, f] var s: 0..1408 = spec[f];
    [slot, width] var sw: -1..63 = slot[width];
    [slot, e] var se: -1..63 = slot[e];
    [mExpr, f, child, e] mExpr(f, child[e * 8]);
    [d] if (d < 0 || d > 28168) { [mError] return mError("invalid address target"); }
    [mAddressBounds, s, d, named, sw, w] mAddressBounds(s, d, named, sw, w);
    [s, d] if (s != 0 && d < 27656) {
        [se] if (se < 0) { [mError] return mError("invalid array slot"); }
        [mEmit, mSlotLoad, se] mEmit(mSlotLoad(se, 1));
    } else {
        [mRip, d] mRip("lea rcx", 71000 + d % 27656);
    }
    [mRaw] return mRaw("48 8d 04 c1");
}

// Expression results live in RAX. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
intent MachineExpr<i64>(f: 1..1408, e: 0..262143) -> 0..0 {
    uses [MachineExpr, MachineExprShader, MachineExprCall, MachineExprOp, MachineAddress, MachineImm, MachineRip, MachineEmit, MachineLocal, MachineResource, MachineLit, MachineBss, MachineNewLabel, MachineMark, MachineRegisters, MachineRaw, MachineScalarResult, MachineError];
    effects [op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mExpr implements MachineExpr {
    [op, e] var k: 0..65535 = op[e];
    [spec, f] var s: 0..1408 = spec[f];
    [s, effectList] var pure: 0..1 = s != 0 && effectList[s] == 0 ? 1 : 0;
    [val, e] var v: -9223372036854775808..9223372036854775807 = val[e];
    [target, e] var g: -1..65535 = target[e];
    [slot, e] var idx: -1..63 = slot[e];
    [e] var e8: 0..2097144 = e * 8;
    [k, pure, v] if (k == "num" || k == "text" && pure == 0 && v == 0) {
        [mImm, v] return mImm(0, v);
    }
    [k] if (k == "id") {
        [s, g] if (s == 0 && g != 0 || g >= 27656) {
            [g] if (g < 0) { [mError] return mError("invalid id target"); }
            [mRip, g] return mRip("lea rax", 71000 + g % 27656);
        }
        [idx] if (idx < 0) { [mError] return mError("invalid id slot"); }
        [mEmit, mLocal, idx] return mEmit(mLocal(idx, 0));
    }
    [k] if (k == "text") {
        [v] if (v < 0 || v > 65535) { [mError] return mError("invalid text handle"); }
        [pure] if (pure != 0) {
            [mLit, v] var sym: 0..262143 = mLit(v);
            [sym, e] if (sym < 80000 || e < 1) { [mError] return mError("invalid text label"); }
            [mRip, mResource, sym, e] return mRip("lea rax", mResource(sym, e));
        }
        [mBss] var cell: 0..262143 = mBss(8);
        [mNewLabel] var ready: 80000..262143 = mNewLabel();
        [mRip, cell] mRip("load rax", cell);
        [mRip, ready] mRip("test rax jne", ready);
        [mRip, mLit, v] mRip("lea rax", mLit(v));
        [mRip] mRip("call", "cstr");
        [mRip, cell] mRip("store rax", cell);
        [mMark, ready] return mMark(ready);
    }
    [e, k] if (e == 0 || k == "call") {
        [mFlags] var api: -1..2147483647 = mFlags[4];
        [api] if (api >= 2 && api <= 4) {
            [mExprShader, f, e, api] return mExprShader(f, e, api);
        }
        [mExprCall, f, e] return mExprCall(f, e);
    }
    [k, s, g, extent] if (k == "slice" || k == "at" && (s == 0 || g >= 0 && g <= 28168 && extent[g] != 0)) {
        [mAddress, f, e] mAddress(f, e);
        [k] if (k == "slice") { [] return 0; }
        [mRaw] return mRaw("48 8b 00");
    }
    [s, wide] var narrowInt: 0..1 = s != 0 && wide[s] == 0 ? 1 : 0;
    [child, e8] var y: 0..262143 = child[e8 + 1];
    [child, e8] var z: 0..262143 = child[e8 + 2];
    [mExpr, f, child, e8] mExpr(f, child[e8]);
    [k] if (k == "at") {
        [idx] if (idx < 0) { [mError] return mError("invalid string slot"); }
        [mEmit, mRR] mEmit(mRR(137, 2, 0));
        [mEmit, mLocal, idx] mEmit(mLocal(idx, 0));
        [mEmit, mRR] mEmit(mRR(137, 6, 0));
        [mRip] mRip("call", "length");
        [mRip] mRip("cmp rdx rax jae", "bad");
        [mRaw] return mRaw("0f b6 04 16");
    }
    [k] if (k == "#") { [mRip] return mRip("call", "length"); }
    [k] if (k == "&&" || k == "||" || k == "?:") {
        [mNewLabel] var other: 80000..262143 = mNewLabel();
        [mRip, k, other] mRip(k == "||" ? "test rax jne" : "test rax je", other);
        [mExpr, f, y] mExpr(f, y);
        [k] if (k == "?:") {
            [mNewLabel] var done: 80000..262143 = mNewLabel();
            [mRip, done] mRip("jmp", done);
            [mMark, other] mMark(other);
            [mExpr, f, z] mExpr(f, z);
            [mMark, done] return mMark(done);
        }
        [mMark, other] mMark(other);
        [s] if (s != 0) { [] return 0; }
        [mRaw, mScalarResult, k] return mRaw(mScalarResult(k));
    }
    [mExprOp, f, k, s, narrowInt, idx, y] return mExprOp(f, k, s, narrowInt, idx, y);
}

// XMM0 receives both lanes as keys. Each operation converts its operands
// to bit patterns and its result back, with the scalar finite check.
intent MachineVector<i64>(f: 1..1408, a: 0..262143, b: 0..262143) -> 0..0 {
    uses [MachineEmit, MachinePairMemory, MachineExpr, MachineRaw, MachineAddress, MachineVectorOp, MachineRip, MachineVector];
    effects [op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mVector implements MachineVector {
    [op, a] var k: 0..65535 = op[a];
    [b, k] if (b == 0 && k == "at") { [mEmit, mPairMemory] return mEmit(mPairMemory(0)); }
    [child, a] var a0: 0..262143 = child[a * 8];
    [child, a] var a1: 0..262143 = child[a * 8 + 1];
    [child, b] var b0: 0..262143 = b != 0 ? child[b * 8] : 0;
    [child, b] var b1: 0..262143 = b != 0 ? child[b * 8 + 1] : 0;
    [k, val, a0, b0] if (k == "num" || k == "id" || k == "at" && val[a0] == val[b0]) {
        [mExpr, f, a] mExpr(f, a);
        [mRaw] return mRaw("66 48 0f 6e c0 66 0f 6c c0");
    }
    [k] if (k == "at") {
        [mAddress, f, b] mAddress(f, b);
        [mAddress, f, a] mAddress(f, a);
        [mRaw] return mRaw("f3 0f 6f 00");
    }
    [mVector, f, a0, b0] mVector(f, a0, b0);
    [k] if (k == "fneg") { [mRaw] return mRaw("66 0f ef d2 66 0f fb d0 66 0f 6f c2"); }
    [mRaw] mRaw("48 83 ec 10 f3 0f 7f 04 24");
    [mVector, f, a1, b1] mVector(f, a1, b1);
    [mRaw, mVectorOp, k] mRaw(mVectorOp(k));
    [mRip] mRip("cmp rax rcx ja", "bad");
    [mRaw] mRaw("66 0f 70 d8 ee 66 48 0f 7e d8");
    [mRip] mRip("cmp rax rcx ja", "bad");
    [mRaw] return mRaw("66 0f ef c2 66 0f fb c2");
}

// One capacity packet per live local. A released or moved pointer is
// zero at runtime, so other control paths keep the same cleanup plan.

intent MachineRecordSource<i64>(site: 0..129048577, tag: 0..65536) -> 0..0 {
    uses [];
    effects [mFlags, mHistory, mPos, mBias];
    ensures result == 0;
}
proc mRecordSource implements MachineRecordSource {
    [mFlags] var fp: -1..2147483647 = mFlags[20];
    [fp] if (fp < 1 || fp > 1048575) { [] return 0; }
    [mPos] var off: 0..8388608 = mPos[0];
    [mBias] var bi: 0..7168 = mBias[0];
    [mHistory, fp, off, bi, site] mHistory[fp - 1] = (off + bi) * 134217728 + site;
    [mHistory, fp, tag] mHistory[fp] = tag;
    [mFlags, fp] mFlags[20] = fp < 1048574 ? fp + 2 : 1048575;
    [] return 0;
}

intent MachineBlockWhileSimd<i64>(f: 1..1408, sf: 0..1408, i: 1..16383) -> 0..0 {
    uses [MachineLane, MachineNewLabel, MachineEmit, MachineSlotLoad, MachineMark, MachinePairCounter, MachineRip, MachineVector, MachinePairMemory, MachineLocal, MachineRegisters];
    effects [updateSize, updateIndex, yes, lhs, rhs, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, realText, realExpr, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBlockWhileSimd implements MachineBlockWhileSimd {
    [updateSize, sf, updateIndex] var idx: 0..262143 = updateSize[sf] == 1 ? updateIndex[sf * 16] : 0;
    [idx, op] if (idx == 0 || op[idx] != "id") { [] return 0; }
    [target, idx] var ti: -1..65535 = target[idx];
    [yes, i] var yi: 0..16383 = yes[i];
    [lhs, yi] var dest: 0..262143 = lhs[yi];
    [rhs, yi] var formula: 0..262143 = rhs[yi];
    [target, dest] var td: -1..65535 = target[dest];
    [slot, dest] var sd: -1..63 = slot[dest];
    [slot, idx] var si: -1..63 = slot[idx];
    [slot, child, dest] var sc: -1..63 = slot[child[dest * 8]];
    [ti, td, sd, si, sc] if (ti <= 0 || td <= 0 || td > 28168 || td != ti || sd < 0 || si < 0 || sc < 0) { [] return 0; }
    [mLane, formula, td, dest] if (mLane(formula, 0, td, dest) == 0) { [] return 0; }
    [mNewLabel] var again: 80000..262143 = mNewLabel();
    [mNewLabel] var tail: 80000..262143 = mNewLabel();
    [mEmit, mSlotLoad, sd] mEmit(mSlotLoad(sd, 8));
    [mEmit, mSlotLoad, si] mEmit(mSlotLoad(si, 9));
    [mMark, again] mMark(again);
    [mEmit, mPairCounter] mEmit(mPairCounter(0));
    [mRip, tail] mRip("jb", tail);
    [mVector, f, formula] mVector(f, formula, 0);
    [mEmit, mPairMemory] mEmit(mPairMemory(1));
    [mEmit, mPairCounter] mEmit(mPairCounter(1));
    [mEmit, mPairCounter] mEmit(mPairCounter(2));
    [mRip, again] mRip("jmp", again);
    [mMark, tail] mMark(tail);
    [mEmit, mLocal, si] mEmit(mLocal(si, 0));
    [mEmit, mRR] mEmit(mRR(41, 0, 9));
    [mEmit, mLocal, sc] return mEmit(mLocal(sc, 1));
}

intent MachineBlockHeapIfFinish<i64>(source: 0..16383, sInit: -1..63, branch: 80000..262143, n: 0..64) -> 0..0 {
    uses [MachineEmit, MachineLocal, MachineRip, MachineNewLabel, MachineMark];
    effects [memOffset, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mBlockHeapIfFinish implements MachineBlockHeapIfFinish {
    [source] if (source != 0) {
        [memOffset, source] var sMo: -1..1024 = memOffset[source];
        [sMo, sInit] if (sMo >= 0 && sMo / 2 <= 63 && sInit >= 0) {
            [mNewLabel] var reuse: 80000..262143 = mNewLabel();
            [mNewLabel] var ready: 80000..262143 = mNewLabel();
            [mEmit, mLocal, sMo] mEmit(mLocal(sMo / 2, 0));
            [mRip, branch] mRip("cmp rax rcx ja", branch);
            [mRip, reuse] mRip("je", reuse);
            [mRip] mRip("call", "try_heap");
            [mRip, ready] mRip("jmp", ready);
            [mMark, reuse] mMark(reuse);
            [mEmit, mLocal, sInit] mEmit(mLocal(sInit, 0));
            [mMark, ready] mMark(ready);
        }
    } else {
        [mRip] mRip("call", "try_heap");
    }
    [n] if (n < 64) {
        [mEmit, mLocal, n] return mEmit(mLocal(n, 1));
    }
    [] return 0;
}

intent MachineBlockHeapIf<i64>(destDecl: 0..16383, branch: 80000..262143, n: 0..64) -> 0..0 {
    uses [MachineEmit, MachineSlotLoad, MachineLocal, MachineRip, MachineImm, MachineRegisters, MachineBlockHeapIfFinish];
    effects [rhs, memOffset, lengthSlot, op, target, slot, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mBlockHeapIf implements MachineBlockHeapIf {
    [rhs, destDecl] var init: 0..262143 = rhs[destDecl];
    [memOffset, destDecl] var mo: -1..1024 = memOffset[destDecl];
    [mo] if (mo < 0) { [] return 0; }
    [mo] var capacity: 0..512 = mo / 2;
    [capacity] if (capacity > 63) { [] return 0; }
    [lengthSlot, destDecl] var dLen: 0..63 = lengthSlot[destDecl];
    [op, init, target] var srcT: -1..65535 = op[init] == "id" ? target[init] : 0;
    [srcT] var source: 0..16383 = srcT > 0 && srcT < 16384 ? srcT : 0;
    [slot, init] var sInit: -1..63 = slot[init];
    [source] if (source != 0) {
        [lengthSlot, source] var sLen: 0..63 = lengthSlot[source];
        [mEmit, mSlotLoad, dLen] mEmit(mSlotLoad(dLen, 1));
        [mEmit, mLocal, sLen] mEmit(mLocal(sLen, 0));
        [mRip, branch] mRip("cmp rax rcx ja", branch);
    }
    [mEmit, mLocal, capacity] mEmit(mLocal(capacity, 0));
    [mImm] mImm(1, 1048576);
    [mRip, branch] mRip("cmp rax rcx ja", branch);
    [mEmit, mRR] mEmit(mRR(137, 1, 0));
    [dLen, capacity] if (dLen != capacity) {
        [mEmit, mLocal, dLen] mEmit(mLocal(dLen, 0));
        [mRip, branch] mRip("cmp rax rcx ja", branch);
    }
    [mBlockHeapIfFinish, source, sInit, branch, n] return mBlockHeapIfFinish(source, sInit, branch, n);
}

intent MachineBlockHeapVar<i64>(f: 1..1408, i: 1..16383, n: 0..63, e: 0..262143) -> 0..0 {
    uses [MachineEmit, MachineSlotLoad, MachineNewLabel, MachineRip, MachineRaw, MachineLocal, MachineMark, MachineImm, MachineExpr, MachineHeapBind];
    effects [heapResult, memOffset, mHeapLive, mHeapUse, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBlockHeapVar implements MachineBlockHeapVar {
    [op, e] var oe: 0..65535 = op[e];
    [memOffset, i] var mo: -1..1024 = memOffset[i];
    [slot, e] var se: -1..63 = slot[e];
    [target, e] var te: -1..65535 = target[e];
    [lengthSlot, i] var iLen: 0..63 = lengthSlot[i];
    [oe] if (oe == "id") {
        [se] if (se >= 0) {
            [mo] if (mo >= 0 && mo % 2 != 0) {
                [mEmit, mSlotLoad, n] mEmit(mSlotLoad(n, 7));
                [mEmit, mSlotLoad, se] mEmit(mSlotLoad(se, 6));
                [mNewLabel] var retained: 80000..262143 = mNewLabel();
                [mRip, retained] mRip("cmp rdi rsi je", retained);
                [te] if (te >= 0 && te <= 28168) {
                    [mEmit, mSlotLoad, lengthSlot, te] mEmit(mSlotLoad(lengthSlot[te], 1));
                }
                [mRaw] mRaw("f3 48 a5");
                [mHeapLive, se] var hl: 0..8589934591 = mHeapLive[se];
                [mEmit, hl] mEmit(hl);
                [mEmit, mLocal, se] mEmit(mLocal(se, 0));
                [mRip] mRip("call", "free");
                [mMark, retained] mMark(retained);
            } else {
                [mEmit, mLocal, se] mEmit(mLocal(se, 0));
                [mEmit, mLocal, n] mEmit(mLocal(n, 1));
            }
            [mImm] mImm(0, 0);
            [mEmit, mLocal, se] mEmit(mLocal(se, 1));
        }
    } else {
        [oe, te, heapResult, spec] var returned: 0..1 = oe == "call" && te >= 0 && te <= 1408 && heapResult[spec[te]] != 0 ? 1 : 0;
        [mo] if (mo < 0 || mo % 2 == 0) {
            [returned] if (returned != 0) {
                [mImm] mImm(0, 0);
            } else {
                [mEmit, mSlotLoad, iLen] mEmit(mSlotLoad(iLen, 1));
                [mRip] mRip("call", "alloc");
            }
            [mEmit, mLocal, n] mEmit(mLocal(n, 1));
        }
        [oe] if (oe == "call") {
            [mExpr, f, e] mExpr(f, e);
        }
        [returned] if (returned != 0) {
            [mEmit, mLocal, n] mEmit(mLocal(n, 1));
        }
    }
    [mo] if (mo >= 0 && mo <= 15) {
        [mHeapBind, mHeapLive, n, mHeapUse, mo] mHeapBind(mHeapLive[n, 1], mHeapUse, mo);
    }
    [] return 0;
}

intent MachineBlockVarScalar<i64>(f: 1..1408, i: 1..16383, n: 0..64, e: 0..262143, l: 0..262143, tl: -1..65535) -> 0..0 {
    uses [MachineExpr, MachineBlockHeapVar, MachineRip, MachineResource, MachineBss, MachineEmit, MachineRegisters, MachineImm, MachineLocal, MachineRaw, MachineError];
    effects [varUnit, heapCells, heapResult, memOffset, mHeapLive, mHeapUse, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBlockVarScalar implements MachineBlockVarScalar {
    [extent, i] var w: 0..2097152 = extent[i];
    [l, w] if (l == 0 && w != 0) {
        [heapCells, i] if (heapCells[i] != 0) {
            [n] if (n < 64) {
                [mBlockHeapVar, f, i, n, e] mBlockHeapVar(f, i, n, e);
            }
        } else {
            [n, w] if (n < 64 && w <= 1024) {
                [mBss, w] var sym: 0..262143 = mBss(8 * w);
                [sym] if (sym < 80000) {
                    [mError] return mError("invalid local storage");
                }
                [mRip, mResource, sym, w] mRip("lea rax", mResource(sym, 8 * w));
                [mEmit, mLocal, n] mEmit(mLocal(n, 1));
                [mEmit, mRR] mEmit(mRR(137, 7, 0));
                [mImm, w] mImm(1, w);
                [mRaw] mRaw("31 c0 f3 48 ab");
            }
        }
        [] return 0;
    }
    [l, slot, n] var destSlot: -1..64 = l != 0 ? slot[l] : n;
    [l, tl, varUnit, i] var vu: 0..65535 = l != 0 ? (tl >= 0 && tl <= 28168 ? varUnit[tl] : 0) : varUnit[i];
    [mExpr, f, e] mExpr(f, e);
    [vu] if (vu == "$string") {
        [mBss] var ssym: 0..262143 = mBss(4097);
        [ssym] if (ssym < 80000) {
            [mError] return mError("invalid string storage");
        }
        [mRip, mResource, ssym] mRip("lea rdi", mResource(ssym, 4097));
        [mRip] mRip("call", "copy");
    }
    [destSlot] if (destSlot >= 0 && destSlot <= 63) {
        [mEmit, mLocal, destSlot] return mEmit(mLocal(destSlot, 1));
    }
    [] return 0;
}

intent MachineBlockVarSet<i64>(f: 1..1408, i: 1..16383, n: 0..64, k: 0..65535, e: 0..262143) -> 0..16383 {
    uses [MachineLane, MachineVector, MachineAddress, MachineEmit, MachinePush, MachineExpr, MachinePop, MachineRaw, MachineBlockVarScalar];
    effects [lhs, rhs, after, action, varUnit, heapCells, heapResult, memOffset, mHeapLive, mHeapUse, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, realText, realExpr, mShaderMem, mWords, mFlags, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result >= 0 && result <= 16383;
}
proc mBlockVarSet implements MachineBlockVarSet {
    [lhs, i] var l: 0..262143 = lhs[i];
    [after, i] var pair: 0..16383 = after[i];
    [lhs, pair] var m: 0..262143 = lhs[pair];
    [target, l] var tl: -1..65535 = target[l];
    [rhs, pair] var rp: 0..262143 = rhs[pair];
    [op, l] var ol: 0..65535 = op[l];
    [action, pair] var ap: 0..65535 = action[pair];
    [k, l, pair, m, ap, ol, tl] if (k == "set" && l != 0 && pair != 0 && m != 0 && ap == "set" && ol == "at" && tl >= 0 && tl <= 28168) {
        [mLane, l, m, tl, e, rp] if (mLane(l, m, tl, l) != 0 && mLane(e, rp, tl, l) != 0) {
            [mVector, f, e, rp] mVector(f, e, rp);
            [mRaw] mRaw("48 83 ec 10 f3 0f 7f 04 24");
            [mAddress, f, m] mAddress(f, m);
            [mAddress, f, l] mAddress(f, l);
            [mRaw] mRaw("f3 0f 6f 04 24 48 83 c4 10 f3 0f 7f 00");
            [pair] return pair;
        }
    }
    [l, ol] if (l != 0 && ol == "at") {
        [mAddress, f, l] mAddress(f, l);
        [mEmit, mPush] mEmit(mPush(0));
        [mExpr, f, e] mExpr(f, e);
        [mEmit, mPop] mEmit(mPop(1));
        [mRaw] mRaw("48 89 01");
        [i] return i;
    }
    [mBlockVarScalar, f, i, n, e, l, tl] mBlockVarScalar(f, i, n, e, l, tl);
    [i] return i;
}

intent MachineBlockControl<i64>(f: 1..1408, sf: 0..1408, i: 1..16383, n: 0..64, k: 0..65535, e: 0..262143) -> 0..0 {
    uses [MachineNewLabel, MachineBlockWhileSimd, MachineMark, MachineBlockHeapIf, MachineExpr, MachineRip, MachineBlock];
    effects [yes, no, stLine, lhs, after, action, varUnit, heapCells, heapResult, memOffset, mHeapLive, mHeapUse, updateSize, updateIndex, rhs, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, realText, realExpr, divergesFn, mShaderMem, mWords, mFlags, mHistory, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBlockControl implements MachineBlockControl {
    [yes, i] var destDecl: 0..16383 = yes[i];
    [no, i] var noDecl: 0..16383 = no[i];
    [heapCells, destDecl] var hDest: 0..1048576 = heapCells[destDecl];
    [memOffset, destDecl] var moDest: -1..1024 = memOffset[destDecl];
    [mNewLabel] var branch: 80000..262143 = mNewLabel();
    [mNewLabel] var done: 80000..262143 = mNewLabel();
    [k] if (k == "while") {
        [mBlockWhileSimd, f, sf, i] mBlockWhileSimd(f, sf, i);
        [mMark, branch] mMark(branch);
    }
    [k, hDest, moDest] if (k == "if" && hDest != 0 && moDest >= 0 && moDest % 2 != 0) {
        [mBlockHeapIf, destDecl, branch, n] mBlockHeapIf(destDecl, branch, n);
    } else {
        [mExpr, f, e] mExpr(f, e);
    }
    [mRip, k, done, branch] mRip("test rax je", k == "while" ? done : branch);
    [mBlock, f, destDecl, n] mBlock(f, destDecl, n);
    [k] if (k == "while") {
        [mRip, branch] mRip("jmp", branch);
    } else {
        [noDecl] if (noDecl != 0) {
            [mRip, done] mRip("jmp", done);
        }
        [mMark, branch] mMark(branch);
        [mBlock, f, noDecl, n] mBlock(f, noDecl, n);
    }
    [mMark, done] return mMark(done);
}

intent MachineBlockCleanup<i64>(sf: 0..1408, af: 0..8, first: 0..64, n: 0..64, returning: 0..1) -> 0..0 {
    uses [MachineHeapLeave, MachineEmit, MachinePush, MachineLocal, MachineRip, MachinePop, MachineTracksDepth, MachineReturn];
    effects [mHeapLive, divergesFn, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mBlockCleanup implements MachineBlockCleanup {
    [returning, af, first] var j: 0..64 = returning != 0 ? af : first;
    [] var save: 0..1 = 0;
    [j, n] while (j < n)
        invariant [j, save] j >= 0 && j <= 64 && save >= 0 && save <= 1;
        decreases [j] 64 - j;
    {
        [mHeapLive, j] if (mHeapLive[j] != 0) {
            [mHeapLeave, mHeapLive, j, first] var packet: 0..8589934591 = mHeapLeave(mHeapLive[j, 1], j, first);
            [returning, save] if (returning != 0 && save == 0) {
                [mEmit, mPush] mEmit(mPush(0));
                [] save = 1;
            }
            [mEmit, packet] mEmit(packet);
            [mEmit, mLocal, j] mEmit(mLocal(j, 0));
            [mRip] mRip("call", "free");
        }
        [j] j = j + 1;
    }
    [returning] if (returning != 0) {
        [save] if (save != 0) {
            [mEmit, mPop] mEmit(mPop(0));
        }
        [mTracksDepth, sf, divergesFn] if (mTracksDepth(sf, divergesFn[sf]) != 0) {
            [mRip] mRip("dec", "depth");
        }
        [mEmit, mReturn] return mEmit(mReturn());
    }
    [] return 0;
}

// Both arms start at the same lexical slot. Declarations in a nested
// block cannot advance the parent's cursor. Proof statements emit no code.
intent MachineBlock<i64>(f: 1..1408, i: 0..16383, n: 0..64) -> 0..0 {
    uses [MachineRecordSource, MachineBlockControl, MachineBlockVarSet, MachineExpr, MachineEmit, MachineLocal, MachineRip, MachineImm, MachineBlockCleanup];
    effects [yes, no, stLine, lhs, after, action, varUnit, heapCells, heapResult, memOffset, mHeapLive, mHeapUse, updateSize, updateIndex, rhs, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, realText, realExpr, divergesFn, mShaderMem, mWords, mFlags, mHistory, mLinkSlot, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBlock implements MachineBlock {
    [n] var first: 0..64 = n;
    [i] var curI: 0..16383 = i;
    [n] var curN: 0..64 = n;
    [spec, f] var sf: 0..1408 = spec[f];
    [arity, f] var af: 0..8 = arity[f];
    [] var returning: 0..1 = 0;
    [] var rem: 0..16384 = 16384;
    [curI, returning, rem] while (curI != 0 && returning == 0 && rem > 0)
        invariant [curI, returning, curN, rem] curI >= 0 && curI <= 16383 && returning >= 0 && returning <= 1 && curN >= 0 && curN <= 64 && rem >= 0 && rem <= 16384;
        decreases [rem] rem;
    {
        [mRecordSource, stLine, curI] mRecordSource(stLine[curI], 0);
        [action, curI] var k: 0..65535 = action[curI];
        [rhs, curI] var e: 0..262143 = rhs[curI];
        [curI] var stepI: 0..16383 = curI;
        [k] if (k == "if" || k == "while") {
            [mBlockControl, f, sf, curI, curN, k, e] mBlockControl(f, sf, curI, curN, k, e);
        }
        [k] if (k == "var" || k == "set") {
            [mBlockVarSet, f, curI, curN, k, e] stepI = mBlockVarSet(f, curI, curN, k, e);
            [k, curN] if (k == "var" && curN < 64) { [curN] curN = curN + 1; }
        }
        [k] if (k == "return") {
            [mExpr, f, e] mExpr(f, e);
            [] returning = 1;
        }
        [k] if (k == "release") {
            [target, e] var te: -1..65535 = target[e];
            [slot, e] var se: -1..63 = slot[e];
            [te, se, heapCells] if (te >= 0 && te < 16384 && se >= 0 && heapCells[te] != 0) {
                [mHeapLive, se] var hl: 0..8589934591 = mHeapLive[se];
                [mEmit, hl] mEmit(hl);
                [mEmit, mLocal, se] mEmit(mLocal(se, 0));
                [mRip] mRip("call", "free");
                [mImm] mImm(0, 0);
                [mEmit, mLocal, se] mEmit(mLocal(se, 1));
            }
        }
        [k] if (k == "do" || k == "stream") {
            [k, child, e] var ce: 0..262143 = k == "stream" ? child[e * 8] : e;
            [mExpr, f, ce] mExpr(f, ce);
        }
        [after, stepI] curI = after[stepI];
        [rem] rem = rem - 1;
    }
    [mBlockCleanup, sf, af, first, curN, returning] return mBlockCleanup(sf, af, first, curN, returning);
}

// Each half of this 8 MiB bank holds a directory and a variable-length
// stream per reachable checked body. Positive packets use mEmit's 1..7
// byte encoding. Negative words replace four bytes: -1..-9 for runtime
// names, -65537..-69632 for checked calls, -100001..-108192 for private
// storage, -368930..-631070 for literals and delta-2000000 for jumps.
// Source maps use this same bank only when native reuse is disabled.

unverified proc mFunction(f) uses [divergesFn,mTracksDepth,mFlags,mSourcePoint,fnName,fnLine,nodeLine,mLive,mCacheSlot,mCacheRoom,mCachePublish,mCacheByte,mCacheStep,mLinkId,mLinkSlot,mHeapUse,nf,stTop,action,mBodyForm,mEmit,mResourceAt,mRuntimeName,op,mError,mBss,mLit,val,rhs,mCountCode,mRuntimeCode,mImage2,mReadPlane,mRefPlace,mMark,mPos,mRefCount,mNext,mCacheBase,mCacheCapacity,mCacheAdmit,mReuseLabels,mMarker,spec,incremental,cacheOpen,capture,showSource,interfaceMatch,nodeCount,put,num,order,uses,edge,impl,seen,cacheGet,mHistory,mWordPacket,mRel,codeHits,cachePut,emitted,mPrologue,body,mBlock,arity,mRip,mExpr,nodeExpr,mLocal,dataSlot,mReturn,mImage,mRefs,mSymbols,mBias] {
    // Raw procedures are local to a single unit. They have no module
    // slot and must never index the checked link table, even on a miss.
    [spec,f] var s = spec[f];
    [body,f] var bf = body[f];
    [nodeCount,f] var ncf = nodeCount[f];
    [f] var f32 = f*32;
    [mLinkId,f,s,mLinkSlot] var objectId = mLinkId(f,s ? mLinkSlot[f] : 0);
    [mMark,objectId] mMark(65536+objectId);
    [mPos] var start = mPos[0];
    [mRefCount] var refs = mRefCount[0];
    [mNext] var labels = mNext[0];
    // Relative expression positions are fixed by the complete body key
    // and the original dataflow order. Bind before retiring this batch.
    [bf,rhs,nodeExpr,f32] var anchor = bf ? rhs[bf] : nodeExpr[f32];
    [incremental,s,cacheOpen,mFlags] var saving = !mFlags[20] && incremental[0] && s && cacheOpen(0)==2;
    [saving,mHistory] var bank=saving ? mHistory[0] : 0;
    [saving,mCacheSlot,bank,objectId] var place=saving ? mCacheSlot(bank,objectId,0) : 0;
    [saving,mHistory,bank] var dest=saving ? bank+mHistory[1] : 0;
    [] var room=0;
    [] var total=0;
    [] var i = 0;
    [saving] if (saving) {
        [mCacheRoom,mHistory,place] room=mCacheRoom(mHistory[place,1],mHistory[1]);
        [capture] capture();
        // A match and its expanded proc share a proof. Their comparison
        // nodes are allocated in different orders, so relative literal
        // offsets are interchangeable only within the same layout.
        [mLinkId,f,mLive] var globalId = mLinkId(f,mLive[f]);
        [mBodyForm,globalId,put,num] if (mBodyForm[globalId]>=2 && (put("match:") || num(mBodyForm[globalId]) || put(":"))) {}
        // Verification already checked the split in mode 4. It creates
        // no expressions, frame slots, labels or runtime instructions.
        [showSource,f] showSource(f,5);
        // An expanded assignment can share a proof with handwritten
        // statements. The original slice nodes still precede its copies,
        // shifting later string references. Keep the displacement of
        // each assignment and initializer in the native key relative to this body.
        [bf] if (bf) {
            [f] var next = f+1;
            [next,nf,body] while (next<=nf[0] && !body[next]) { [next] next = next+1; }
            [next,nf,body,stTop] var stop = next<=nf[0] ? body[next] : stTop[0]+1;
            [bf] var rowId = bf;
            [rowId,stop] while (rowId<stop) {
                [action,rowId] if (action[rowId]=="set" || action[rowId]=="var") {
                    [put] put("@");
                    [num,rhs,rowId,anchor] num(rhs[rowId]-anchor);
                }
                [rowId] rowId = rowId+1;
            }
        }
        // Compare the same interface rows already checked for proof reuse.
        [interfaceMatch,s] var same = interfaceMatch[s];
        // Canonical graph order alone does not identify frame slots.
        [i,ncf] while (i<ncf) {
            [put,num,order,f32,i] if (put(":") || num(order[f32+i]%32)) {}
            [i] i = i+1;
        }
        [uses,s] var d = uses[s];
        [edge,d] while (edge[d]) {
            [impl,seen,d] var g = impl[seen[d]];
            [put,num,mLinkId,g,mLinkSlot] if (put(":") || num(mLinkId(g,mLinkSlot[g]))) {}
            [same,interfaceMatch,seen,d] same = same && interfaceMatch[seen[d]];
            [d] d = d+1;
        }
        // Check the directory entry before borrowing its header. A miss
        // leaves both the label cursor and the output position untouched.
        [mCacheBase,bank,cacheGet,objectId,same,mHistory,mCacheSlot] var base =
            mCacheBase(bank,cacheGet(3,objectId,0),same,mHistory[mCacheSlot(bank,objectId,1)]);
        [base] if (base) {
            [mReuseLabels,mNext,mHistory,base,mCacheAdmit,mCacheCapacity,start] total =
                mReuseLabels(mNext,mHistory[base+1],
                    mCacheAdmit(mHistory[base,3],mCacheCapacity(base),start));
        }
        [total] if (total) {
            [room,total] var retain=total<=room;
            [] i=0;
            [i,total] while (i<total) {
                [mHistory,base,i] var word = mHistory[base+3+i];
                [retain] if (retain) { [mHistory,dest,i,word] mHistory[dest+3+i]=word; }
                [word] if (word<0) {
                    [word] if (word< -1000000) {
                        [mEmit,mWordPacket,word] mEmit(mWordPacket(word+2000000));
                    } else {
                        [word,mRuntimeName] var symbol = word>= -9 ? mRuntimeName(word) : -word;
                        // A replayed allocation still needs its runtime.
                        [word] if (word== -7 || word== -9) { [mHeapUse] mHeapUse[0] = 1; }
                        [word] if (word<= -100001) {
                            [mResourceAt,word,anchor] var source = mResourceAt(word,anchor);
                            [source,op] if (!source || source>0 && op[source]!="text") {
                                [mError] return mError("invalid cached resource");
                            }
                            [source,mBss,mLit,val] symbol = source<0 ? mBss(-source) : mLit(val[source]);
                        }
                        [mRel,symbol,mPos,mRefCount,mRefs] mRel(mPos,mRefCount,mRefs[mRefCount[0],1],symbol);
                    }
                } else { [mEmit,word] mEmit(word); }
                [i] i = i+1;
            }
            [mPos,start,mHistory,base] if (mPos[0]-start!=mHistory[base]) { [mError] return mError("invalid cached length"); }
            [codeHits] codeHits[0] = codeHits[0]+1;
            [retain] if (!retain) { [cachePut,objectId] return cachePut(3,objectId,0,""); }
            [mHistory,dest,base] mHistory[dest+1]=mHistory[base+1];
        }
    }
    [total] if (!total) {
        [emitted] emitted[0] = emitted[0]+1;
        [mFlags] if (mFlags[20]) {
            [mSourcePoint,mFlags,mHistory,mPos,mBias,fnLine,f,fnName] mSourcePoint(
                mFlags[20,1],mHistory[mFlags[20]-1,2],mPos[0],mBias[0],fnLine[f],fnName[f]);
        }
        [mPrologue,f,mTracksDepth,s,divergesFn] mPrologue(f,mTracksDepth(s,divergesFn[s]));
        [bf] if (bf) {
            [mBlock,f,bf,arity] mBlock(f,bf,arity[f]);
            [mRip] mRip("jmp","bad");
        } else {
            [] var j = 0;
            [j,ncf] while (j<ncf) {
                [order,f32,j] var rowId = order[f32+j];
                [mFlags] if (mFlags[20]) {
                    [mSourcePoint,mFlags,mHistory,mPos,mBias,nodeLine,rowId] mSourcePoint(
                        mFlags[20,1],mHistory[mFlags[20]-1,2],mPos[0],mBias[0],nodeLine[rowId],0);
                }
                [mExpr,f,nodeExpr,rowId] mExpr(f,nodeExpr[rowId]);
                [j] j = j+1;
                [j,ncf] if (j<ncf) {
                    [mEmit,mLocal,dataSlot,arity,f,rowId,ncf] mEmit(mLocal(dataSlot(0,arity[f],f,rowId,ncf),1));
                }
            }
            // Only checked expression bodies reach this exit.
            [mEmit,mReturn] mEmit(mReturn());
        }
        [mFlags] if (mFlags[20]) {
            [mSourcePoint,mFlags,mHistory,mPos,mBias] mSourcePoint(
                mFlags[20,1],mHistory[mFlags[20]-1,2],mPos[0],mBias[0],0,65536);
        }
        [saving] if (!saving) { [] return 0; }
        [mPos,start] var n=mPos[0]-start;
        [n,room] if (n>7*room) { [cachePut,objectId] return cachePut(3,objectId,0,""); }
        // Emit whole packets between references. A failed attempt
        // leaves the next free offset unchanged for smaller bodies.
        [] i=0;
        [i,n] while (i<n) {
            [room,total] if (total>=room) {
                [cachePut,objectId] return cachePut(3,objectId,0,"");
            }
            [refs,mRefCount,mRefs] var record=refs<mRefCount[0] ? mRefs[refs] : 0;
            [mCacheStep,i,record,mRefPlace,start,n] var step=mCacheStep(i,record ? mRefPlace(record)-start : n,n);
            [step] if (step<0) { [cachePut,objectId] return cachePut(3,objectId,0,""); }
            [] var packet=1;
            [step] if (!step) {
                [record] var label=record%262144;
                [label,mRuntimeCode,mMarker,record,labels,mSymbols,start,mBias,i,n,anchor] packet=
                    label<65536 ? mRuntimeCode(label) :
                    mMarker(record,labels,mSymbols[label],start+mBias[0],i,n,anchor);
                [packet] if (!packet) { [cachePut,objectId] return cachePut(3,objectId,0,""); }
                [refs] refs=refs+1;
                [] step=4;
            } else {
                [start,i,step] var j=start+i+step;
                [j,start,i] while (j>start+i) {
                    [j] j=j-1;
                    [packet,mCacheByte,j,mImage,mReadPlane,mImage2] packet=mCacheByte(packet,
                        j<1048576 ? mImage[j] : mReadPlane(mImage2[j%1048576],j/1048576));
                }
            }
            [mHistory,dest,total,packet] mHistory[dest+3+total]=packet;
            [total] total=total+1;
            [i,step] i=i+step;
        }
        [refs,mRefCount,total] if (!total || refs!=mRefCount[0]) { [cachePut,objectId] return cachePut(3,objectId,0,""); }
        [mHistory,dest] mHistory[dest+1]=0;
        [labels,mNext] while (labels<mNext[0]) {
            [mCountCode,mHistory,dest,labels,mSymbols] labels=mCountCode(mHistory[dest+1,1],labels,mSymbols[labels]%4);
        }
    }
    // Both paths have filled the label count and the packet stream.
    // Only the checked publisher may make the directory entry visible.
    [mCachePublish,mHistory,place,dest,bank,total,mPos,start] var saved=mCachePublish(
        mHistory[1,1],mHistory[place,1],mHistory[dest,3],
        bank/524288,total,mPos[0]-start,mHistory[dest+1],start);
    [cachePut,objectId,saved] return cachePut(3,objectId,0,saved);
}

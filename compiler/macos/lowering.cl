// Resolve a raw or typed global buffer symbol (1..512). Zero denotes a frame local.
intent ArmIsBranchOp(k:string) -> 0..1 {
    uses [];
    ensures result==(k=="&&" || k=="||" || k=="?:" ? 1 : 0);
}
fn armIsBranchOp implements ArmIsBranchOp {
    return [k] = k=="&&" || k=="||" || k=="?:" ? 1 : 0;
}

intent ArmEntryText(mode:262144..262145) -> string {
    uses [];
    ensures result == (mode==262145 ? "bl boundary;" : "bl input;");
}
fn armEntryText implements ArmEntryText {
    return [mode] = mode==262145 ? "bl boundary;" : "bl input;";
}

intent ArmNamedSlice(k:string,opY:string) -> 0..1 {
    uses [];
    ensures result==(k=="slice" && opY=="id" ? 1 : 0);
}
fn armNamedSlice implements ArmNamedSlice {
    return [k,opY] = k=="slice" && opY=="id" ? 1 : 0;
}

intent ArmLoadOrSave(exprId:-262143..262143) -> string {
    uses [];
    ensures result==(exprId>0 ? "hex 000040f9;" : "hex e00f1ff8;");
}
fn armLoadOrSave implements ArmLoadOrSave {
    return [exprId] = exprId>0 ? "hex 000040f9;" : "hex e00f1ff8;";
}

intent ArmLogicCond(k:string) -> 0..1 {
    uses [];
    ensures result==(k=="||" ? 1 : 0);
}
fn armLogicCond implements ArmLogicCond {
    return [k] = k=="||" ? 1 : 0;
}

intent ArmNarrow(s:0..1408,w:0..1) -> 0..1 {
    uses [];
    ensures result==(s!=0 && w==0 ? 1 : 0);
}
fn armNarrow implements ArmNarrow {
    return [s,w] = s!=0 && w==0 ? 1 : 0;
}

intent ArmGlobalSym(s:0..1408,g:-1..28168) -> 0..512 {
    uses [];
    requires s!=0 || g<=512;
    ensures result==(g>0 && (s==0 || g>=27656) ? (g>=27656 ? g-27656 : g) : 0);
}
fn armGlobalSym implements ArmGlobalSym {
    return [s,g] = g>0 && (s==0 || g>=27656) ? (g>=27656 ? g-27656 : g) : 0;
}

intent ArmTextMode<i64>(s:0..1408,eff:0..65535,v:-9223372036854775808..9223372036854775807) -> 0..2 {
    uses [];
    ensures result==(s>0 && eff==0 ? 1 : s>0 && v==0 ? 2 : 0);
}
fn armTextMode implements ArmTextMode {
    return [s,eff,v] = s>0 && eff==0 ? 1 : s>0 && v==0 ? 2 : 0;
}

intent ArmOutKind(unitName:string,isReal:-65535..65535) -> 0..2 {
    uses [];
    ensures result==(unitName=="$string" ? 1 : isReal!=0 ? 2 : 0);
}
fn armOutKind implements ArmOutKind {
    return [unitName,isReal] = unitName=="$string" ? 1 : isReal!=0 ? 2 : 0;
}

intent ArmCopyText(s:0..1408,eff:0..65535,unitName:string) -> 0..1 {
    uses [];
    ensures result==(s>0 && eff==0 && unitName=="$string" ? 1 : 0);
}
fn armCopyText implements ArmCopyText {
    return [s,eff,unitName] = s>0 && eff==0 && unitName=="$string" ? 1 : 0;
}

intent ArmCallCount(e:0..262143,g:0..1408,ar:0..8,cnt:0..262143,nc:0..32) -> 0..262143 {
    uses [];
    ensures result==(e!=0 ? (g!=0 ? ar : cnt) : nc);
}
fn armCallCount implements ArmCallCount {
    return [e,g,ar,cnt,nc] = e!=0 ? (g!=0 ? ar : cnt) : nc;
}

intent ArmAbsExpr<i64>(e:-262143..262143) -> 0..262143 {
    uses [];
    ensures result==(e<0 ? -e : e);
}
fn armAbsExpr implements ArmAbsExpr {
    return [e] = e<0 ? -e : e;
}

intent ArmValueExpr(k:2..7,r:0..262143,c0:0..262143) -> 0..262143 {
    uses [];
    ensures result==(k==5 ? c0 : r);
}
fn armValueExpr implements ArmValueExpr {
    return [k,r,c0] = k==5 ? c0 : r;
}

// Diverging checked procedures use the raw depth guard/decrement (signature 0).

// Direct labels form a disjoint bank below the ordinary and streaming
// entry points. Only raw-to-checked calls cross either boundary.
intent ArmCallee(caller:0..1408,callee:0..1408,streaming:0..3,id:1..1408) -> 65537..70408 {
    uses [];
    ensures result==id+(callee!=0 && (caller==0 || streaming!=0) ?
        (caller!=0 || streaming==0 ? 67000 : 69000) : 65536);
}
fn armCallee implements ArmCallee {
    return [caller,callee,streaming,id] = id+(callee>0 && (caller==0 || streaming>0) ?
        (caller>0 || streaming==0 ? 67000 : 69000) : 65536);
}

// MOVZ X0/X1,#count or LDR X0/X1,[FP,#8*slot]. The index is
// already saved. A named width is evaluated in the caller's frame.
intent ArmCount<i64>(amount:-1052738..2097152, named:0..65535, index:0..63, dest:0..1) -> 3531603968..4181786529 {
    uses [];
    requires named>0 || amount>=0 && amount<=1024;
    ensures result==(named==0 ? 3531603968+amount*32 : 4181722016+1024*index)+dest;
}
fn armCount implements ArmCount {
    return [named,index,amount,dest] = (named>0 ? 4181722016+1024*index : 3531603968+32*amount)+dest;
}

// The dynamic span width must fit before subtracting. B.LO signals
// unsigned borrow. Restore the saved index only on success.
intent ArmSliceGuard() -> string {
    uses [];
    ensures result == "hex 000001eb;b.lo bad;hex e10300aa e00741f8;";
}
fn armSliceGuard implements ArmSliceGuard {
    return [] =
        "hex 000001eb;b.lo bad;" + // subs x0,x0,x1
        "hex e10300aa e00741f8;"; // mov x1,x0; ldr x0,[sp],#16
}

// The dataflow row must belong to this function. Its position follows
// the parameters in the frame and determines STR X0's scaled offset.
intent ArmNodeStore<i64>(params:0..8, f:1..1408, rowId:32..45087, nodes:1..32) -> 4177527712..4177567648 {
    uses [];
    requires rowId>=f*32 && rowId<f*32+nodes;
    ensures result == 4177527712+1024*(params+rowId-f*32);
}
fn armNodeStore implements ArmNodeStore {
    let j [rowId,f,params] = params+(rowId-f*32);
    return [j] = 4177527712+1024*j;
}

// Test X1 for zero and then for -1. Only -1 requires comparing X0
// against the signed minimum. MOVN and MOVK form INT64_MIN (1)
// or the sign extension of INT32_MIN (2) in X2 before CCMP.
// CMN sets Z exactly for -1. MOVN and MOVK preserve it. CCMP
// compares X0 with the minimum only when Z was set, clearing Z otherwise.
intent ArmDivisionGuard(signature:0..1408,kind:string,narrowInt:0..1) -> string {
    uses [];
    requires kind=="/" || kind=="%";
    ensures result == "hex 3f0001ea;b.eq "+(signature!=0 ? "bad" : kind=="/" ? "fault:invalid division" : "fault:invalid remainder")+";hex 3f0400b1;"+
        (narrowInt==0 ? "hex e2ff9f92 0200a0f2 0200c0f2 0200f0f2" : "hex e2ff9f92 0200b0f2")+" 000042fa;b.eq "+
        (signature!=0 ? "bad" : kind=="/" ? "fault:invalid division" : "fault:invalid remainder")+";";
}
fn armDivisionGuard implements ArmDivisionGuard {
    let fault [signature,kind] = signature!=0 ? "bad" : kind=="/" ? "fault:invalid division" : "fault:invalid remainder";
    let materialize [narrowInt] = narrowInt==0 ? "hex e2ff9f92 0200a0f2 0200c0f2 0200f0f2" : "hex e2ff9f92 0200b0f2";
    return [fault,materialize] = "hex 3f0001ea;b.eq "+fault+";hex 3f0400b1;"+
        materialize+" 000042fa;b.eq "+fault+";";
}

// TST followed by CSET normalizes a raw logical result. Checked
// logical operands already contain zero or one. SDIV truncates
// towards zero and MSUB computes the remainder as n-q*d.
// ADDS, SUBS and NEGS signal signed overflow through V. For MUL the
// signed high half must equal the sign extension of the low half.
// Checked 32-bit results must also survive sign extension from W0.
// CSET is CSINC X0,XZR,XZR,!cond. Each comparison selects its
// inverse condition: NE, EQ, GE, LT, GT or LE. StringRule reserves
// mode three for concatenation and other nonzero modes for compare.
intent ArmArithmetic(k:string,isChecked:0..1,narrowInt:0..1,mode:0..3) -> string {
    uses [ArmDivisionGuard];
    requires (k=="+" || k=="-" || k=="neg" || k=="*" || k=="==" || k=="!=" ||
              k=="<" || k==">=" || k=="<=" || k==">" || k=="!" || k=="#" ||
              k=="&&" || k=="||" || k=="/" || k=="%" ||
              (isChecked==1 && (k=="f+" || k=="f-" || k=="f*" || k=="f/" || k=="fneg" || k=="s+" || k=="s-" || k=="s*" || k=="s/" || k=="sneg" || k=="toF64" || k=="truncI64" || k=="toF32" || k=="i:f32" || k=="s:f64" || k=="sqrt" || k=="s:sqrt" || k=="f32Bits" || k=="fromBitsF32"))) && narrowInt<=isChecked;
    ensures result == (k=="!" ? "hex 1f0000ea e0179f9a;" : k=="#" ? "bl length;" :
        k=="&&" || k=="||" ? (isChecked==1 ? "" : "hex 1f0000ea e0079f9a;") :
        k=="/" || k=="%" ? ("hex 3f0001ea;b.eq "+(isChecked==1 ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder")+";hex 3f0400b1;"+
            (narrowInt==0 ? "hex e2ff9f92 0200a0f2 0200c0f2 0200f0f2" : "hex e2ff9f92 0200b0f2")+" 000042fa;b.eq "+
            (isChecked==1 ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder")+";")+
            (k=="/" ? "hex 000cc19a;" : "hex 020cc19a 4080019b;") :
        k=="+" && mode==3 ? "bss3 4097;bl join;" :
        k=="+" || k=="-" || k=="neg" || k=="*" ?
        (k=="*" ? "hex 027c419b 007c019b 5ffc80eb;b.ne " :
        k=="+" ? "hex 000001ab;b.vs " : k=="neg" ? "hex e00300eb;b.vs " : "hex 000001eb;b.vs ") +
        (isChecked==1 ? "bad;" : k=="+" ? "fault:addition overflow;" :
            k=="*" ? "fault:multiplication overflow;" : "fault:subtraction overflow;") +
        (narrowInt==1 ? "hex 1fc020eb;b.ne bad;" : "") :
        k=="==" || k=="!=" || k=="<" || k==">=" || k=="<=" || k==">" ?
        (mode==0 ? "hex 1f0001eb;" : "bl compare;")+
        (k=="==" ? "hex e0179f9a;" : k=="!=" ? "hex e0079f9a;" : k=="<" ? "hex e0a79f9a;" :
         k==">=" ? "hex e0b79f9a;" : k=="<=" ? "hex e0c79f9a;" : "hex e0d79f9a;") : "bl math_"+k+";");
}
fn armArithmetic implements ArmArithmetic {
    return [k,isChecked,narrowInt,mode,armDivisionGuard] = (k=="!" ? "hex 1f0000ea e0179f9a;" : k=="#" ? "bl length;" :
        k=="&&" || k=="||" ? (isChecked==1 ? "" : "hex 1f0000ea e0079f9a;") :
        k=="/" || k=="%" ? armDivisionGuard(isChecked,k,narrowInt)+
            (k=="/" ? "hex 000cc19a;" : "hex 020cc19a 4080019b;") :
        k=="+" && mode==3 ? "bss3 4097;bl join;" :
        k=="+" || k=="-" || k=="neg" || k=="*" ?
        (k=="*" ? "hex 027c419b 007c019b 5ffc80eb;b.ne " :
        k=="+" ? "hex 000001ab;b.vs " : k=="neg" ? "hex e00300eb;b.vs " : "hex 000001eb;b.vs ") +
        (isChecked==1 ? "bad;" : k=="+" ? "fault:addition overflow;" :
            k=="*" ? "fault:multiplication overflow;" : "fault:subtraction overflow;") +
        (narrowInt==1 ? "hex 1fc020eb;b.ne bad;" : "") :
        k=="==" || k=="!=" || k=="<" || k==">=" || k=="<=" || k==">" ?
        (mode==0 ? "hex 1f0001eb;" : "bl compare;")+
        (k=="==" ? "hex e0179f9a;" : k=="!=" ? "hex e0079f9a;" : k=="<" ? "hex e0a79f9a;" :
         k==">=" ? "hex e0b79f9a;" : k=="<=" ? "hex e0c79f9a;" : "hex e0d79f9a;") : "bl math_"+k+";");
}

// The first-use branch skips ADDR, BL and STORE, five instructions.
// Retain the assembler's two-word forward branch below one MiB.
intent ArmReady(p:4096..2097152) -> string {
    uses [];
    ensures result == (p+4<1048576 ? "hex 1f0000ea 40000054 06000014;" : "hex 1f0000ea c1000054;");
}
fn armReady implements ArmReady {
    return [p] = p>=1048572 ? "hex 1f0000ea c1000054;" : "hex 1f0000ea 40000054 06000014;";
}

// LDR X0,[FP,#8*j] uses 03+4*j as its second byte. For array
// addresses (1), reject starts above length-width, then scale by eight.
// Byte access (0) rejects offsets at or above length. A span (2)
// restores the saved start from the stack and passes the end in X2.
intent ArmRef(mode:0..2,j:0..63,table:string) -> string {
    uses [ArmSliceGuard];
    requires table=="03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff";
    ensures result == (mode==1 ? "hex 000001eb;b.lo bad;hex e10300aa e00741f8;hex 1f0001eb;b.hi bad;hex e10300aa;" : "hex e20300aa;")
        +"hex a0"+table[2*j:2*j+2]+"40f9;"+
        (mode==1 ? "hex 000c018b;" : mode==0 ? "hex e10300aa;bl length;hex 5f0000eb;b.hs bad;hex 20686238;" :
            "hex e10741f8;bss3 4097;bl span;");
}
fn armRef implements ArmRef {
    let offset [j] = j*2;
    let before [mode,armSliceGuard] = mode==1 ? armSliceGuard()+"hex 1f0001eb;b.hi bad;hex e10300aa;" : "hex e20300aa;";
    let suffixCode [mode] = mode==0 ? "hex e10300aa;bl length;hex 5f0000eb;b.hs bad;hex 20686238;" :
        mode==1 ? "hex 000c018b;" : "hex e10741f8;bss3 4097;bl span;";
    return [before,table,offset,suffixCode] = before+"hex a0"+table[offset:offset+2]+"40f9;"+suffixCode;
}

// Branches take codes 0 and 1, value statements 2 through 6.
// Release consumes a pointer. Seal and assertions emit no instructions.
intent ArmAction(k:string) -> 0..8 {
    uses [];
    ensures result == (k=="if" ? 0 : k=="while" ? 1 : k=="var" ? 2 : k=="set" ? 3 :
        k=="return" ? 4 : k=="stream" ? 5 : k=="do" ? 6 : k=="release" ? 7 : 8);
}
fn armAction implements ArmAction {
    return [k] = k=="if" ? 0 : k=="while" ? 1 : k=="var" ? 2 : k=="set" ? 3 :
        k=="return" ? 4 : k=="stream" ? 5 : k=="do" ? 6 : k=="release" ? 7 : 8;
}

// Each negative reservation code identifies the length, capacity and
// optional source slots. Frame loads use immutable scalar bindings.
intent ArmReserve(plan:1048579..1052738, table:string) -> string {
    uses [];
    requires table=="03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff";
    ensures result=="hex a0"+table[2*((plan-1048579)/8%8):2*((plan-1048579)/8%8)+2]+"40f9 a1"+
        table[2*((plan-1048579)%8):2*((plan-1048579)%8)+2]+"40f9 "+((plan-1048579)<64 ? "020080d2" :
        "a2"+table[2*(((plan-1048579)/64+63)%64):2*(((plan-1048579)/64+63)%64)+2]+"40f9")+";bl heap_try;";
}
fn armReserve implements ArmReserve {
    return [plan,table] = "hex a0"+table[2*((plan-1048579)/8%8):2*((plan-1048579)/8%8)+2]+"40f9 a1"+
        table[2*((plan-1048579)%8):2*((plan-1048579)%8)+2]+"40f9 "+((plan-1048579)<64 ? "020080d2" :
        "a2"+table[2*(((plan-1048579)/64+63)%64):2*(((plan-1048579)/64+63)%64)+2]+"40f9")+";bl heap_try;";
}

// MOVZ X1,#width followed by STR XZR,[X0],#8, SUBS and B.NE.
// The shifted immediate spans three nibbles of the first two bytes.
// Indexed stores pop a previously checked effective address. Heap
// declarations load the immutable count from its argument slot.
// A fixed local is cleared on every visit, after saving its address.
intent ArmFinish(k:2..7,indexed:0..1,j:0..64,unitName:string,signature:0..1408,
                 table:string,width: -1052738..1024,source:0..7) -> string {
    uses [ArmReturn];
    requires table=="03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff0123456789abcdef" && (k>=4 || indexed==1 || j<64);
    ensures result == (k==4 ? (signature==0 ? "load1 depth;hex 210400d1;store1 depth;hex bf030891 fd7bc1a8 c0035fd6;" :
        "b heap_return;") : k==7 ? "bl heap_release;" : k>4 ? "" :
        indexed==1 ? "hex e10741f8 200000f9;" :
        (width< -1048578 ? "hex e00340f9;" : width== -1048577 ? "bl heap_move;" : width<0 ? "hex a0"+table[2*source:2*source+2]+"40f9;bl heap_alloc;" :
        unitName=="$string" ? "bss3 4097;bl copy;" : "")+"hex a0"+table[2*j:2*j+2]+"00f9;"+
        (width>0 ? "hex "+table[128+width%8*2:128+width%8*2+1]+"1"+
        table[128+width/128:128+width/128+1]+table[128+width/8%16:128+width/8%16+1]+"80d2 1f8400f8 210400f1 c1ffff54;" : ""));
}
proc armFinish implements ArmFinish {
    [k] if (k==4) { [signature,armReturn] return signature==0 ? armReturn(2) : "b heap_return;"; }
    [k] if (k>4) { [k] return k==7 ? "bl heap_release;" : ""; }
    [indexed] if (indexed==1) { [] return "hex e10741f8 200000f9;"; }
    [width,table,source,unitName] var before:string = width< -1048578 ? "hex e00340f9;" : width== -1048577 ? "bl heap_move;" : width<0 ? "hex a0"+table[2*source:2*source+2]+"40f9;bl heap_alloc;" :
        unitName=="$string" ? "bss3 4097;bl copy;" : "";
    [before,table,j,width] return before+"hex a0"+table[2*j:2*j+2]+"00f9;"+
        (width>0 ? "hex "+table[128+width%8*2:128+width%8*2+1]+"1"+
        table[128+width/128:128+width/128+1]+table[128+width/8%16:128+width/8%16+1]+"80d2 1f8400f8 210400f1 c1ffff54;" : "");
}

// Expression results live in X0. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
// A negative exprId validates and saves an indexed store destination
// before evaluation of the right hand side.
unverified proc mExpr(f,exprId) uses [armIsBranchOp,armEntryText,armNamedSlice,armLoadOrSave,armLogicCond,armNarrow,armGlobalSym,armTextMode,armOutKind,armCopyText,armCallCount,armAbsExpr,effectList,mStream,order,nodeCount,nodeExpr,armNodeStore,arity,armEpilogue,armRef,mPos,armReady,pre,armArguments,spec,op,val,target,slot,child,count,wide,outUnit,extent,macBuiltin,mPatch,mFresh,mNext,armCallExit,armLoad,mExpr,armArithmetic,lengthName,lengthSlot,size,armCount,armReturn,armCommandRuntime,armCallee,realOutLow,armRealRuntime] {
    [spec,f] var s = spec[f];
    // Expression rows end at 131071. The next two requests issue
    // a checked call from a command entry or a raw boundary.
    [exprId] if (exprId>=262144) {
        [mStream,armEntryText,exprId] mStream(armEntryText(exprId));
        [pre,s] var test = pre[s];
        [test] if (test) { [mExpr,f,test] mExpr(f,test); }
        [mStream,mPatch,armArguments,armCallExit,arity,f,test,exprId]
            if (mStream(armArguments(arity[f],test,exprId,
                "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;hex a01f40f9 e00f1ff8;")) ||
                mPatch(65536+f,15) ||
                mStream(armCallExit(arity[f],0,
                    "hex ff430091;hex ff830091;hex ffc30091;hex ff030191;hex ff430191;hex ff830191;hex ffc30191;hex ff030291;"))) {}
        [armOutKind,outUnit,realOutLow,s] var text=armOutKind(outUnit[s],realOutLow[s]);
        [exprId] if (exprId==262145) { [mStream,armReturn,text] return mStream(armReturn(text)); }
        [mStream,armCommandRuntime,armRealRuntime,text] return mStream(armCommandRuntime(text)) || mStream(armRealRuntime(0)) || mStream(armRealRuntime(1));
    }
    [armAbsExpr,exprId] var e = armAbsExpr(exprId);
    [op,e] var k = op[e];
    [val,e] var v = val[e];
    [target,e] var g = target[e];
    [slot,e] var idx = slot[e];
    [k] if (k=="num") { [mPatch,v] return mPatch(v,128); }
    [k] if (k=="id" || k=="heap-output") {
        [armGlobalSym,s,g] var gb = armGlobalSym(s,g);
        [gb] if (gb) { [mPatch,gb] return mPatch(71000+gb,32); }
        [mPatch,armLoad,idx] return mPatch(armLoad(idx),127);
    }
    [k] if (k=="text") {
        [armTextMode,s,effectList,v] var tm = armTextMode(s,effectList[s],v);
        [tm] if (tm) { [tm,mStream,v,mPatch] return tm==1 ? mStream(65536+v) : mPatch(0,128); }
        // Raw literals are intern handles. Intern lazily on the first visit.
        [mPatch,mNext] var cell = mPatch(mNext[0],-8);
        [mPatch,cell,mStream,armReady,mPos,v] if (mPatch(cell,64) || mStream(armReady(mPos[0])) || mStream(65536+v) || mStream("bl cstr;")) {}
        [mPatch,cell] return mPatch(cell,96);
    }
    // A zero expression visits all rows in dataflow order. Keep the
    // last result in X0. Ordinary calls visit arguments in source order.
    [k,e] if (k=="call" || !e) {
        [armCallCount,e,g,arity,count,nodeCount,f] var n = armCallCount(e,g,arity[g],count[e],nodeCount[f]);
        [] var j = 0;
        [j,n] while (j<n) {
            [e,order,f,j] var rowId = e ? 0 : order[f*32+j];
            [mExpr,f,rowId,nodeExpr,child,e,j] mExpr(f,rowId ? nodeExpr[rowId] : child[e*8+j]);
            [j] j = j+1;
            [rowId] if (rowId) {
                [j,n] if (j<n) {
                    [mPatch,armNodeStore,arity,f,rowId,n] mPatch(armNodeStore(arity[f],f,rowId,n),127);
                }
            } else {
                [g,n] if (g || n>1) { [mStream] mStream("hex e00f1ff8;"); }
            }
        }
        [g] if (!g) {
            // Builtins consume X0..X3. A single input is already in X0.
            [mStream,e,macBuiltin,v,n,armEpilogue] return mStream(e ? macBuiltin(v,n) : armEpilogue());
        }
        // Only raw-to-checked boundaries translate text handles. A direct
        // stream producer bypasses interning and writes its text once.
        [mPatch,armCallee,s,spec,g,idx,mStream,armCallExit,n,armCopyText,effectList,outUnit]
            return mPatch(armCallee(s,spec[g],idx,g),15) ||
                mStream(armCallExit(n,armCopyText(s,effectList[s],outUnit[spec[g]]),
                    "hex ff430091;hex ff830091;hex ffc30091;hex ff030191;hex ff430191;hex ff830191;hex ffc30191;hex ff030291;"));
    }
    [mExpr,f,child,e] mExpr(f,child[e*8]);
    [child,e] var y = child[e*8+1];
    [k] if (k=="at" || k=="slice") {
        // Only byte indexing can have a checked base with no cell extent.
        [s,extent,g] if (s && !extent[g]) {
            [mStream,armRef,idx] return mStream(armRef(0,idx,"03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff"));
        }
        // For both loads and stores the last legal start is length-width.
        [k,val,y] var w = k=="slice" ? val[y] : 1;
        [armGlobalSym,s,g] var gb = armGlobalSym(s,g);
        [gb] if (gb) {
            [mPatch,size,gb,w,mStream] if (mPatch(size[gb]-w,129) || mStream("hex 1f0001eb;b.hi fault:buffer bounds;") || mPatch(71000+gb,33) || mStream("hex 200c008b;")) {}
        } else {
            [mStream,mPatch,armCount,extent,lengthName,lengthSlot,g,w,armNamedSlice,k,op,y,slot,armRef,idx]
                if (mStream("hex e00f1ff8;") ||
                    mPatch(armCount(extent[g],lengthName[g],lengthSlot[g],0),127) ||
                    mPatch(armCount(w,armNamedSlice(k,op[y]),slot[y],1),127) ||
                    mStream(armRef(1,idx,"03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff"))) {}
        }
        [exprId,k,mStream,armLoadOrSave] return k=="at" && mStream(armLoadOrSave(exprId));
    }
    [armNarrow,s,wide] var narrowInt = armNarrow(s,wide[s]);
    [armIsBranchOp,k] if (armIsBranchOp(k)) {
        [mFresh,mNext] var other = mFresh(mNext);
        [mStream,mPatch,armLogicCond,k,other] if (mStream("hex 1f0000ea;") || mPatch(other,armLogicCond(k))) {}
        [mExpr,f,y] mExpr(f,y);
        [k] if (k=="?:") {
            [mFresh,mNext] var done = mFresh(mNext);
            [mPatch,done,other,mExpr,f,child,e] return mPatch(done,14) || mPatch(other,-1) || mExpr(f,child[e*8+2]) || mPatch(done,-1);
        }
        [mPatch,other] mPatch(other,-1);
    } else {
        [count,e] if (count[e]>1) {
            [op,y,k] if (op[y]=="num" && k!="span") {
                [mPatch,val,y] mPatch(val[y],129);
            } else {
                [mStream] mStream("hex e00f1ff8;"); // str x0,[sp,#-16]!
                [mExpr,f,y] mExpr(f,y);
                [k] if (k=="span") {
                    [mStream,armRef,idx] return mStream(armRef(2,idx,"03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff"));
                } else {
                    [mStream] mStream("hex e10300aa e00741f8;"); // mov x1,x0; ldr x0,[sp],#16
                }
            }
        }
    }
    [mStream,armArithmetic,k,s,narrowInt,idx] return mStream(armArithmetic(k,!!s,narrowInt,idx));
}

// Both arms start at the same lexical slot. Only the declaration's
// lexical continuation owns its cleanup record.
unverified proc mBlock(f,i,n,s) uses [lengthSlot,armFinish,armAction,mStream,action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mFresh,mNext,mExpr,mBlock,mPatch,armReserve] {
    [i] while (i) {
        [armAction,action,i] var k = armAction(action[i]);
        [rhs,i] var r = rhs[i];
        [k] if (k<2) {
            [mFresh,mNext] var branch = mFresh(mNext);
            [mFresh,mNext] var done = mFresh(mNext);
            [k] if (k) { [mPatch,branch] mPatch(branch,-1); }
            [extent,yes,i] var plan= -extent[yes[i]];
            [plan] if (plan>1048578) {
                [mStream,armReserve,plan] mStream(armReserve(plan,"03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff"));
            } else { [mExpr,f,r] mExpr(f,r); }
            [mStream] mStream("hex 1f0000ea;");
            [mPatch,k,done,branch] mPatch(k ? done : branch,0);
            [mBlock,f,yes,i,n,s] mBlock(f,yes[i],n,s);
            [k] if (k) { [mPatch,branch] mPatch(branch,14); }
            else {
                [mPatch,done,branch] if (mPatch(done,14) || mPatch(branch,-1)) {}
                [mBlock,f,no,i,n,s] mBlock(f,no[i],n,s);
            }
            [mPatch,done] mPatch(done,-1);
        } else {
            [k] if (k<8) {
                [lhs,i] var l = lhs[i];
                [extent,i] var width = extent[i];
                [op,l] var indexed=op[l]=="at";
                [indexed] if (indexed) {
                    [mExpr,f,l] mExpr(f,-l);
                }
                [width] if (width>0) {
                    [mPatch,mNext,width] mPatch(mPatch(mNext[0],-8*width),32);
                } else {
                    [width] if (width>= -1048577) {
                        [mExpr,f,k,r,child] mExpr(f,k==5 ? child[r*8] : r);
                    }
                }
                [mStream,armFinish,k,indexed,l,slot,n,varUnit,target,i,s,width,lengthSlot]
                    mStream(armFinish(k,indexed,l ? slot[l] : n,
                        varUnit[l ? target[l] : i],s,"03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff0123456789abcdef",width,lengthSlot[i]));
                [n,k] n = n+(k==2);
                [width] if (width<0) {
                    [width] if (width< -1048577) { [mExpr,f,r] mExpr(f,r); }
                    [mBlock,f,after,i,n,s] mBlock(f,after[i],n,s);
                    [mStream] return mStream("bl heap_drop;");
                }
            }
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

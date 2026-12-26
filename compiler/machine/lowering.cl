// Each 1-based function ID has a private row. Even the last row
// fits in the single bank. Two cells describe its length and labels.
intent MachineCacheRow(f:1..1024) -> 0..1047552 {
    uses [];
    ensures result == 1024*(f-1) && result+1023<1048576;
}
fn mCacheRow implements MachineCacheRow {
    return [f] = (f-1)*1024;
}

// Intern handles cannot cross requests. A checked body calls only these
// runtime symbols. Encode names even if a separate build has not emitted
// the runtime yet. An unknown name prevents reuse of this fragment.
intent MachineRuntimeCode(name:string) -> -6..0 {
    uses [];
    ensures result==(name=="bad" ? -1 : name=="length" ? -2 : name=="copy" ? -3 :
        name=="compare" ? -4 : name=="join" ? -5 : name=="span" ? -6 : 0);
}
fn mRuntimeCode implements MachineRuntimeCode {
    return [name] = name=="bad" ? -1 : name=="length" ? -2 : name=="copy" ? -3 :
        name=="compare" ? -4 : name=="join" ? -5 : name=="span" ? -6 : 0;
}

intent MachineRuntimeName(code:-6..-1) -> string {
    uses [MachineRuntimeCode];
    ensures result==(code== -1 ? "bad" : code== -2 ? "length" : code== -3 ? "copy" :
        code== -4 ? "compare" : code== -5 ? "join" : "span");
}
proc mRuntimeName implements MachineRuntimeName {
    [code] var name:string = code== -1 ? "bad" : code== -2 ? "length" : code== -3 ? "copy" :
        code== -4 ? "compare" : code== -5 ? "join" : "span";
    [mRuntimeCode,name,code] assert mRuntimeCode(name)==code;
    [name] return name;
}

// A positive answer selects a literal expression in the current body.
// A negative answer requests fresh storage. Zero rejects the marker.
// The anchor is the first RHS or first declared dataflow root. Leaves
// of that expression (and a first assignment target) can precede it.
intent MachineResourceAt(marker:-631070..-100001, anchor:1..131071) -> -8192..131071 {
    uses [];
    ensures result==(marker>= -108192 ? marker+100000 :
        anchor-marker-500000>=1 && anchor-marker-500000<=131071 ? anchor-marker-500000 : 0);
}
proc mResourceAt implements MachineResourceAt {
    [marker] if (marker>= -108192) { [marker] return marker+100000; }
    [anchor,marker] var e = anchor-marker-500000;
    [e] return e<=0 || e>131071 ? 0 : e;
}

intent MachineDataMarker(tag:0..3, hint:0..131071, anchor:1..131071) -> -631070..0 {
    uses [MachineResourceAt];
    ensures result==(hint==0 ? 0 : tag==3 ? anchor-hint-500000 :
        tag==2 && hint<=8192 ? -100000-hint : 0)
        && (result==0 || (result>= -108192 && result<= -100001) || result<= -368930);
}
proc mDataMarker implements MachineDataMarker {
    [hint] if (hint==0) { [] return 0; }
    [tag] if (tag==3) {
        [anchor,hint] var textMark = anchor-hint-500000;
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
intent MachineMarker<i64>(record:0..72057594037927935, first:80000..262144,
    binding:0..8589934591, imageBase:0..2104320, place:0..1018, bytes:4..1022, anchor:1..131071) -> -2001022..0 {
    uses [MachineDataMarker];
    requires record%262144>=65536 && place+4<=bytes;
    ensures result == (record/262144/2097152!=0 ?
        (binding%4==3 ? anchor-record/262144/2097152-500000 :
        binding%4==2 && record/262144/2097152<=8192 ? -100000-record/262144/2097152 : 0) :
        record%262144>65536 && record%262144<=66560 ? -(record%262144) :
        record%262144>=first && binding%4==1 && binding/4-imageBase>=0 && binding/4-imageBase<=bytes ?
        binding/4-imageBase-place-4-2000000 : 0)
        && (result==0 || (result>= -66560 && result<= -65537) ||
            (result>= -631070 && result<= -368930) || (result>= -108192 && result<= -100001) ||
            (result>= -2001022 && result<= -1998978));
}
proc mMarker implements MachineMarker {
    [record] var hint = record/262144/2097152;
    [hint] if (hint!=0) {
        [mDataMarker,binding,hint,anchor] return mDataMarker(binding%4,hint,anchor);
    }
    [record] var label = record%262144;
    [label] if (label>65536 && label<=66560) { [label] return -label; }
    [label,first,binding] if (label<first || binding%4!=1) { [] return 0; }
    [binding,imageBase] var destination = binding/4-imageBase;
    [destination,bytes] if (destination<0 || destination>bytes) { [] return 0; }
    [destination,place] return destination-place-4-2000000;
}

// A hit consumes exactly the original label budget. No mutation on a
// miss, including the last row when the label table is already full.
intent MachineReuseLabels(nextLabel[1]:80000..262144, used:0..182144,
    bytes:0..1022, eligible:0..1) -> 0..1 {
    uses [];
    updates nextLabel[0] = eligible==1 && bytes!=0 && nextLabel[0]+used<=262144 ?
        nextLabel[0]+used : nextLabel[0];
    ensures result == (eligible==1 && bytes!=0 && nextLabel[0]+used<=262144 ? 1 : 0);
}
proc mReuseLabels implements MachineReuseLabels {
    [eligible,bytes,used,nextLabel] var ok:0..1 =
        eligible==1 && bytes>0 && used<=262144-nextLabel[0] ? 1 : 0;
    [nextLabel,ok,used] nextLabel[0] = ok==1 ? nextLabel[0]+used : nextLabel[0];
    [ok] return ok;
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

// An indexed store must finish checking its destination before evaluating
// its RHS. Check the entire slice as an unsigned offset <= length - width.
// Checked arrays hold a pointer in a frame slot. Raw buffers have a label.
unverified proc mAddress(f,e) uses [mEmit,target,child,op,val,mExpr,spec,mImm,size,mRip,lengthName,lengthSlot,mLocal,mRR,mIf,extent,slot,mRaw,mPush,mPop] {
    [target,e] var d = target[e];
    [op,e,val,child] var w = op[e]=="slice" ? val[child[e*8+1]] : 1;
    [mExpr,f,child,e] mExpr(f,child[e*8]);
    [spec,f] if (!spec[f]) {
        [mImm,size,d,w] mImm(1,size[d]-w);
        [mEmit,mRR] mEmit(mRR(57,0,1));
        [mIf] mIf(7,"fault:buffer bounds");
        [mRip,d] mRip(141,1,71000+d);
        [mRaw] return mRaw("48 8d 04 c1");
    }
    [lengthName,d] if (lengthName[d]) {
        [mEmit,mPush] mEmit(mPush(0));
        [mEmit,mLocal,lengthSlot,d] mEmit(mLocal(lengthSlot[d],0));
        [mImm,w] mImm(1,w);
        [mEmit,mRR] mEmit(mRR(41,0,1));
        [mIf] mIf(2,"bad");
        [mEmit,mRR] mEmit(mRR(137,1,0));
        [mEmit,mPop] mEmit(mPop(0));
    } else { [mImm,extent,d,w] mImm(1,extent[d]-w); }
    [mEmit,mRR] mEmit(mRR(57,0,1));
    [mIf] mIf(7,"bad");
    [mEmit,mRR] mEmit(mRR(137,1,0));
    [mEmit,mLocal,slot,e] mEmit(mLocal(slot[e],0));
    [mRaw] return mRaw("48 8d 04 c8");
}

// Expression results live in RAX. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
unverified proc mExpr(f,e) uses [realOperator,mEmit,mResource,spec,op,val,target,slot,child,count,wide,outUnit,extent,mBuiltin,mRaw,mRR,mIf,mBool,mCall,mJump,mMark,mPush,mPop,mImm,mRip,mFresh,mLit,mBss,mByte,mLocal,mExpr,mAddress,mCondition,mNext] {
    [op,e] var k = op[e];
    [spec,f] var s = spec[f];
    [val,e] var v = val[e];
    [target,e] var g = target[e];
    [slot,e] var idx = slot[e];
    [k] if (k=="num") { [mImm,v] return mImm(0,v); }
    [k] if (k=="id") {
        [s,g] if (!s && g) { [mRip,g] return mRip(141,0,71000+g); }
        [mEmit,mLocal,idx] return mEmit(mLocal(idx,0));
    }
    [k] if (k=="text") {
        [s] if (s) { [mRip,mResource,mLit,v,e] return mRip(141,0,mResource(mLit(v),e)); }
        [v] if (!v) { [mImm] return mImm(0,0); }
        // Raw literals are intern handles. Intern lazily on the first visit.
        [mBss] var cell = mBss(8);
        [mFresh,mNext] var ready = mFresh(mNext);
        [mRip,cell] mRip(139,0,cell);
        [mEmit,mRR] mEmit(mRR(133,0,0));
        [mIf,ready] mIf(5,ready);
        [mRip,mLit,v] mRip(141,0,mLit(v));
        [mCall] mCall("cstr");
        [mRip,cell] mRip(137,0,cell);
        [mMark,ready] return mMark(ready);
    }
    [k] if (k=="call") {
        [count,e] var n = count[e];
        [] var j = 0;
        [j,n] while (j<n) {
            [mExpr,f,child,e,j] mExpr(f,child[e*8+j]);
            [mEmit,mPush] mEmit(mPush(0));
            [j] j = j+1;
        }
        [g] if (!g) {
            // Builtins consume RAX, RCX, RDX, R8 in that order.
            [j] while (j) {
                [j] j = j-1;
                [mEmit,mPop,j] mEmit(mPop(j==3 ? 8 : j));
            }
            [mCall,mBuiltin,v] return mCall(mBuiltin[v]);
        }
        // Only raw-to-checked boundaries translate text handles. A direct
        // stream producer bypasses interning and writes its text once.
        [mCall,s,spec,g,idx] mCall((s || !spec[g] ? 65536 : idx ? 69000 : 67000)+g);
        [n] if (n) {
            [mRaw] mRaw("48 83 c4");
            [mByte,n] mByte(n*8);
        }
        [s,outUnit,spec,g] if (s && outUnit[spec[g]]=="$string") {
            [mRip,mResource,mBss] mRip(141,7,mResource(mBss(4097),4097));
            [mCall] mCall("copy");
        }
        [] return 0;
    }
    [child,e] var x = child[e*8];
    [k] if (k=="slice") { [mAddress,f,e] return mAddress(f,e); }
    [k] if (k=="at") {
        [s,extent,g] if (s && !extent[g]) {
            [mExpr,f,x] mExpr(f,x);
            [mEmit,mRR] mEmit(mRR(137,2,0));
            [mEmit,mLocal,idx] mEmit(mLocal(idx,0));
            [mEmit,mRR] mEmit(mRR(137,6,0));
            [mCall] mCall("length");
            [mEmit,mRR] mEmit(mRR(57,2,0));
            [mIf] mIf(3,"bad");
            [mRaw] return mRaw("0f b6 04 16");
        }
        [mAddress,f,e] mAddress(f,e);
        [mRaw] return mRaw("48 8b 00");
    }
    [mExpr,f,x] mExpr(f,x);
    [k] if (k=="#") { [mCall] return mCall("length"); }
    [k] if (k=="!") {
        [mEmit,mRR] mEmit(mRR(133,0,0));
        [mEmit,mBool] return mEmit(mBool(4));
    }
    [child,e] var y = child[e*8+1];
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [mFresh,mNext] var other = mFresh(mNext);
        [mEmit,mRR] mEmit(mRR(133,0,0));
        [mIf,k,other] mIf(k=="||" ? 5 : 4,other);
        [mExpr,f,y] mExpr(f,y);
        [k] if (k=="?:") {
            [mFresh,mNext] var done = mFresh(mNext);
            [mJump,done] mJump(done);
            [mMark,other] mMark(other);
            [mExpr,f,child,e] mExpr(f,child[e*8+2]);
            [mMark,done] return mMark(done);
        }
        [mMark,other] mMark(other);
        [s] if (!s) { [mEmit,mRR] mEmit(mRR(133,0,0)); [mEmit,mBool] mEmit(mBool(5)); }
        [] return 0;
    }
    [s,wide] var narrowInt = s && !wide[s];
    // A binary64 value is carried as its ordered key, so literals, moves,
    // comparisons and range checks are the integer ones. Negating a key
    // negates the number and cannot overflow.
    [k] if (k=="fneg") { [mRaw] return mRaw("48 f7 d8"); }
    [k] if (k=="neg") {
        [mRaw] mRaw("48 f7 d8");
    } else {
        [mEmit,mPush] mEmit(mPush(0));
        [mExpr,f,y] mExpr(f,y);
        [mEmit,mRR] mEmit(mRR(137,1,0));
        [k] if (k=="span") {
            [mEmit,mLocal,idx] mEmit(mLocal(idx,0));
            [mEmit,mRR] mEmit(mRR(137,6,0));
        }
        [mEmit,mPop] mEmit(mPop(0));
        [k,idx] if (k=="span" || k=="+" && idx==3) {
            [mRip,mResource,mBss] mRip(141,7,mResource(mBss(4097),4097));
            [mCall,k] return mCall(k=="span" ? "span" : "join");
        }
        [mCondition,k] var cc = mCondition(k);
        [cc] if (cc) {
            [idx] if (idx) { [mCall] mCall("compare"); }
            else { [mEmit,mRR] mEmit(mRR(57,0,1)); }
            [mEmit,mBool,cc] return mEmit(mBool(cc));
        }
        [realOperator,k] var realCode = realOperator(k);
        [realCode] if (realCode) {
            // Keys in RAX and RCX become bit patterns in XMM0 and XMM1:
            // the magnitude, with the sign moved to bit 63.
            [mRaw] mRaw("48 89 c2 48 c1 fa 3f 48 31 d0 48 29 d0 48 c1 e2 3f 48 09 d0 66 48 0f 6e c0");
            [mRaw] mRaw("48 89 ca 48 c1 fa 3f 48 31 d1 48 29 d1 48 c1 e2 3f 48 09 d1 66 48 0f 6e c9");
            [mRaw,realCode] mRaw(realCode==1 ? "f2 0f 58 c1" : realCode==2 ? "f2 0f 5c c1" :
                realCode==3 ? "f2 0f 59 c1" : "f2 0f 5e c1");
            // Back to a key. Clearing the sign first maps -0 to the one zero.
            // An infinity or a NaN has a magnitude above the largest finite one.
            [mRaw] mRaw("66 48 0f 7e c0 48 89 c2 48 c1 fa 3f 48 0f ba f0 3f");
            [mImm] mImm(1,9218868437227405311);
            [mEmit,mRR] mEmit(mRR(57,0,1));
            [mIf] mIf(7,"bad");
            [mRaw] return mRaw("48 31 d0 48 29 d0");
        }
        [k] if (k=="/" || k=="%") {
            [s,k] var fault = s ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder";
            [mFresh,mNext] var safe = mFresh(mNext);
            [mEmit,mRR] mEmit(mRR(133,1,1));
            [mIf,fault] mIf(4,fault);
            [mRaw] mRaw("48 83 f9 ff");
            [mIf,safe] mIf(5,safe);
            [mImm,narrowInt] mImm(2,narrowInt ? -2147483648 : -9223372036854775808);
            [mEmit,mRR] mEmit(mRR(57,0,2));
            [mIf,fault] mIf(4,fault);
            [mMark,safe] mMark(safe);
            [mRaw] mRaw("48 99 48 f7 f9");
            [k] if (k=="%") { [mEmit,mRR] mEmit(mRR(137,0,2)); }
            [] return 0;
        }
        [k] if (k=="*") { [mRaw] mRaw("48 0f af c1"); }
        else { [mEmit,mRR,k] mEmit(mRR(k=="+" ? 1 : 41,0,1)); }
    }
    [mIf,s,k] mIf(0,s ? "bad" : k=="+" ? "fault:addition overflow" :
        k=="*" ? "fault:multiplication overflow" : "fault:subtraction overflow");
    [narrowInt] if (narrowInt) {
        [mRaw] mRaw("48 63 c8");
        [mEmit,mRR] mEmit(mRR(57,0,1));
        [mIf] mIf(5,"bad");
    }
    [] return 0;
}

// Both arms start at the same lexical slot. Declarations in a nested
// block cannot advance the parent's cursor. Proof statements emit no code.
// Two adjacent stores of binary64 lanes can run as one packed operation
// when the second statement is the first with every lane index advanced
// by one. Packed and scalar SSE2 operations round each lane identically,
// so the pair leaves the same keys as the two statements in order.
// The second index is the first plus one, as literals or as offsets
// from identical expressions.
unverified proc mStep(x,y) uses [op,val,child,realText,identical] {
    [op,x,y,realText] if (op[x]=="num" && op[y]=="num" && !realText[x] && !realText[y]) { [val,x,y] return val[y]==val[x]+1; }
    [op,y,child] if (op[y]!="+" || op[child[y*8+1]]!="num") { [] return 0; }
    [child,y] var base = child[y*8];
    [val,child,y] var offset = val[child[y*8+1]];
    [offset,identical,x,base] if (offset==1 && identical(x,base)) { [] return 1; }
    [op,x,child] if (op[x]!="+" || op[child[x*8+1]]!="num") { [] return 0; }
    [offset,val,child,x,identical,base] return offset==val[child[x*8+1]]+1 && identical(child[x*8],base);
}
// The store writes cell `cell` of declaration `written`. The second lane
// must not read what the first lane wrote: a read of that array is a
// lane read at the written index itself. Repeated operands are binary64
// scalars or elements of other arrays.
unverified proc mLane(a,b,written,cell) uses [op,val,slot,target,extent,child,count,realText,realExpr,realOperator,identical,mStep,mLane] {
    [op,a] var k = op[a];
    [k,op,b] if (k!=op[b]) { [] return 0; }
    [k] if (k=="num") { [val,a,b,realText] return val[a]==val[b] && realText[a] && realText[b]; }
    [k] if (k=="id") { [slot,a,b,realExpr,extent,target] return slot[a]==slot[b] && realExpr[a] && !extent[target[a]]; }
    [k] if (k=="at") {
        [target,a,b,extent,realExpr] if (target[a]!=target[b] || !extent[target[a]] || !realExpr[a]) { [] return 0; }
        [target,a,written] if (target[a]==written) { [identical,child,a,cell,mStep,b] return identical(child[a*8],child[cell*8]) && mStep(child[a*8],child[b*8]); }
        [identical,child,a,b,mStep] return identical(child[a*8],child[b*8]) || mStep(child[a*8],child[b*8]);
    }
    [realOperator,k] if (!realOperator(k)) { [] return 0; }
    [mLane,child,a,b,written,cell] if (!mLane(child[a*8],child[b*8],written,cell)) { [] return 0; }
    [count,a,mLane,child,b,written,cell] return count[a]<2 || mLane(child[a*8+1],child[b*8+1],written,cell);
}
// XMM0 receives both lanes as keys. Each operation converts its operands
// to bit patterns and its result back, with the scalar finite check.
unverified proc mVector(f,a,b) uses [mEmit,op,child,identical,mExpr,mRaw,mAddress,realOperator,mVector,mImm,mRR,mIf] {
    [op,a] var k = op[a];
    [k,identical,child,a,b] if (k=="num" || k=="id" || k=="at" && identical(child[a*8],child[b*8])) {
        [mExpr,f,a] mExpr(f,a);
        [mRaw] return mRaw("66 48 0f 6e c0 66 0f 6c c0");
    }
    [k] if (k=="at") {
        [mAddress,f,b] mAddress(f,b);
        [mAddress,f,a] mAddress(f,a);
        [mRaw] return mRaw("f3 0f 6f 00");
    }
    [mVector,f,child,a,b] mVector(f,child[a*8],child[b*8]);
    [k] if (k=="fneg") { [mRaw] return mRaw("66 0f ef d2 66 0f fb d0 66 0f 6f c2"); }
    [mRaw] mRaw("48 83 ec 10 f3 0f 7f 04 24");
    [mVector,f,child,a,b] mVector(f,child[a*8+1],child[b*8+1]);
    [mRaw] mRaw("66 0f 6f c8 f3 0f 6f 04 24 48 83 c4 10");
    [mRaw] mRaw("66 0f 70 d0 f5 66 0f 72 e2 1f 66 0f ef c2 66 0f fb c2 66 0f 73 f2 3f 66 0f eb c2");
    [mRaw] mRaw("66 0f 70 d9 f5 66 0f 72 e3 1f 66 0f ef cb 66 0f fb cb 66 0f 73 f3 3f 66 0f eb cb");
    [realOperator,k] var realCode = realOperator(k);
    [mRaw,realCode] mRaw(realCode==1 ? "66 0f 58 c1" : realCode==2 ? "66 0f 5c c1" :
        realCode==3 ? "66 0f 59 c1" : "66 0f 5e c1");
    [mRaw] mRaw("66 0f 70 d0 f5 66 0f 72 e2 1f 66 0f 73 f0 01 66 0f 73 d0 01");
    [mImm] mImm(1,9218868437227405311);
    [mRaw] mRaw("66 48 0f 7e c0");
    [mEmit,mRR] mEmit(mRR(57,0,1));
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("66 0f 70 d8 ee 66 48 0f 7e d8");
    [mEmit,mRR] mEmit(mRR(57,0,1));
    [mIf] mIf(7,"bad");
    [mRaw] return mRaw("66 0f ef c2 66 0f fb c2");
}
unverified proc mBlock(f,i,n) uses [mStep,mLane,mVector,realVar,mEmit,mResource,action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mMark,mFresh,mJump,mIf,mRR,mExpr,mBlock,mAddress,mPush,mPop,mRaw,mImm,mLocal,mRip,mBss,mCall,mReturn,mNext] {
    [i] while (i) {
        [action,i] var k = action[i];
        [rhs,i] var e = rhs[i];
        [k] if (k=="if" || k=="while") {
            [mFresh,mNext] var branch = mFresh(mNext);
            [mFresh,mNext] var done = mFresh(mNext);
            [k] if (k=="while") { [mMark,branch] mMark(branch); }
            [mExpr,f,e] mExpr(f,e);
            [mEmit,mRR] mEmit(mRR(133,0,0));
            [mIf,k,done,branch] mIf(4,k=="while" ? done : branch);
            [mBlock,f,yes,i,n] mBlock(f,yes[i],n);
            [k] if (k=="while") { [mJump,branch] mJump(branch); }
            else {
                [no,i] if (no[i]) { [mJump,done] mJump(done); }
                [mMark,branch] mMark(branch);
                [mBlock,f,no,i,n] mBlock(f,no[i],n);
            }
            [mMark,done] mMark(done);
        }
        [k] if (k=="var" || k=="set") {
            [lhs,i] var l = lhs[i];
            [after,i] var pair = after[i];
            [lhs,pair] var m = lhs[pair];
            [k,l,op,m,action,pair,target,extent,realVar,mStep,child,mLane,e,rhs] var packed = k=="set" && l && pair && m &&
                action[pair]=="set" && op[l]=="at" && op[m]=="at" && target[l]==target[m] &&
                extent[target[l]] && realVar[target[l]] && mStep(child[l*8],child[m*8]) &&
                mLane(e,rhs[pair],target[l],l);
            [packed] if (packed) {
                [mVector,f,e,rhs,pair] mVector(f,e,rhs[pair]);
                [mRaw] mRaw("48 83 ec 10 f3 0f 7f 04 24");
                [mAddress,f,m] mAddress(f,m);
                [mAddress,f,l] mAddress(f,l);
                [mRaw] mRaw("f3 0f 6f 04 24 48 83 c4 10 f3 0f 7f 00");
                [pair] i = pair;
            }
            [packed,l,op] if (!packed && l && op[l]=="at") {
                [mAddress,f,l] mAddress(f,l);
                [mEmit,mPush] mEmit(mPush(0));
                [mExpr,f,e] mExpr(f,e);
                [mEmit,mPop] mEmit(mPop(1));
                [mRaw] mRaw("48 89 01");
            }
            [packed,l,op] if (!packed && !(l && op[l]=="at")) {
                [l,extent,i] if (!l && extent[i]) {
                    // Checked calls are acyclic. Each local array owns
                    // one backing region, cleared on every declaration.
                    [mRip,mResource,mBss,extent,i] mRip(141,0,mResource(mBss(8*extent[i]),8*extent[i]));
                    [mEmit,mLocal,n] mEmit(mLocal(n,1));
                    [mEmit,mRR] mEmit(mRR(137,7,0));
                    [mImm,extent,i] mImm(1,extent[i]);
                    [mRaw] mRaw("31 c0 f3 48 ab");
                } else {
                    [mExpr,f,e] mExpr(f,e);
                    [varUnit,l,target,i] if (varUnit[l ? target[l] : i]=="$string") {
                        [mRip,mResource,mBss] mRip(141,7,mResource(mBss(4097),4097));
                        [mCall] mCall("copy");
                    }
                    [mEmit,mLocal,l,slot,n] mEmit(mLocal(l ? slot[l] : n,1));
                }
            }
            [k] if (k=="var") { [n] n = n+1; }
        }
        [k] if (k=="return") {
            [mExpr,f,e] mExpr(f,e);
            [mReturn,f] return mReturn(f);
        }
        [k] if (k=="do" || k=="stream") {
            [mExpr,f,k,child,e] mExpr(f,k=="stream" ? child[e*8] : e);
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

// Code is local to a single build session with one fixed target. Each
// 1024-cell row holds a length, label count and bytes or relocation markers.
// A negative cell replaces four bytes. -1..-6 encode runtime names,
// -65537..-66560 checked calls, -100001..-108192 fresh allocations,
// -368930..-631070 literal references, and delta-2000000 local jumps.
// Unreachable functions never publish a key. A key and its bytes are
// eligible together only after the preceding request succeeded.
buffer mHistory[1048576];

unverified proc mFunction(f) uses [mBodyForm,mEmit,mResourceAt,mRuntimeName,op,mError,mBss,mLit,val,rhs,mCountCode,mRuntimeCode,mImage2,mRefPlace,mMark,mPos,mRefCount,mNext,mCacheRow,mReuseLabels,mMarker,spec,incremental,cacheOpen,capture,showSource,interfaceMatch,nodeCount,put,num,order,uses,edge,impl,seen,cacheGet,mHistory,mDword,mRel,mByte,codeHits,cachePut,emitted,mPrologue,body,mBlock,arity,mJump,mExpr,nodeExpr,mLocal,dataSlot,mReturn,mImage,mRefs,mSymbols,mBias] {
    [mMark,f] mMark(65536+f);
    [mPos] var start = mPos[0];
    [mRefCount] var refs = mRefCount[0];
    [mNext] var labels = mNext[0];
    [mCacheRow,f] var base = mCacheRow(f);
    [spec,f] var s = spec[f];
    // Relative expression positions are fixed by the complete body key
    // and the original dataflow order. Bind before retiring this batch.
    [body,f,rhs,nodeExpr] var anchor = body[f] ? rhs[body[f]] : nodeExpr[f*32];
    [incremental,s,cacheOpen] var saving = incremental[0] && s && cacheOpen(0)==2;
    [] var i = 0;
    [saving] if (saving) {
        [capture] capture();
        // A match and its expanded proc share a proof. Their comparison
        // nodes are allocated in different orders, so relative literal
        // offsets are interchangeable only within the same layout.
        [mBodyForm,f] if (mBodyForm[f]>=2) {
            [put] put("match:");
            [num,mBodyForm,f] num(mBodyForm[f]);
            [put] put(":");
        }
        [showSource,f] showSource(f,4);
        // Compare the same interface rows already checked for proof reuse.
        [interfaceMatch,s] var same = interfaceMatch[s];
        // Canonical graph order alone does not identify frame slots.
        [i,nodeCount,f] while (i<nodeCount[f]) {
            [put] put(":");
            [num,order,f,i] num(order[f*32+i]);
            [i] i = i+1;
        }
        [uses,s] var d = uses[s];
        [edge,d] while (edge[d]) {
            [impl,seen,d] var g = impl[seen[d]];
            [put] put(":");
            [num,g] num(g);
            [same,interfaceMatch,seen,d] same = same && interfaceMatch[seen[d]];
            [d] d = d+1;
        }
        [cacheGet,f] var hit = cacheGet(3,f,0);
        [hit,same,mReuseLabels,mNext,mHistory,base] var reusable = mReuseLabels(
            mNext,mHistory[base+1],mHistory[base],hit!=0 && same);
        [reusable] if (reusable) {
            [] i = 1;
            [i,mHistory,base] while (i<=mHistory[base]) {
                [mHistory,base,i] var word = mHistory[base+1+i];
                [word] if (word<0) {
                    [word] if (word< -1000000) {
                        [mDword,word] mDword(word+2000000);
                    } else {
                        [word,mRuntimeName] var symbol = word>= -6 ? mRuntimeName(word) : -word;
                        [word] if (word<= -100001) {
                            [mResourceAt,word,anchor] var source = mResourceAt(word,anchor);
                            [source,op] if (!source || source>0 && op[source]!="text") {
                                [mError] return mError("invalid cached resource");
                            }
                            [source,mBss,mLit,val] symbol = source<0 ? mBss(-source) : mLit(val[source]);
                        }
                        [mRel,symbol,mPos,mRefCount,mRefs] mRel(mPos,mRefCount,mRefs[mRefCount[0],1],symbol);
                    }
                    [i] i = i+4;
                } else {
                    [mByte,word] mByte(word);
                    [i] i = i+1;
                }
            }
            [codeHits] codeHits[0] = codeHits[0]+1;
            [cachePut,f] return cachePut(3,f,0,"1");
        }
    }
    [emitted] emitted[0] = emitted[0]+1;
    [mPrologue,f] mPrologue(f);
    [body,f] if (body[f]) {
        [mBlock,f,body,arity] mBlock(f,body[f],arity[f]);
        [mJump] mJump("bad");
    } else {
        [] var j = 0;
        [j,nodeCount,f] while (j<nodeCount[f]) {
            [order,f,j] var rowId = order[f*32+j];
            [mExpr,f,nodeExpr,rowId] mExpr(f,nodeExpr[rowId]);
            [j] j = j+1;
            [j,nodeCount,f] if (j<nodeCount[f]) {
                [mEmit,mLocal,dataSlot,arity,f,rowId,nodeCount] mEmit(mLocal(dataSlot(0,arity[f],f,rowId,nodeCount[f]),1));
            }
        }
        [mReturn,f] mReturn(f);
    }
    [saving] if (saving) {
        [mHistory,base] mHistory[base] = 0;
        [mPos,start] var n = mPos[0]-start;
        // External calls and failure branches are linked again. Only
        // displacements inside this fragment can be carried over.
        [n] if (n<=1022) {
            [mHistory,base] mHistory[base+1] = 0;
            [labels] var scan = labels;
            [scan,mNext] while (scan<mNext[0]) {
                [mCountCode,mHistory,base,scan,mSymbols] scan =
                    mCountCode(mHistory[base+1,1],scan,mSymbols[scan]%4);
            }
            [] i = 0;
            [i,n] while (i<n) {
                [mHistory,base,i,mImage,mImage2,start] mHistory[base+2+i] =
                    start+i<1048576 ? mImage[start+i] : mImage2[start+i-1048576];
                [i] i = i+1;
            }
            [refs,mRefCount] while (refs<mRefCount[0]) {
                [mRefs,refs] var record = mRefs[refs];
                [record] var label = record%262144;
                [mRefPlace,record] var p = mRefPlace(record);
                [mRuntimeCode,label,mMarker,record,labels,mSymbols,start,mBias,p,n,anchor] var marker =
                    label<65536 ? mRuntimeCode(label) :
                    mMarker(record,labels,mSymbols[label],start+mBias[0],p-start,n,anchor);
                [marker] if (!marker) {
                    [cachePut,f] return cachePut(3,f,0,"");
                }
                [mHistory,base,p,start,marker] mHistory[base+2+p-start] = marker;
                [refs] refs = refs+1;
            }
            [mHistory,base,n] mHistory[base] = n;
        }
        [cachePut,f] return cachePut(3,f,0,"1");
    }
    [] return 0;
}

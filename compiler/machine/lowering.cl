// Each 1-based function ID has a private row. Even the last row
// fits in the single bank. Two cells describe its length and labels.
intent MachineCacheRow(f:1..1024) -> 0..1047552 {
    uses [];
    ensures result == 1024*(f-1) && result+1023<1048576;
}
fn mCacheRow implements MachineCacheRow {
    return [f] = (f-1)*1024;
}

// A local displacement must stay inside this fragment. Reserve zero
// for a cache miss, so an unhandled reference cannot turn into a byte.
intent MachineMarker(label:0..262143, failure:1..65535, first:80000..262144,
    tag:0..3, destination:-1055744..2147483647, place:0..1018, bytes:4..1022) -> -2001022..0 {
    uses [];
    requires place+4<=bytes;
    ensures result == (label==failure ? -1 :
        label>65536 && label<=66560 ? -label :
        label>=first && tag==1 && destination>=0 && destination<=bytes ?
        destination-(place+4)-2000000 : 0)
        && (result==0 || result== -1 || (result>= -66560 && result<= -65537) ||
            (result>= -2001022 && result<= -1998978));
}
proc mMarker implements MachineMarker {
    [label,failure] if (label==failure) { [] return -1; }
    [label] if (label>65536 && label<=66560) { [label] return -label; }
    [label,first,tag] if (label<first || tag!=1) { [] return 0; }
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
unverified proc mAddress(f,e) uses [target,child,op,val,mExpr,spec,mImm,size,mRip,lengthName,lengthSlot,mLocal,mRR,mIf,extent,slot,mRaw,mPush,mPop] {
    [target,e] var d = target[e];
    [op,e,val,child] var w = op[e]=="slice" ? val[child[e*8+1]] : 1;
    [mExpr,f,child,e] mExpr(f,child[e*8]);
    [spec,f] if (!spec[f]) {
        [mImm,size,d,w] mImm(1,size[d]-w);
        [mRR] mRR(57,0,1);
        [mIf] mIf(7,"fault:buffer bounds");
        [mRip,d] mRip(141,1,71000+d);
        [mRaw] return mRaw("48 8d 04 c1");
    }
    [lengthName,d] if (lengthName[d]) {
        [mPush] mPush(0);
        [mLocal,lengthSlot,d] mLocal(lengthSlot[d],0);
        [mImm,w] mImm(1,w);
        [mRR] mRR(41,0,1);
        [mIf] mIf(2,"bad");
        [mRR] mRR(137,1,0);
        [mPop] mPop(0);
    } else { [mImm,extent,d,w] mImm(1,extent[d]-w); }
    [mRR] mRR(57,0,1);
    [mIf] mIf(7,"bad");
    [mRR] mRR(137,1,0);
    [mLocal,slot,e] mLocal(slot[e],0);
    [mRaw] return mRaw("48 8d 04 c8");
}

// Expression results live in RAX. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
unverified proc mExpr(f,e) uses [spec,op,val,target,slot,child,count,wide,outUnit,extent,mBuiltin,mRaw,mRR,mIf,mBool,mCall,mJump,mMark,mPush,mPop,mImm,mRip,mFresh,mLit,mBss,mByte,mLocal,mExpr,mAddress,mCondition,mNext] {
    [op,e] var k = op[e];
    [spec,f] var s = spec[f];
    [val,e] var v = val[e];
    [target,e] var g = target[e];
    [slot,e] var idx = slot[e];
    [k] if (k=="num") { [mImm,v] return mImm(0,v); }
    [k] if (k=="id") {
        [s,g] if (!s && g) { [mRip,g] return mRip(141,0,71000+g); }
        [mLocal,idx] return mLocal(idx,0);
    }
    [k] if (k=="text") {
        [s] if (s) { [mRip,mLit,v] return mRip(141,0,mLit(v)); }
        [v] if (!v) { [mImm] return mImm(0,0); }
        // Raw literals are intern handles. Intern lazily on the first visit.
        [mBss] var cell = mBss(8);
        [mFresh,mNext] var ready = mFresh(mNext);
        [mRip,cell] mRip(139,0,cell);
        [mRR] mRR(133,0,0);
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
            [mPush] mPush(0);
            [j] j = j+1;
        }
        [g] if (!g) {
            // Builtins consume RAX, RCX, RDX, R8 in that order.
            [j] while (j) {
                [j] j = j-1;
                [mPop,j] mPop(j==3 ? 8 : j);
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
            [mRip,mBss] mRip(141,7,mBss(4097));
            [mCall] mCall("copy");
        }
        [] return 0;
    }
    [child,e] var x = child[e*8];
    [k] if (k=="slice") { [mAddress,f,e] return mAddress(f,e); }
    [k] if (k=="at") {
        [s,extent,g] if (s && !extent[g]) {
            [mExpr,f,x] mExpr(f,x);
            [mRR] mRR(137,2,0);
            [mLocal,idx] mLocal(idx,0);
            [mRR] mRR(137,6,0);
            [mCall] mCall("length");
            [mRR] mRR(57,2,0);
            [mIf] mIf(3,"bad");
            [mRaw] return mRaw("0f b6 04 16");
        }
        [mAddress,f,e] mAddress(f,e);
        [mRaw] return mRaw("48 8b 00");
    }
    [mExpr,f,x] mExpr(f,x);
    [k] if (k=="#") { [mCall] return mCall("length"); }
    [k] if (k=="!") {
        [mRR] mRR(133,0,0);
        [mBool] return mBool(4);
    }
    [child,e] var y = child[e*8+1];
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [mFresh,mNext] var other = mFresh(mNext);
        [mRR] mRR(133,0,0);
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
        [s] if (!s) { [mRR] mRR(133,0,0); [mBool] mBool(5); }
        [] return 0;
    }
    [s,wide] var narrowInt = s && !wide[s];
    [k] if (k=="neg") {
        [mRaw] mRaw("48 f7 d8");
    } else {
        [mPush] mPush(0);
        [mExpr,f,y] mExpr(f,y);
        [mRR] mRR(137,1,0);
        [k] if (k=="span") {
            [mLocal,idx] mLocal(idx,0);
            [mRR] mRR(137,6,0);
        }
        [mPop] mPop(0);
        [k,idx] if (k=="span" || k=="+" && idx==3) {
            [mRip,mBss] mRip(141,7,mBss(4097));
            [mCall,k] return mCall(k=="span" ? "span" : "join");
        }
        [mCondition,k] var cc = mCondition(k);
        [cc] if (cc) {
            [idx] if (idx) { [mCall] mCall("compare"); }
            else { [mRR] mRR(57,0,1); }
            [mBool,cc] return mBool(cc);
        }
        [k] if (k=="/" || k=="%") {
            [s,k] var fault = s ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder";
            [mFresh,mNext] var safe = mFresh(mNext);
            [mRR] mRR(133,1,1);
            [mIf,fault] mIf(4,fault);
            [mRaw] mRaw("48 83 f9 ff");
            [mIf,safe] mIf(5,safe);
            [mImm,narrowInt] mImm(2,narrowInt ? -2147483648 : -9223372036854775808);
            [mRR] mRR(57,0,2);
            [mIf,fault] mIf(4,fault);
            [mMark,safe] mMark(safe);
            [mRaw] mRaw("48 99 48 f7 f9");
            [k] if (k=="%") { [mRR] mRR(137,0,2); }
            [] return 0;
        }
        [k] if (k=="*") { [mRaw] mRaw("48 0f af c1"); }
        else { [mRR,k] mRR(k=="+" ? 1 : 41,0,1); }
    }
    [mIf,s,k] mIf(0,s ? "bad" : k=="+" ? "fault:addition overflow" :
        k=="*" ? "fault:multiplication overflow" : "fault:subtraction overflow");
    [narrowInt] if (narrowInt) {
        [mRaw] mRaw("48 63 c8");
        [mRR] mRR(57,0,1);
        [mIf] mIf(5,"bad");
    }
    [] return 0;
}

// Both arms start at the same lexical slot. Declarations in a nested
// block cannot advance the parent's cursor. Proof statements emit no code.
unverified proc mBlock(f,i,n) uses [action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mMark,mFresh,mJump,mIf,mRR,mExpr,mBlock,mAddress,mPush,mPop,mRaw,mImm,mLocal,mRip,mBss,mCall,mReturn,mNext] {
    [i] while (i) {
        [action,i] var k = action[i];
        [rhs,i] var e = rhs[i];
        [k] if (k=="if" || k=="while") {
            [mFresh,mNext] var branch = mFresh(mNext);
            [mFresh,mNext] var done = mFresh(mNext);
            [k] if (k=="while") { [mMark,branch] mMark(branch); }
            [mExpr,f,e] mExpr(f,e);
            [mRR] mRR(133,0,0);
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
            [l,op] if (l && op[l]=="at") {
                [mAddress,f,l] mAddress(f,l);
                [mPush] mPush(0);
                [mExpr,f,e] mExpr(f,e);
                [mPop] mPop(1);
                [mRaw] mRaw("48 89 01");
            } else {
                [l,extent,i] if (!l && extent[i]) {
                    // Checked calls are acyclic. Each local array owns
                    // one backing region, cleared on every declaration.
                    [mRip,mBss,extent,i] mRip(141,0,mBss(8*extent[i]));
                    [mLocal,n] mLocal(n,1);
                    [mRR] mRR(137,7,0);
                    [mImm,extent,i] mImm(1,extent[i]);
                    [mRaw] mRaw("31 c0 f3 48 ab");
                } else {
                    [mExpr,f,e] mExpr(f,e);
                    [varUnit,l,target,i] if (varUnit[l ? target[l] : i]=="$string") {
                        [mRip,mBss] mRip(141,7,mBss(4097));
                        [mCall] mCall("copy");
                    }
                    [mLocal,l,slot,n] mLocal(l ? slot[l] : n,1);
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
// A negative cell replaces four bytes. -1 denotes the shared error label,
// -65537..-66560 a checked call, and delta-2000000 an internal branch.
// The latter cannot overlap the other tags in a fragment of <=1022 bytes.
// Unreachable functions never publish a key. A key and its bytes are
// eligible together only after the preceding request succeeded.
buffer mHistory[1048576];

unverified proc mFunction(f) uses [mMark,mPos,mRefCount,mNext,mCacheRow,mReuseLabels,mMarker,spec,incremental,cacheOpen,capture,showSource,interfaceMatch,nodeCount,put,num,order,uses,edge,impl,seen,cacheGet,mHistory,mDword,mRel,mByte,codeHits,cachePut,emitted,mPrologue,body,mBlock,arity,mJump,mExpr,nodeExpr,mLocal,dataSlot,mReturn,mImage,mRefs,mSymbols,mBias] {
    [mMark,f] mMark(65536+f);
    [mPos] var start = mPos[0];
    [mRefCount] var refs = mRefCount[0];
    [mNext] var labels = mNext[0];
    [mCacheRow,f] var base = mCacheRow(f);
    [spec,f] var s = spec[f];
    [incremental,s,cacheOpen] var saving = incremental[0] && s && cacheOpen(0)==2;
    [] var i = 0;
    [saving] if (saving) {
        [capture] capture();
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
                        [mRel,word,mPos,mRefCount,mRefs] mRel(mPos,mRefCount,mRefs[mRefCount[0],1],word==-1 ? "bad" : -word);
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
                [mLocal,dataSlot,arity,f,rowId,nodeCount] mLocal(dataSlot(0,arity[f],f,rowId,nodeCount[f]),1);
            }
        }
        [mReturn,f] mReturn(f);
    }
    [saving] if (saving) {
        [mHistory,base] mHistory[base] = 0;
        [mPos,start] var n = mPos[0]-start;
        // External calls and failure branches are linked again. Only
        // displacements inside this fragment can be carried over.
        [n,mPos] if (n<=1022 && mPos[0]<=1048576) {
            [mHistory,base,mNext,labels] mHistory[base+1] = mNext[0]-labels;
            [] i = 0;
            [i,n] while (i<n) {
                [mHistory,base,i,mImage,start] mHistory[base+2+i] = mImage[start+i];
                [i] i = i+1;
            }
            [refs,mRefCount] while (refs<mRefCount[0]) {
                [mRefs,refs] var record = mRefs[refs];
                [record] var label = record%262144;
                [record] var p = record/262144;
                [mSymbols,label] var binding = mSymbols[label];
                [mMarker,label,labels,binding,start,mBias,p,n] var marker =
                    mMarker(label,"bad",labels,binding%4,binding/4-start-mBias[0],p-start,n);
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

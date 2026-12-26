// CSET X0,cond is CSINC X0,XZR,XZR,!cond. Use inverse AArch64 codes
// NE, EQ, GE, LT, GT, LE directly. Zero denotes a non-comparison.
intent A64Comparison<i64>(k: string) -> 0..2594166752 {
    uses [];
    ensures result == (k=="==" ? 2594113504+4096 : k=="!=" ? 2594113504 :
        k=="<" ? 2594113504+10*4096 : k==">=" ? 2594113504+11*4096 :
        k=="<=" ? 2594113504+12*4096 : k==">" ? 2594113504+13*4096 : 0);
}
fn a64Comparison implements A64Comparison {
    let inverse [k] = k=="==" ? 1 : k=="!=" ? 0 : k=="<" ? 10 :
        k==">=" ? 11 : k=="<=" ? 12 : k==">" ? 13 : -1;
    return [inverse] = inverse<0 ? 0 : 2594113504+inverse*4096;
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

// length preserves the byte pointer and index in X1 and X2.
intent ArmByteAt() -> string {
    uses [];
    ensures result == "hex e10300aa;bl length;hex 5f0000eb;b.hs bad;hex 20686238;";
}
fn armByteAt implements ArmByteAt {
    return [] =
        "hex e10300aa;bl length;" + // mov x1,x0
        "hex 5f0000eb;b.hs bad;" + // cmp x2,x0
        "hex 20686238;"; // ldrb w0,[x1,x2]
}

// TST X0,X0 followed by CSET X0,EQ for logical negation, NE for
// normalizing a short-circuit expression to zero or one.
intent ArmTruth(negate:0..1) -> string {
    uses [];
    ensures result == (negate==1 ? "1f0000ea e0179f9a" : "1f0000ea e0079f9a");
}
fn armTruth implements ArmTruth {
    let condition [negate] = negate==1 ? "e0179f9a" : "e0079f9a";
    return [condition] = "1f0000ea "+condition;
}

// Compare the unsigned offset to the last valid start before
// converting it into a byte displacement in X1.
intent ArmIndexGuard() -> string {
    uses [];
    ensures result == "hex 1f0001eb;b.hi bad;hex e10300aa;";
}
fn armIndexGuard implements ArmIndexGuard {
    return [] = "hex 1f0001eb;b.hi bad;" + "hex e10300aa;"; // cmp x0,x1; b.hi bad; mov x1,x0
}

// The dataflow row must belong to this function. Its position follows
// the parameters in the frame and determines STR X0's scaled offset.
intent ArmNodeStore<i64>(params:0..8, f:1..1024, rowId:32..32799, nodes:1..32) -> 4177527712..4177567648 {
    uses [];
    requires rowId>=f*32 && rowId<f*32+nodes;
    ensures result == 4177527712+1024*(params+rowId-f*32);
}
fn armNodeStore implements ArmNodeStore {
    let j [rowId,f,params] = params+(rowId-f*32);
    return [j] = 4177527712+1024*j;
}

// An indexed store must finish checking its destination before evaluating
// its RHS. Check the entire slice as an unsigned offset <= length - width.
// Checked arrays hold a pointer in a frame slot. Raw buffers have a label.
unverified proc mAddress(f,e) uses [armIndexGuard,mStream,armSliceGuard,target,child,op,val,mExpr,spec,mImm,size,lengthName,lengthSlot,armLoad,mIf,extent,slot,mRaw,mRel,mDword,a64Register] {
    [target,e] var d = target[e];
    [op,e,val,child] var w = op[e]=="slice" ? val[child[e*8+1]] : 1;
    [mExpr,f,child,e] mExpr(f,child[e*8]);
    [spec,f] if (!spec[f]) {
        [mImm,size,d,w] mImm(1,size[d]-w);
        [mDword,a64Register] mDword(a64Register(57,0,1));
        [mIf] mIf(7,"fault:buffer bounds");
        [mRel,d] mRel(71000+d,33); // adrp/add x1
        [mRaw] return mRaw("200c008b"); // add x0,x1,x0,lsl #3
    }
    [lengthName,d] if (lengthName[d]) {
        [mRaw] mRaw("e00f1ff8"); // str x0,[sp,#-16]!
        [mDword,armLoad,lengthSlot,d] mDword(armLoad(lengthSlot[d]));
        [mImm,w] mImm(1,w);
        [mStream,armSliceGuard] mStream(armSliceGuard());
    } else { [mImm,extent,d,w] mImm(1,extent[d]-w); }
    [mStream,armIndexGuard] mStream(armIndexGuard());
    [mDword,armLoad,slot,e] mDword(armLoad(slot[e]));
    [mRaw] return mRaw("000c018b"); // add x0,x0,x1,lsl #3
}

// Expression results live in X0. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
unverified proc mExpr(f,e) uses [mStream,armByteAt,a64Test,armTruth,spec,op,val,target,slot,child,count,wide,outUnit,extent,mBuiltin,mRaw,mIf,mDword,mImm,mFresh,mNext,mLit,mBss,armDrop,armLoad,mExpr,mAddress,a64Comparison,mRel,a64Register,a64Pop] {
    [op,e] var k = op[e];
    [spec,f] var s = spec[f];
    [val,e] var v = val[e];
    [target,e] var g = target[e];
    [slot,e] var idx = slot[e];
    [k] if (k=="num") { [mImm,v] return mImm(0,v); }
    [k] if (k=="id") {
        [s,g] if (!s && g) { [mRel,g] return mRel(71000+g,32); }
        [mDword,armLoad,idx] return mDword(armLoad(idx));
    }
    [k] if (k=="text") {
        [s] if (s) { [mRel,mLit,v] return mRel(mLit(v),32); }
        [v] if (!v) { [mImm] return mImm(0,0); }
        // Raw literals are intern handles. Intern lazily on the first visit.
        [mBss] var cell = mBss(0,8);
        [mRel,cell] mRel(cell,64); // adrp/ldr x0
        [mFresh,mNext] var ready = mFresh(mNext);
        [mDword,a64Test] mDword(a64Test(0));
        [mIf,ready] mIf(5,ready);
        [mRel,mLit,v] mRel(mLit(v),32); // adrp/add x0
        [mRel] mRel("cstr",15);
        [mRel,cell] mRel(cell,96); // adrp/str x0
        [mRel,ready] return mRel(ready,16);
    }
    [k] if (k=="call") {
        [count,e] var n = count[e];
        [] var j = 0;
        [j,n] while (j<n) {
            [mExpr,f,child,e,j] mExpr(f,child[e*8+j]);
            [g,n] if (g || n>1) { [mRaw] mRaw("e00f1ff8"); }
            [j] j = j+1;
        }
        [g] if (!g) {
            // Builtins consume X0..X3. A single input is already in X0.
            [j,n] while (j && n>1) {
                [j] j = j-1;
                [mDword,a64Pop,j] mDword(a64Pop(j));
            }
            [mRel,mBuiltin,v] return mRel(mBuiltin[v],15);
        }
        // Only raw-to-checked boundaries translate text handles. A direct
        // stream producer bypasses interning and writes its text once.
        [mRel,s,spec,g,idx] mRel((s || !spec[g] ? 65536 : idx ? 69000 : 67000)+g,15);
        [n] if (n) {
            [mDword,armDrop,n] mDword(armDrop(n));
        }
        [s,outUnit,spec,g] if (s && outUnit[spec[g]]=="$string") {
            [mStream] mStream("bss3 4097;bl copy;");
        }
        [] return 0;
    }
    [child,e] var x = child[e*8];
    [k] if (k=="slice") { [mAddress,f,e] return mAddress(f,e); }
    [k,s,extent,g] if (k=="at" && (!s || extent[g])) {
        [mAddress,f,e] mAddress(f,e);
        [mRaw] return mRaw("000040f9");
    }
    [mExpr,f,x] mExpr(f,x);
    [k] if (k=="at") {
        [mDword,a64Register] mDword(a64Register(137,2,0));
        [mDword,armLoad,idx] mDword(armLoad(idx));
        [mStream,armByteAt] return mStream(armByteAt());
    }
    [k] if (k=="#") { [mRel] return mRel("length",15); }
    [k] if (k=="!") {
        [mRaw,armTruth] return mRaw(armTruth(1));
    }
    [child,e] var y = child[e*8+1];
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [mFresh,mNext] var other = mFresh(mNext);
        [mDword,a64Test] mDword(a64Test(0));
        [mIf,k,other] mIf(k=="||" ? 5 : 4,other);
        [mExpr,f,y] mExpr(f,y);
        [k] if (k=="?:") {
            [mFresh,mNext] var done = mFresh(mNext);
            [mRel,done] mRel(done,14);
            [mRel,other] mRel(other,16);
            [mExpr,f,child,e] mExpr(f,child[e*8+2]);
            [mRel,done] return mRel(done,16);
        }
        [mRel,other] mRel(other,16);
        [s] if (!s) { [mRaw,armTruth] mRaw(armTruth(0)); }
        [] return 0;
    }
    [s,wide] var narrowInt = s && !wide[s];
    [k] if (k=="neg") {
        [mRaw] mRaw("e00300eb"); // negs x0,x0
    } else {
        [op,y,k] if (op[y]=="num" && k!="span") {
            [mImm,val,y] mImm(1,val[y]);
        } else {
            [mRaw] mRaw("e00f1ff8"); // str x0,[sp,#-16]!
            [mExpr,f,y] mExpr(f,y);
            [k] if (k=="span") {
                // span(source, start, end, destination)
                [mDword,a64Register] mDword(a64Register(137,2,0));
                [mDword,armLoad,idx] mDword(armLoad(idx));
                [mRaw] mRaw("e10741f8"); // ldr x1,[sp],#16
            } else {
                [mRaw] mRaw("e10300aa e00741f8"); // mov x1,x0; ldr x0,[sp],#16
            }
        }
        // For binary operators, StringRule reserves slot 3 for concatenation.
        [k,idx] if (k=="span" || idx==3) {
            [mStream,k] return mStream(k=="span" ? "bss3 4097;bl span;" : "bss3 4097;bl join;");
        }
        [a64Comparison,k] var cset = a64Comparison(k);
        [cset] if (cset) {
            [idx] if (idx) { [mRel] mRel("compare",15); }
            else { [mDword,a64Register] mDword(a64Register(57,0,1)); }
            [mDword,cset] return mDword(cset);
        }
        [k] if (k=="/" || k=="%") {
            [s,k] var fault = s ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder";
            [mFresh,mNext] var safe = mFresh(mNext);
            [mDword,a64Test] mDword(a64Test(1));
            [mIf,fault] mIf(4,fault);
            [mRaw] mRaw("3f0400b1"); // cmn x1,#1
            [mIf,safe] mIf(5,safe);
            [mImm,narrowInt] mImm(2,narrowInt ? -2147483648 : -9223372036854775808);
            [mDword,a64Register] mDword(a64Register(57,0,2));
            [mIf,fault] mIf(4,fault);
            [mRel,safe] mRel(safe,16);
            // Signed division rounds towards zero. MSUB computes n-q*d.
            [mRaw,k] return mRaw(k=="%" ? "020cc19a 4080019b" : "000cc19a");
        }
        [k] if (k=="*") {
            // SMULH must equal the sign extension of MUL's low half.
            [mRaw] mRaw("027c419b 007c019b 5ffc80eb");
        } else { [mDword,a64Register,k] mDword(a64Register(k=="+" ? 1 : 41,0,1)); }
    }
    [mIf,s,k] mIf(k=="*" ? 5 : 0,s ? "bad" : k=="+" ? "fault:addition overflow" :
        k=="*" ? "fault:multiplication overflow" : "fault:subtraction overflow");
    [narrowInt] if (narrowInt) {
        [mRaw] mRaw("1fc020eb"); // cmp x0,w0,sxtw
        [mIf] mIf(5,"bad");
    }
    [] return 0;
}

// Both arms start at the same lexical slot. Declarations in a nested
// block cannot advance the parent's cursor. Proof statements emit no code.
unverified proc mBlock(f,i,n) uses [armReturn,spec,mStream,a64Test,action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mFresh,mNext,mIf,mExpr,mBlock,mAddress,mRaw,mImm,armStore,mBss,mRel,mDword] {
    [i] while (i) {
        [action,i] var k = action[i];
        [rhs,i] var e = rhs[i];
        [k] var looping = k=="while";
        [k,looping] if (k=="if" || looping) {
            [mFresh,mNext] var branch = mFresh(mNext);
            [mFresh,mNext] var done = mFresh(mNext);
            [looping] if (looping) { [mRel,branch] mRel(branch,16); }
            [mExpr,f,e] mExpr(f,e);
            [mDword,a64Test] mDword(a64Test(0));
            [mIf,looping,done,branch] mIf(4,looping ? done : branch);
            [mBlock,f,yes,i,n] mBlock(f,yes[i],n);
            [looping] if (looping) { [mRel,branch] mRel(branch,14); }
            else {
                [no,i] if (no[i]) { [mRel,done] mRel(done,14); }
                [mRel,branch] mRel(branch,16);
                [mBlock,f,no,i,n] mBlock(f,no[i],n);
            }
            [mRel,done] mRel(done,16);
        }
        [k] if (k=="var" || k=="set") {
            [lhs,i] var l = lhs[i];
            [l,op] if (l && op[l]=="at") {
                [mAddress,f,l] mAddress(f,l);
                [mRaw] mRaw("e00f1ff8"); // str x0,[sp,#-16]!
                [mExpr,f,e] mExpr(f,e);
                [mRaw] mRaw("e10741f8 200000f9"); // ldr x1,[sp],#16; str x0,[x1]
            } else {
                [extent,i] var width = extent[i];
                [l,width] if (!l && width) {
                    // Checked calls are acyclic. Each local array owns
                    // one backing region, cleared on every declaration.
                    [mRel,mBss,width] mRel(mBss(0,8*width),32); // adrp/add x0
                    [mDword,armStore,n] mDword(armStore(n));
                    [mImm,width] mImm(1,width);
                    // str xzr,[x0],#8; subs x1,x1,#1; b.ne -8
                    [mRaw] mRaw("1f8400f8 210400f1 c1ffff54");
                } else {
                    [mExpr,f,e] mExpr(f,e);
                    [varUnit,l,target,i] if (varUnit[l ? target[l] : i]=="$string") {
                        [mStream] mStream("bss3 4097;bl copy;");
                    }
                    [mDword,armStore,l,slot,n] mDword(armStore(l ? slot[l] : n));
                }
            }
            [k] if (k=="var") { [n] n = n+1; }
        }
        [k] if (k=="do" || k=="stream" || k=="return") {
            [mExpr,f,k,child,e] mExpr(f,k=="stream" ? child[e*8] : e);
            [k] if (k=="return") {
                [mStream,armReturn,spec,f] return mStream(armReturn(!spec[f]));
            }
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

unverified proc mFunction(f) uses [mStream,armReturn,mDword,armNodeStore,mRel,mPrologue,body,mBlock,arity,nodeCount,order,mExpr,nodeExpr] {
    [mRel,f] mRel(65536+f,16);
    [mPrologue,f,arity] var params = mPrologue(f,arity[f]);
    [body,f] if (body[f]) {
        [mBlock,f,body,params] mBlock(f,body[f],params);
        [mStream] return mStream("b bad;");
    }
    // Visit nodes in order and leave the last result in X0.
    [nodeCount,f] var left = nodeCount[f];
    [left] while (left) {
        [order,f,nodeCount,left] var rowId = order[f*32+nodeCount[f]-left];
        [mExpr,f,nodeExpr,rowId] mExpr(f,nodeExpr[rowId]);
        [left] left = left-1;
        [left] if (left) {
            [mDword,armNodeStore,params,f,rowId,nodeCount] mDword(armNodeStore(params,f,rowId,nodeCount[f]));
        }
    }
    [mStream,armReturn] return mStream(armReturn(0));
}

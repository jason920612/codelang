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
        [mRaw] return mRaw("200c008b"); // add x0,x1,x0,lsl #3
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
    [mRaw] return mRaw("000c018b"); // add x0,x0,x1,lsl #3
}

// Expression results live in X0. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
unverified proc mExpr(f,e) uses [spec,op,val,target,slot,child,count,wide,outUnit,extent,mBuiltin,mRaw,mRR,mIf,mDword,mCall,mJump,mMark,mPush,mPop,mImm,mRip,mFresh,mLit,mBss,armDrop,mLocal,mExpr,mAddress,a64Comparison] {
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
        [mFresh] var ready = mFresh();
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
            [g,n] if (g || n>1) { [mPush] mPush(0); }
            [j] j = j+1;
        }
        [g] if (!g) {
            // Builtins consume X0..X3. A single input is already in X0.
            [j,n] while (j && n>1) {
                [j] j = j-1;
                [mPop,j] mPop(j);
            }
            [mCall,mBuiltin,v] return mCall(mBuiltin[v]);
        }
        // Only raw-to-checked boundaries translate text handles. A direct
        // stream producer bypasses interning and writes its text once.
        [mCall,s,spec,g,idx] mCall((s || !spec[g] ? 65536 : idx ? 69000 : 67000)+g);
        [n] if (n) {
            [mDword,armDrop,n] mDword(armDrop(n));
        }
        [s,outUnit,spec,g] if (s && outUnit[spec[g]]=="$string") {
            [mRip,mBss] mRip(141,3,mBss(4097));
            [mCall] mCall("copy");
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
        [mRR] mRR(137,2,0);
        [mLocal,idx] mLocal(idx,0);
        // length preserves the byte pointer and index in X1 and X2.
        [mRR] mRR(137,1,0);
        [mCall] mCall("length");
        [mRR] mRR(57,2,0);
        [mIf] mIf(3,"bad");
        [mRaw] return mRaw("20686238");
    }
    [k] if (k=="#") { [mCall] return mCall("length"); }
    [k] if (k=="!") {
        [mRR] mRR(133,0,0);
        [mDword,a64Comparison] return mDword(a64Comparison("=="));
    }
    [child,e] var y = child[e*8+1];
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [mFresh] var other = mFresh();
        [mRR] mRR(133,0,0);
        [mIf,k,other] mIf(k=="||" ? 5 : 4,other);
        [mExpr,f,y] mExpr(f,y);
        [k] if (k=="?:") {
            [mFresh] var done = mFresh();
            [mJump,done] mJump(done);
            [mMark,other] mMark(other);
            [mExpr,f,child,e] mExpr(f,child[e*8+2]);
            [mMark,done] return mMark(done);
        }
        [mMark,other] mMark(other);
        [s] if (!s) { [mRR] mRR(133,0,0); [mDword,a64Comparison] mDword(a64Comparison("!=")); }
        [] return 0;
    }
    [s,wide] var narrowInt = s && !wide[s];
    [k] if (k=="neg") {
        [mRaw] mRaw("e00300eb"); // negs x0,x0
    } else {
        [op,y,k] if (op[y]=="num" && k!="span") {
            [mImm,val,y] mImm(1,val[y]);
        } else {
            [mPush] mPush(0);
            [mExpr,f,y] mExpr(f,y);
            [k] if (k=="span") {
                // span(source, start, end, destination)
                [mRR] mRR(137,2,0);
                [mLocal,idx] mLocal(idx,0);
                [mPop] mPop(1);
            } else {
                [mRR] mRR(137,1,0);
                [mPop] mPop(0);
            }
        }
        // For binary operators, StringRule reserves slot 3 for concatenation.
        [k,idx] if (k=="span" || idx==3) {
            [mRip,mBss] mRip(141,3,mBss(4097));
            [mCall,k] return mCall(k=="span" ? "span" : "join");
        }
        [a64Comparison,k] var cset = a64Comparison(k);
        [cset] if (cset) {
            [idx] if (idx) { [mCall] mCall("compare"); }
            else { [mRR] mRR(57,0,1); }
            [mDword,cset] return mDword(cset);
        }
        [k] if (k=="/" || k=="%") {
            [s,k] var fault = s ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder";
            [mFresh] var safe = mFresh();
            [mRR] mRR(133,1,1);
            [mIf,fault] mIf(4,fault);
            [mRaw] mRaw("3f0400b1"); // cmn x1,#1
            [mIf,safe] mIf(5,safe);
            [mImm,narrowInt] mImm(2,narrowInt ? -2147483648 : -9223372036854775808);
            [mRR] mRR(57,0,2);
            [mIf,fault] mIf(4,fault);
            [mMark,safe] mMark(safe);
            // Signed division rounds towards zero. MSUB computes n-q*d.
            [mRaw,k] return mRaw(k=="%" ? "020cc19a 4080019b" : "000cc19a");
        }
        [k] if (k=="*") {
            // SMULH must equal the sign extension of MUL's low half.
            [mRaw] mRaw("027c419b 007c019b 5ffc80eb");
        } else { [mRR,k] mRR(k=="+" ? 1 : 41,0,1); }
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
unverified proc mBlock(f,i,n) uses [action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mMark,mFresh,mJump,mIf,mRR,mExpr,mBlock,mAddress,mPush,mPop,mRaw,mImm,mLocal,mRip,mBss,mCall,mReturn] {
    [i] while (i) {
        [action,i] var k = action[i];
        [rhs,i] var e = rhs[i];
        [k] if (k=="if" || k=="while") {
            [mFresh] var branch = mFresh();
            [mFresh] var done = mFresh();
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
                [mRaw] mRaw("200000f9");
            } else {
                [l,extent,i] if (!l && extent[i]) {
                    // Checked calls are acyclic. Each local array owns
                    // one backing region, cleared on every declaration.
                    [mRip,mBss,extent,i] mRip(141,0,mBss(8*extent[i]));
                    [mLocal,n] mLocal(n,1);
                    [mImm,extent,i] mImm(1,extent[i]);
                    // str xzr,[x0],#8; subs x1,x1,#1; b.ne -8
                    [mRaw] mRaw("1f8400f8 210400f1 c1ffff54");
                } else {
                    [mExpr,f,e] mExpr(f,e);
                    [varUnit,l,target,i] if (varUnit[l ? target[l] : i]=="$string") {
                        [mRip,mBss] mRip(141,3,mBss(4097));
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

unverified proc mFunction(f) uses [mMark,mPrologue,body,mBlock,arity,mJump,nodeCount,order,mExpr,nodeExpr,mLocal,dataSlot,mReturn] {
    [mMark,f] mMark(65536+f);
    [mPrologue,f,arity] mPrologue(f,arity[f]);
    [body,f] if (body[f]) {
        [mBlock,f,body,arity] mBlock(f,body[f],arity[f]);
        [mJump] return mJump("bad");
    }
    // Visit nodes in order and leave the last result in X0.
    [nodeCount,f] var left = nodeCount[f];
    [left] while (left) {
        [order,f,nodeCount,left] var rowId = order[f*32+nodeCount[f]-left];
        [mExpr,f,nodeExpr,rowId] mExpr(f,nodeExpr[rowId]);
        [left] left = left-1;
        [left] if (left) {
            [mLocal,dataSlot,arity,f,rowId,nodeCount] mLocal(dataSlot(0,arity[f],f,rowId,nodeCount[f]),1);
        }
    }
    [mReturn,f] return mReturn(f);
}

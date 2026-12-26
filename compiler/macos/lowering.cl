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
    ensures result == (negate==1 ? "hex 1f0000ea e0179f9a;" : "hex 1f0000ea e0079f9a;");
}
fn armTruth implements ArmTruth {
    let condition [negate] = negate==1 ? "e0179f9a;" : "e0079f9a;";
    return [condition] = "hex 1f0000ea "+condition;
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

// Reject a zero divisor, then CMN X1,#1 selects the only possible
// overflow case. Compare the dividend with the width-specific minimum
// in X2. Either invalid case reports the same operator-specific fault.
intent ArmDivisionGuard(fault:string,minimum:0..1) -> string {
    uses [];
    requires fault=="bad" || fault=="fault:invalid division" || fault=="fault:invalid remainder";
    ensures result == (minimum==0 ? "hex 3f0001ea;b.eq "+fault+";hex 3f0400b1;" :
        "hex 1f0002eb;b.eq "+fault+";");
}
fn armDivisionGuard implements ArmDivisionGuard {
    let test [minimum] = minimum==0 ? "3f0001ea" : "1f0002eb";
    return [test,fault,minimum] = "hex "+test+";b.eq "+fault+";"+(minimum==0 ? "hex 3f0400b1;" : "");
}

// ADDS, SUBS and NEGS signal signed overflow through V. For MUL the
// signed high half must equal the sign extension of the low half.
// Checked 32-bit results must also survive sign extension from W0.
intent ArmArithmetic(k:string,isChecked:0..1,narrowInt:0..1) -> string {
    uses [];
    requires (k=="+" || k=="-" || k=="neg" || k=="*") && narrowInt<=isChecked;
    ensures result == (k=="*" ? "hex 027c419b 007c019b 5ffc80eb;b.ne " :
        k=="+" ? "hex 000001ab;b.vs " : k=="neg" ? "hex e00300eb;b.vs " : "hex 000001eb;b.vs ") +
        (isChecked==1 ? "bad;" : k=="+" ? "fault:addition overflow;" :
            k=="*" ? "fault:multiplication overflow;" : "fault:subtraction overflow;") +
        (narrowInt==1 ? "hex 1fc020eb;b.ne bad;" : "");
}
fn armArithmetic implements ArmArithmetic {
    let word [k] = k=="+" ? "000001ab" : k=="neg" ? "e00300eb" : "000001eb";
    let test [k,word] = k=="*" ? "027c419b 007c019b 5ffc80eb;b.ne " : word+";b.vs ";
    let fault [isChecked,k] = isChecked==1 ? "bad;" : k=="*" ? "fault:multiplication overflow;" :
        k=="+" ? "fault:addition overflow;" : "fault:subtraction overflow;";
    return [test,fault,narrowInt] = "hex "+test+fault+(narrowInt==1 ? "hex 1fc020eb;b.ne bad;" : "");
}

// Expression results live in X0. Preserve intermediate operands on the
// stack: a later argument may call the same function as the outer call.
// A negative exprId requests the destination address of an indexed store.
// Check its full extent before evaluating the right hand side.
unverified proc mExpr(f,exprId) uses [mStream,armByteAt,armDivisionGuard,armTruth,spec,op,val,target,slot,child,count,wide,outUnit,extent,macBuiltin,mImm,mFresh,mNext,armDrop,armLoad,mExpr,armArithmetic,armIndexGuard,armSliceGuard,lengthName,lengthSlot,size,a64Comparison,mRel] {
    [exprId] var e = exprId<0 ? 0-exprId : exprId;
    [op,e] var k = op[e];
    [spec,f] var s = spec[f];
    [val,e] var v = val[e];
    [target,e] var g = target[e];
    [slot,e] var idx = slot[e];
    [k] if (k=="num") { [mImm,v] return mImm(0,v); }
    [k] if (k=="id") {
        [s,g] if (!s && g) { [mRel,g] return mRel(71000+g,32); }
        [mImm,armLoad,idx] return mImm(-1,armLoad(idx));
    }
    [k] if (k=="text") {
        [s] if (s) { [mStream,v] return mStream(65536+v); }
        [v] if (!v) { [mImm] return mImm(0,0); }
        // Raw literals are intern handles. Intern lazily on the first visit.
        [mRel,mNext] var cell = mRel(mNext[0],-8);
        [mRel,cell] mRel(cell,64); // adrp/ldr x0
        [mFresh,mNext] var ready = mFresh(mNext);
        [mStream] mStream("hex 1f0000ea;"); // tst x0,x0
        [mRel,ready] mRel(ready,1);
        [mStream,v] mStream(65536+v); // adrp/add x0
        [mStream] mStream("bl cstr;");
        [mRel,cell] mRel(cell,96); // adrp/str x0
        [mRel,ready] return mRel(ready,-1);
    }
    [k] if (k=="call") {
        [count,e] var n = count[e];
        [] var j = 0;
        [j,n] while (j<n) {
            [mExpr,f,child,e,j] mExpr(f,child[e*8+j]);
            [g,n] if (g || n>1) { [mStream] mStream("hex e00f1ff8;"); }
            [j] j = j+1;
        }
        [g] if (!g) {
            // Builtins consume X0..X3. A single input is already in X0.
            [mStream,macBuiltin,v,n] return mStream(macBuiltin(v,n));
        }
        // Only raw-to-checked boundaries translate text handles. A direct
        // stream producer bypasses interning and writes its text once.
        [mRel,s,spec,g,idx] mRel((s || !spec[g] ? 65536 : idx ? 69000 : 67000)+g,15);
        [n] if (n) {
            [mImm,armDrop,n] mImm(-1,armDrop(n));
        }
        [s,outUnit,spec,g,mStream] return s && outUnit[spec[g]]=="$string" && mStream("bss3 4097;bl copy;");
    }
    [mExpr,f,child,e] mExpr(f,child[e*8]);
    [child,e] var y = child[e*8+1];
    [k] if (k=="at" || k=="slice") {
        [s,extent,g,k] if (s && !extent[g] && k=="at") {
            [mStream] mStream("hex e20300aa;"); // mov x2,x0
            [mImm,armLoad,idx] mImm(-1,armLoad(idx));
            [mStream,armByteAt] return mStream(armByteAt());
        }
        // For both loads and stores the last legal start is length-width.
        [k,val,y] var w = k=="slice" ? val[y] : 1;
        [s] if (!s) {
            [mImm,size,g,w] mImm(1,size[g]-w);
            [mStream] mStream("hex 1f0001eb;b.hi fault:buffer bounds;"); // cmp x0,x1
            [mRel,g] mRel(71000+g,33); // adrp/add x1
            [mStream] mStream("hex 200c008b;"); // add x0,x1,x0,lsl #3
        } else {
            [lengthName,g] if (lengthName[g]) {
                [mStream] mStream("hex e00f1ff8;"); // str x0,[sp,#-16]!
                [mImm,armLoad,lengthSlot,g] mImm(-1,armLoad(lengthSlot[g]));
                [mImm,w] mImm(1,w);
                [mStream,armSliceGuard] mStream(armSliceGuard());
            } else { [mImm,extent,g,w] mImm(1,extent[g]-w); }
            [mStream,armIndexGuard] mStream(armIndexGuard());
            [mImm,armLoad,idx] mImm(-1,armLoad(idx));
            [mStream] mStream("hex 000c018b;"); // add x0,x0,x1,lsl #3
        }
        [exprId,k,mStream] return exprId>0 && k=="at" && mStream("hex 000040f9;");
    }
    [k] if (k=="#") { [mRel] return mRel("length",15); }
    [k] if (k=="!") {
        [mStream,armTruth] return mStream(armTruth(1));
    }
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [mFresh,mNext] var other = mFresh(mNext);
        [mStream] mStream("hex 1f0000ea;"); // tst x0,x0
        [mRel,k,other] mRel(other,k=="||" ? 1 : 0);
        [mExpr,f,y] mExpr(f,y);
        [k] if (k=="?:") {
            [mFresh,mNext] var done = mFresh(mNext);
            [mRel,done] mRel(done,14);
            [mRel,other] mRel(other,-1);
            [mExpr,f,child,e] mExpr(f,child[e*8+2]);
            [mRel,done] return mRel(done,-1);
        }
        [mRel,other] mRel(other,-1);
        [s,mStream,armTruth] return !s && mStream(armTruth(0));
    }
    [s,wide] var narrowInt = s && !wide[s];
    [k] if (k!="neg") {
        [op,y,k] if (op[y]=="num" && k!="span") {
            [mImm,val,y] mImm(1,val[y]);
        } else {
            [mStream] mStream("hex e00f1ff8;"); // str x0,[sp,#-16]!
            [mExpr,f,y] mExpr(f,y);
            [k] if (k=="span") {
                // span(source, start, end, destination)
                [mStream] mStream("hex e20300aa;"); // mov x2,x0
                [mImm,armLoad,idx] mImm(-1,armLoad(idx));
                [mStream] mStream("hex e10741f8;"); // ldr x1,[sp],#16
            } else {
                [mStream] mStream("hex e10300aa e00741f8;"); // mov x1,x0; ldr x0,[sp],#16
            }
        }
        // For binary operators, StringRule reserves slot 3 for concatenation.
        [k,idx] if (k=="span" || idx==3) {
            [mStream,k] return mStream(k=="span" ? "bss3 4097;bl span;" : "bss3 4097;bl join;");
        }
        [a64Comparison,k] var cset = a64Comparison(k);
        [cset] if (cset) {
            [mStream,idx] mStream(idx ? "bl compare;" : "hex 1f0001eb;");
            [mImm,cset] return mImm(-1,cset);
        }
        [k] if (k=="/" || k=="%") {
            [s,k] var fault = s ? "bad" : k=="/" ? "fault:invalid division" : "fault:invalid remainder";
            [mFresh,mNext] var safe = mFresh(mNext);
            [mStream,armDivisionGuard,fault] mStream(armDivisionGuard(fault,0));
            [mRel,safe] mRel(safe,1);
            [mImm,narrowInt] mImm(2,narrowInt ? -2147483648 : -9223372036854775808);
            [mStream,armDivisionGuard,fault] mStream(armDivisionGuard(fault,1));
            [mRel,safe] mRel(safe,-1);
            // Signed division rounds towards zero. MSUB computes n-q*d.
            [mStream,k] return mStream(k=="%" ? "hex 020cc19a 4080019b;" : "hex 000cc19a;");
        }
    }
    [mStream,armArithmetic,k,s,narrowInt] return mStream(armArithmetic(k,!!s,narrowInt));
}

// Both arms start at the same lexical slot. Declarations in a nested
// block cannot advance the parent's cursor. Proof statements emit no code.
unverified proc mBlock(f,i,n) uses [armReturn,spec,mStream,action,rhs,lhs,op,child,slot,target,extent,varUnit,yes,no,after,mFresh,mNext,mExpr,mBlock,mImm,armStore,mRel] {
    [i] while (i) {
        [action,i] var k = action[i];
        [rhs,i] var e = rhs[i];
        [k] var looping = k=="while";
        [k,looping] if (k=="if" || looping) {
            [mFresh,mNext] var branch = mFresh(mNext);
            [mFresh,mNext] var done = mFresh(mNext);
            [looping] if (looping) { [mRel,branch] mRel(branch,-1); }
            [mExpr,f,e] mExpr(f,e);
            [mStream] mStream("hex 1f0000ea;"); // tst x0,x0
            [mRel,looping,done,branch] mRel(looping ? done : branch,0);
            [mBlock,f,yes,i,n] mBlock(f,yes[i],n);
            [looping] if (looping) { [mRel,branch] mRel(branch,14); }
            else {
                [no,i] if (no[i]) { [mRel,done] mRel(done,14); }
                [mRel,branch] mRel(branch,-1);
                [mBlock,f,no,i,n] mBlock(f,no[i],n);
            }
            [mRel,done] mRel(done,-1);
        }
        [k] if (k=="var" || k=="set") {
            [lhs,i] var l = lhs[i];
            [l,op] if (op[l]=="at") {
                [mExpr,f,l] mExpr(f,0-l);
                [mStream] mStream("hex e00f1ff8;"); // str x0,[sp,#-16]!
                [mExpr,f,e] mExpr(f,e);
                [mStream] mStream("hex e10741f8 200000f9;"); // ldr x1,[sp],#16; str x0,[x1]
            } else {
                [extent,i] var width = extent[i];
                // Only a checked declaration has a nonzero extent row.
                [width] if (width) {
                    // Checked calls are acyclic. Each local array owns
                    // one backing region, cleared on every declaration.
                    [mRel,mNext,width] mRel(mRel(mNext[0],-8*width),32); // adrp/add x0
                    [mImm,armStore,n] mImm(-1,armStore(n));
                    [mImm,width] mImm(1,width);
                    // str xzr,[x0],#8; subs x1,x1,#1; b.ne -8
                    [mStream] mStream("hex 1f8400f8 210400f1 c1ffff54;");
                } else {
                    [mExpr,f,e] mExpr(f,e);
                    [varUnit,l,target,i] if (varUnit[l ? target[l] : i]=="$string") {
                        [mStream] mStream("bss3 4097;bl copy;");
                    }
                    [mImm,armStore,l,slot,n] mImm(-1,armStore(l ? slot[l] : n));
                }
            }
            [n,k] n = n+(k=="var");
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

unverified proc mFunction(f,params,signature) uses [mStream,armEpilogue,mImm,armNodeStore,mRel,armFrame,body,mBlock,nodeCount,order,mExpr,nodeExpr] {
    [mRel,f] mRel(65536+f,-1);
    [mStream,armFrame,signature,params] mStream(armFrame(signature,params));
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
            [mImm,armNodeStore,params,f,rowId,nodeCount] mImm(-1,armNodeStore(params,f,rowId,nodeCount[f]));
        }
    }
    [mStream,armEpilogue] return mStream(armEpilogue());
}

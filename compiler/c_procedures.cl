buffer capacity[1];

// Lower side effects left-to-right. Only short-circuit operators and
// conditionals use C evaluation order directly.
unverified proc procExpr(e,t) uses [sliceBoundText,operatorClass,byte,saveOperands,advanceTemp,target,count,op,child,put,val,cname,showExpr,procExpr,tmp,capacity,rawOperation,num,writeSite,guardPairs,emitBefore,slot] {
    [op,e] var k = op[e];
    [e] var base = e*8;
    [child,base] var x = child[base];
    [child,base] var y = child[base+1];
    [k] if (k=="num") { [showExpr,e] return showExpr(e,2); }
    [k] if (k=="id") { [put,cname,val,e] stream put(cname("v_",val[e])); [] return 0; }
    [k] if (k=="text") {
        [val,e] if (!val[e]) { [put] return put("(0LL)"); }
        [put] put("cl_literal(&l["); [num,slot,e] num(slot[e]); [put] put("],");
        [showExpr,e] showExpr(e,2); [put] return put(")");
    }
    [k] if (k=="at" || k=="slice" || k=="neg" || k=="!") {
        [put,rawOperation,k,val,e] stream put(rawOperation(k,val[e],0));
        [procExpr,x,t] procExpr(x,t);
        [k] if (k=="slice") {
            [put,sliceBoundText,val,e,y] stream put(sliceBoundText(val[e],val[y],"0123456789"));
        }
        [put] return put(")");
    }
    [put] put("(");
    [saveOperands,k,count,e] if (!saveOperands(k,count[e])) {
        [procExpr,x,t] procExpr(x,t);
        [put,k] put(k=="?:" ? "?" : k);
        [procExpr,y,t] procExpr(y,t);
        [k] if (k=="?:") { [put] put(":"); [procExpr,child,base,t] procExpr(child[base+2],t); }
        [put] return put(")");
    }

    // Match checkProcExpr's temporary layout in all passes. Save every
    // argument first, check slice pairs, then use the saved values.
    [operatorClass,byte,k] var apply = operatorClass(byte(k,0),byte(k,1))!=3;
    [guardPairs,writeSite,e] var mask = guardPairs[writeSite[e]];
    [] var pass = 0;
    [pass] while (pass<3) {
        [pass] if (pass==2) {
            [put,rawOperation,k,val,e,slot] stream put(rawOperation(k,val[e],slot[e]));
        }
        [] var j = 0;
        [t] var next = t;
        [j,count,e] while (j<count[e]) {
            [child,base,j] var b = child[base+j];
            [advanceTemp,next,op,target,b] var end = advanceTemp(next,op[b]=="id",target[b]);
            [pass] if (!pass) {
                [end,next] if (end!=next) {
                    [put,tmp,next,capacity] stream put(tmp("0123456789",next,capacity[0])); [put] put("=");
                    [procExpr,b,next] procExpr(b,next); [put] put(",");
                }
            } else {
                [pass] if (pass==1) {
                    [] var i = 0;
                    [t] var left = t;
                    [i,j] while (i<j) {
                        [child,base,i] var a = child[base+i];
                        [mask] if (mask%2) {
                            [put] put("((");
                            [put,emitBefore,capacity,left,val,child,a,next] stream put(emitBefore("0123456789",capacity[0],left,val[child[a*8+1]],next));
                            [put] put("||");
                            [put,emitBefore,capacity,next,val,child,b,left] stream put(emitBefore("0123456789",capacity[0],next,val[child[b*8+1]],left));
                            [put] put(")?0:cl_stop(\"update-alias\")),");
                        }
                        [mask] mask = mask/2;
                        [advanceTemp,left,op,target,a] left = advanceTemp(left,op[a]=="id",target[a]);
                        [i] i = i+1;
                    }
                } else {
                    [j] if (j) { [put,apply,k] put(apply ? "," : k); }
                    [end,next] if (end==next) { [put,cname,val,b] stream put(cname("b_",val[b])); }
                    else {
                        [op,b] if (op[b]=="slice") { [put,cname,val,b] stream put(cname("b_",val[b])); [put] put("+"); }
                        [put,tmp,next,capacity] stream put(tmp("0123456789",next,capacity[0]));
                    }
                }
            }
            [end] next = end;
            [j] j = j+1;
        }
        [pass,mask] pass = pass || mask ? pass+1 : 2;
    }
    [put,apply] return put(apply ? "))" : ")");
}
unverified proc emitBlock(i) uses [put,action,lhs,procExpr,rhs,emitBlock,yes,no,cname,variable,op,child,val,after,tmp,capacity] {
    [put] put("{\n");
    [i] while (i) {
        [action,i] var k = action[i];
        [lhs,i] var l = lhs[i];
        [k] if (k=="if" || k=="while") {
            [put,k] put(k); [put] put("("); [procExpr,rhs,i] procExpr(rhs[i],0); [put] put(")");
            [emitBlock,yes,i] emitBlock(yes[i]);
            [no,i] if (no[i]) { [put] put("else "); [emitBlock,no,i] emitBlock(no[i]); }
        } else {
            [k] if (k=="return") { [put] put("return cl_leave("); }
            [k] if (k=="var") { [put,cname,variable,i] stream put(cname("V v_",variable[i])); [put] put("="); }
            [k] if (k=="set") {
                [op,l] if (op[l]=="at") {
                    // Validate the destination in a separate full expression.
                    // C does not order the two operands of an assignment.
                    [put,tmp,capacity] stream put(tmp("0123456789",0,capacity[0]));
                    [put,cname,val,l] stream put(cname("=CL_INDEX(b_",val[l])); [put] put(",");
                    [procExpr,child,l] procExpr(child[l*8],0); [put] put(");\n");
                    [put,cname,val,l] stream put(cname("b_",val[l])); [put] put("[");
                    [put,tmp,capacity] stream put(tmp("0123456789",0,capacity[0])); [put] put("]=");
                } else { [put,cname,val,l] stream put(cname("v_",val[l])); [put] put("="); }
            }
            [procExpr,k,child,rhs,i,l,op] procExpr(k=="stream" ? child[rhs[i]*8] : rhs[i],l && op[l]=="at");
            [k] if (k=="return") { [put] put(")"); }
            [put] put(";\n");
        }
        [after,i] i = after[i];
    }
    [put] return put("}\n");
}
unverified proc emitProcs(entry) uses [boundaryUse,ownedText,emitJoin,emitSpan,strings,arity,error,put,nb,cname,bufName,num,size,pureCount,schedule,emitUnit,emitModule,nf,moduleSignature,fnName,runtimeEntry] {
    [arity,entry] if (arity[entry]) { [error] error("entry-arity"); }
    [put] put("/* Generated by Codelang. z_ procedures and the C runtime are unverified. */\n#include \"cl_runtime.h\"\n");
    [strings] if (strings[0]) { [put] put("#define cl_text_different strcmp\n#define cl_text_length strlen\n"); }
    [put,emitJoin,ownedText] put(emitJoin(ownedText[0],0));
    [put,emitSpan,strings] put(emitSpan(strings[2]));
    [] var i = 1;
    [i,nb] while (i<=nb[0]) {
        [put,cname,bufName,i] stream put(cname("static V b_",bufName[i])); [put] put("["); [num,size,i] num(size[i]); [put] put("];\n");
        [i] i = i+1;
    }
    [] i = 0;
    [i,pureCount] while (i<pureCount[0]) {
        [schedule,i] var g = schedule[i];
        [emitUnit,g] emitUnit(g);
        [boundaryUse,g] if (boundaryUse[g]%2) { [emitModule,g] emitModule(g,3); }
        [boundaryUse,g] if (boundaryUse[g]/2) { [emitModule,g] emitModule(g,4); }
        [i] i = i+1;
    }
    [i,nf] while (i<nf[0]) { [i] i = i+1; [moduleSignature,i] moduleSignature(i,0); [put] put(";\n"); }
    [pureCount] i = pureCount[0];
    [i,nf] while (i<nf[0]) {
        [i] i = i+1;
        [emitUnit,i] emitUnit(i);
    }
    [put,runtimeEntry,fnName,entry] stream put(runtimeEntry(fnName[entry]));
    [] return 0;
}

// All native entries decode and validate their arguments before the
// precondition and call. Modes 0/1 select a module or command, 2/3
// select the ordinary runtime wrapper or its direct output variant.
unverified proc boundary(f,mode) uses [parameterRow,paramUnit,rangeGuard,extent,updateCount,spec,cname,fnName,put,arity,num,lower,upper,showNumber,moduleSignature,numberInput,boundOperator,textInput,entryOffset] {
    [spec,f] var s = spec[f];
    [mode] var raw = mode>=2;
    [arity,f] var args = arity[f];
    [raw] if (raw) {
        [put,cname,mode,fnName,f] stream put(cname(mode==3 ? "static V w_" : "static V z_",fnName[f]));
        [put,args] put(args ? "(" : "(void");
        [moduleSignature,f] moduleSignature(f,2);
        [put] put("{\n");
    }
    [] var j = 0;
    [j,args] while (j<args) {
        [s,j] var p = s*8+j;
        [mode,entryOffset,j,extent,parameterRow,s] var offset = mode==1 ? entryOffset(1,j,extent[parameterRow(s*8),8]) : 0;
        [paramUnit,p] if (paramUnit[p]=="$string") {
            [put,textInput,j,mode] stream put(textInput("0123456789",j,mode));
            [offset] if (offset) {
                [num,offset] num(offset); [put,textInput,j] stream put(textInput("0123456789",j,4));
                [num,offset] num(offset); [put,textInput,j] stream put(textInput("0123456789",j,5));
            }
        } else { [raw,rangeGuard,lower,upper,p] if (!raw || rangeGuard(lower[p],upper[p])) {
            [parameterRow,extent,p] var width = extent[parameterRow(p)];
            [put,numberInput,j,width,updateCount,p,mode] stream put(numberInput("0123456789",j,width,updateCount[p],mode));
            [offset] if (offset) {
                [num,offset] num(offset);
                [width] if (width) { [put] put("+j"); }
                [put] put("],&end,10);\n    if (errno || end==argv["); [num,offset] num(offset);
                [put,width] put(width ? "+j] || *end || v" : "] || *end || v");
            }
            [put,boundOperator,j,width,mode] stream put(boundOperator("0123456789",j,width,mode,0));
            [put,showNumber,lower,p] stream put(showNumber(lower[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put,raw] put(raw ? "||v" : " || v");
            [put,boundOperator,j,width,mode] stream put(boundOperator("0123456789",j,width,mode,1));
            [put,showNumber,upper,p] stream put(showNumber(upper[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put,raw,offset,width] put(raw ? ") cl_stop(\"argument-range\");\n" : !offset ? ") return r;\n" :
                width ? ") return 2;\n    }\n" : ") return 2;\n");
        } }
        [j] j = j+1;
    }
    [] return 0;
}

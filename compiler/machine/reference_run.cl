// Decimal command arguments also accept an integer significand, leading
// ASCII whitespace, '+' and exponents without a decimal point. Keep the
// source parser's finite range and significant-digit limit.
intent RefInputByte(ch:0..255) -> 0..3 {
    uses [];
    ensures result==(ch==32 || ch>=9 && ch<=13 ? 1 : ch==43 || ch==45 ? 2 :
        ch>=48 && ch<=57 ? 3 : 0);
}
proc refInputByte implements RefInputByte {
    [ch] if (ch==32 || ch>=9 && ch<=13) { [] return 1; }
    [ch] if (ch==43 || ch==45) { [] return 2; }
    [ch] return ch>=48 && ch<=57 ? 3 : 0;
}

// The right operand of a unary operation is always the same key as
// its left operand. Only real binary arithmetic reads a second child.
intent RefOperand(code:1..20) -> 0..1 {
    uses [];
    ensures result==(code<=4 || code>=11 && code<=14 ? 1 : 0);
}
fn refOperand implements RefOperand {
    return [code] = code<=4 || code>=11 && code<=14 ? 1 : 0;
}

// The entry arrays follow the last local frame. Decode all input before
// running the body and retain the entry base for ordered write-back.
unverified proc runPure(f,argc) uses [spec,parameterRow,entryOffset,arity,extent,realVar,arg,paramUnit,len,refInputByte,byte,part,capture,put,finish,realParse,realNone,lower,upper,issue,fnLine,parameter,entryCell,entryMemory,entrySlot,env,argumentSlot,entryEnd,steps,nf,reached,realUse,invoke,op,nextOperand,count,evalValue,child,childEdge,pushFrame,enterCall,callParent,returnPoint,target,realOperator,realCast,realApply,refOperand,parentEdge,resumePosition,resumeNode,frameArgument,nextRoot,leaveCall,enterNode,outUnit,realOutLow,updateCount,error,num,refWrite,number,applyValue] {
    [spec,f] var s=spec[f];
    [parameterRow,argc,entryOffset,arity,f,extent,s] if (argc!=entryOffset(4,arity[f],extent[parameterRow(s*8),8])) { [] return 2; }
    [] var j=0;
    [] var base=1048576;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p=s*8+j;
        [parameterRow,p] var rowId=parameterRow(p);
        [extent,rowId] var width=extent[rowId];
        [parameterRow,entryOffset,j,extent,s] var offset=entryOffset(4,j,extent[parameterRow(s*8),8]);
        [realVar,rowId] var precision=realVar[rowId];
        [] var idx=0;
        [idx,width] while (idx<width || !idx) {
            [arg,offset,idx] var text=arg(offset+idx);
            [] var value=0;
            [paramUnit,p] if (paramUnit[p]=="$string") {
                [len,text] if (len(text)>4096) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"string-length",parameter[p]); }
                [text] value=text;
            } else {
                [precision] if (precision) {
                    [] var start=0;
                    [refInputByte,byte,text,start] while (refInputByte(byte(text,start))==1) { [start] start=start+1; }
                    [byte,text,start] var signByte=byte(text,start);
                    [signByte] if (signByte==43) { [start] start=start+1; }
                    [start,signByte] var stop=start+(signByte==45);
                    [refInputByte,byte,text,stop] if (refInputByte(byte(text,stop))!=3) { [] return 2; }
                    [refInputByte,byte,text,stop] while (refInputByte(byte(text,stop))==3) { [stop] stop=stop+1; }
                    [byte,text,stop] if (byte(text,stop)==46) {
                        [part,text,start,len] text=part(text,start,len(text)-start);
                    } else {
                        [capture] capture();
                        [put,part,text,start,stop] put(part(text,start,stop-start));
                        [put] put(".0");
                        [put,part,text,stop,len] put(part(text,stop,len(text)-stop));
                        [finish] text=finish();
                    }
                    [realParse,text] value=realParse(text);
                    [value,realNone] if (value==realNone()) { [] return 2; }
                    [precision] if (precision==2) { [realApply,value] value=realApply(8,value,0); }
                } else { [number,text] value=number(text); }
                // Match the original entry order. Validate integer scalars
                // in frameArgument after every array has been decoded.
                [width,precision,value,lower,p,upper] if ((width || precision) && (value<lower[p] || value>upper[p])) {
                    [precision] if (precision) { [] return 2; }
                    [issue,fnLine,f,parameter,p] issue(fnLine[f],"argument-range",parameter[p]);
                }
            }
            [width] if (width) {
                [entryCell,base,width,idx] var address=entryCell(base,width,idx);
                [entryMemory,entrySlot,address,value] entryMemory[entrySlot(address)]=value;
            } else { [env,argumentSlot,j,value] env[argumentSlot(0,j)]=value; }
            [idx] idx=idx+1;
        }
        [width] if (width) {
            [env,argumentSlot,j,base] env[argumentSlot(0,j)]=base;
            [entryEnd,base,width] base=entryEnd(base,width);
        }
        [j] j=j+1;
    }
    [steps] steps[0]=0;
    // Non-real closures use the original interpreter. A caller with an
    // integer signature may still reach real-valued arithmetic.
    [nf] var live=nf[0];
    [live,reached,realUse] while (live && !(reached[live] && realUse[live])) { [live] live=live-1; }
    [live,invoke,f] var answer=live ? 0 : invoke(f);
    [live] if (live) {
        // Use the same explicit continuation stack and statement machine
        // as invoke. Only the operation on completed operands is different.
        [] var frame=0;
        [] var e=0;
        [] var resumeAt= -1;
        [] var done=0;
        [done] while (!done) {
            [] var linkIndex=0;
            [resumeAt] if (resumeAt>=0) {
                [op,e] var k=op[e];
                [nextOperand,count,e,resumeAt,k,evalValue,child] resumeAt=nextOperand(count[e],resumeAt,k=="?:",
                    resumeAt && evalValue[child[e*8]],k=="&&",k=="||");
                [resumeAt] if (resumeAt>=0) {
                    [childEdge,e,resumeAt] linkIndex=childEdge(e,resumeAt);
                    [child,linkIndex] e=child[linkIndex];
                    [] resumeAt=0;
                } else {
                    [k] if (k=="call") {
                        [pushFrame,frame] frame=pushFrame(frame);
                        [frame] if (!frame) { [error] error("runtime-depth"); }
                        [enterCall,callParent,returnPoint,target,f,e] f=enterCall(
                            callParent[target[e],1],returnPoint[target[e],1],f,target[e],e);
                        [] e=0;
                    } else {
                        [realOperator,realCast,k] var code=realOperator(k,1)+realCast(k);
                        [code] if (code) {
                            [realApply,code,evalValue,child,e,refOperand] var resultKey=realApply(code,
                                evalValue[child[e*8]],evalValue[child[e*8+refOperand(code)]]);
                            [resultKey,realNone] if (resultKey==realNone()) { [error] error("nonfinite"); }
                            [evalValue,e,resultKey] evalValue[e]=resultKey;
                        } else { [evalValue,e,applyValue,frame] evalValue[e]=applyValue(e,frame); }
                    }
                }
            } else {
                [parentEdge,e] var back=parentEdge[e];
                [back] if (back) {
                    [resumePosition,back] resumeAt=resumePosition(back);
                    [resumeNode,parentEdge,e] e=resumeNode(parentEdge[e,1]);
                } else {
                    [e] if (!e) {
                        [] j=0;
                        [j,arity,f] while (j<arity[f]) {
                            [spec,f,j] var p=spec[f]*8+j;
                            [frameArgument,env,argumentSlot,frame,j,evalValue,child,childEdge,returnPoint,f,extent,parameterRow,p,lower,upper] var ok=
                                frameArgument(env[argumentSlot(frame,j),1],frame,frame ? evalValue[child[childEdge(returnPoint[f],j)]] : 0,
                                    extent[parameterRow(p)],lower[p],upper[p]);
                            [ok] if (!ok) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"argument-range",parameter[p]); }
                            [j] j=j+1;
                        }
                    }
                    [nextRoot,f,frame,e] var next=nextRoot(f,frame,e);
                    [next] if (next) {
                        [next] e=next;
                        [] resumeAt=0;
                    } else {
                        [frame] if (!frame) { [evalValue,e] answer=evalValue[e]; [] done=1; }
                        else {
                            [returnPoint,f] var savedNode=returnPoint[f];
                            [callParent,f] var savedParent=callParent[f];
                            [leaveCall,callParent,f,returnPoint,evalValue,savedNode,e,frame] frame=
                                leaveCall(callParent[f,1],returnPoint[f,1],evalValue[savedNode,1],evalValue[e],frame);
                            [savedNode] e=savedNode;
                            [savedParent] f=savedParent;
                        }
                    }
                }
            }
            [resumeAt] if (!resumeAt) {
                [enterNode,parentEdge,e,linkIndex,steps] e=enterNode(parentEdge[e,1],e,linkIndex,steps);
                [e] if (!e) { [error] error("runtime-budget"); }
            }
        }
    }
    [outUnit,s] if (outUnit[s]=="$string") { [put,answer] put(answer); }
    else {
        [realOutLow,s] if (realOutLow[s]) { [refWrite,answer] refWrite(answer); }
        else { [num,answer] num(answer); }
    }
    [] j=0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p=s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [env,argumentSlot,j] base=env[argumentSlot(0,j)];
            [parameterRow,p] var rowId=parameterRow(p);
            [extent,rowId] var width=extent[rowId];
            [] var idx=0;
            [idx,width] while (idx<width) {
                [entryCell,base,width,idx] var current=entryCell(base,width,idx);
                [put] put(" ");
                [entryMemory,entrySlot,current] var cell=entryMemory[entrySlot(current)];
                [realVar,rowId] if (realVar[rowId]) { [refWrite,cell] refWrite(cell); }
                else { [num,cell] num(cell); }
                [idx] idx=idx+1;
            }
        }
        [j] j=j+1;
    }
    [put] return put("\n");
}

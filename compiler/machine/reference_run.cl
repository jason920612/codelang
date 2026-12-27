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
unverified proc runPure(f,argc) uses [spec,parameterRow,entryOffset,arity,extent,realVar,arg,paramUnit,len,issue,fnLine,parameter,refInputByte,byte,part,capture,put,finish,realParse,realNone,realApply,number,lower,upper,entryCell,entryMemory,entrySlot,env,argumentSlot,entryEnd,steps,stTop,after,refFlow,refPlan,heapCells,action,yes,no,op,nextOperand,count,evalValue,child,target,childEdge,stepId,rhs,refReserve,lengthSlot,memOffset,pushFrame,error,enterCall,callParent,returnPoint,realOperator,realCast,refOperand,applyValue,refArray,parentEdge,resumePosition,resumeNode,frameArgument,nextRoot,leaveCall,enterNode,refPool,refLive,outUnit,realOutLow,refWrite,num,updateCount] {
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
    // Keep release in execution order even though the proof schedule
    // treats it as a ghost. Each point remembers the enclosing owner.
    [] var site=1;
    [site,stTop] while (site<=stTop[0]) {
        [site] var rowId=site*2;
        [after,site] var following=after[site];
        [refFlow,rowId] var tail=refFlow[rowId];
        [refFlow,rowId] var owner=refFlow[rowId+1];
        [refPlan,refFlow,rowId,site,following,heapCells,action] var branch=
            refPlan(refFlow[rowId,2],site,following,heapCells[site]!=0,action[site]=="while");
        [following] if (following) {
            [refFlow,following,tail] refFlow[following*2]=tail;
            [refFlow,following,rowId] refFlow[following*2+1]=refFlow[rowId+1];
        }
        [refFlow,rowId,owner] refFlow[rowId+1]=owner;
        [yes,site] var arm=yes[site];
        [arm] if (arm) {
            [refFlow,arm,branch] refFlow[arm*2]=branch;
            [refFlow,arm,owner] refFlow[arm*2+1]=owner;
        }
        [no,site] arm=no[site];
        [arm] if (arm) {
            [refFlow,arm,rowId] refFlow[arm*2]=refFlow[rowId];
            [refFlow,arm,owner] refFlow[arm*2+1]=owner;
        }
        [site] site=site+1;
    }
    [] var answer=0;
    [] var frame=0;
    [] var e=0;
    [] var resumeAt= -1;
    [] var done=0;
    [done] while (!done) {
        [] var linkIndex=0;
        [resumeAt] if (resumeAt>=0) {
            [op,e] var k=op[e];
            [nextOperand,count,e,resumeAt,k,evalValue,child,target] resumeAt=k=="call" && !target[e] ? -1 : nextOperand(count[e],resumeAt,k=="?:",
                resumeAt && evalValue[child[e*8]],k=="&&",k=="||");
            [resumeAt] if (resumeAt>=0) {
                [childEdge,e,resumeAt] linkIndex=childEdge(e,resumeAt);
                [child,linkIndex] e=child[linkIndex];
                [] resumeAt=0;
            } else {
                [k,target,e] if (k=="call" && !target[e]) {
                    // A reserve guard binds the declaration's parameter
                    // slots directly. Its source operands are names only.
                    [yes,stepId,f] var dest=yes[stepId[f]];
                    [op,rhs,dest,target] var source=op[rhs[dest]]=="id" ? target[rhs[dest]] : 0;
                    [evalValue,e,refReserve,env,argumentSlot,frame,lengthSlot,dest,memOffset,source] evalValue[e]=refReserve(
                        env[argumentSlot(frame,lengthSlot[dest])],env[argumentSlot(frame,memOffset[dest]/2)],
                        source ? env[argumentSlot(frame,lengthSlot[source])] : 0,
                        source ? env[argumentSlot(frame,memOffset[source]/2)] : 0);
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
                        } else {
                            [evalValue,e,applyValue,frame,k,target,extent,refArray] evalValue[e]=
                                (k=="at" || k=="slice" || k=="id") && target[e]>0 && extent[target[e]] ?
                                refArray(e,frame,0,0) : applyValue(e,frame);
                        }
                    }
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
    [refPool,refLive] if (refPool[2] || refLive[0]) { [error] error("heap-live"); }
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

// Concrete evaluation uses the resolved, acyclic graph. Each expression
// has one parent and can be active at most once. No recursive evaluation.
buffer evalValue[65536];
unverified proc applyValue(e,frame) uses [mathOp,tryArithmetic,failAt,arithmeticError,spanText,joinText,joinedSize,precedes,len,frameSlot,argumentSlot,logicalWidth,lengthSlot,lengthName,sliceLimit,error,evalValue,extent,memOffset,flowMemory,entryMemory,entrySlot,elementAt,op,env,slot,val,child,target,relation,orderSign,comparisonCode,byte] {
    [op,e] var k = op[e];
    [k] if (k=="num" || k=="text") { [val,e] return val[e]; }
    [k] if (k=="span") {
        [evalValue,child,e] var begin = evalValue[child[e*8]];
        [evalValue,child,e] var end = evalValue[child[e*8+1]];
        [spanText,env,frameSlot,frame,slot,e,begin,end] return spanText(env[frameSlot(frame,slot[e])],begin,end);
    }
    [k] if (k=="id" || k=="slice" || k=="at") {
        [target,e] var owner = target[e];
        [k,extent,owner] if (k=="at" && !extent[owner]) {
            [byte,env,frameSlot,frame,slot,e,evalValue,child] return byte(env[frameSlot(frame,slot[e])],evalValue[child[e*8]]);
        }
        [k,extent,owner] if (k=="id" && !extent[owner]) { [env,frameSlot,frame,slot,e] return env[frameSlot(frame,slot[e])]; }
        [logicalWidth,argumentSlot,frame,env,lengthSlot,owner,lengthName,extent] var available =
            logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[owner],lengthName[owner]!=0,extent[owner]);
        [k,evalValue,child,e] var idx = k=="id" ? 0 : evalValue[child[e*8]];
        [k,available,extent,owner] if (k=="id" && available!=extent[owner]) { [error] error("array-length"); }
        [k] if (k=="slice") {
            [evalValue,child,e] var width = evalValue[child[e*8+1]];
            [idx,sliceLimit,available,width] if (idx<0 || idx>sliceLimit(available,width)) { [error] error("slice-range"); }
        }
        [owner,memOffset,env,argumentSlot,frame,slot,e] var base = owner<16384 ? memOffset[owner] : env[argumentSlot(frame,slot[e])];
        [elementAt,owner,frame,base,available,idx] var address = elementAt(owner,frame,base,available,idx);
        [address] if (address<0) { [error] error("index-range"); }
        [k,address,flowMemory,entryMemory,entrySlot] return k=="at" ?
            (address<1048576 ? flowMemory[address] : entryMemory[entrySlot(address)]) : address;
    }
    [evalValue,child,e] var x = evalValue[child[e*8]];
    [k] if (k=="#") { [len,x] return len(x); }
    [k] if (k=="!") { [x] return !x; }
    [k] if (k=="?:") { [evalValue,child,e,x] return evalValue[child[e*8+(x ? 1 : 2)]]; }
    [k,x] if (k=="&&" && !x) { [] return 0; }
    [k,x] if (k=="||" && x) { [] return 1; }
    [k,x,evalValue,child,e] var y = k=="neg" ? x : evalValue[child[e*8+1]];
    [k,slot,e] if (k=="+" && slot[e]==3) {
        [joinedSize,len,x,y] if (joinedSize(len(x),len(y))<0) { [error] error("string-length"); }
        [joinText,x,y] return joinText(x,y);
    }
    [k,mathOp] var code = mathOp(k);
    [code] if (code) {
        [tryArithmetic,evalValue,e,code,k,x,y] var valid = tryArithmetic(evalValue[e,1],code,k=="neg" ? 0 : x,y,1);
        [valid] if (!valid) {
            [failAt,arithmeticError,code] return failAt(0,"runtime:",arithmeticError(code));
        }
        [evalValue,e] return evalValue[e];
    }
    [k] if (k=="&&" || k=="||") { [y] return y!=0; }
    [slot,e] if (slot[e]==2) {
        [relation,comparisonCode,byte,k,x,y,precedes] return relation(comparisonCode(byte(k,0),byte(k,1)),x==y ? 0 : precedes(x,y) ? -1 : 1);
    }
    [relation,comparisonCode,byte,k,orderSign,x,y] return relation(comparisonCode(byte(k,0),byte(k,1)),orderSign(x,y));
}
unverified proc runPure(f,argc) uses [parameterRow,paramUnit,outUnit,len,entryCell,entryEnd,argumentSlot,spec,entryOffset,arity,extent,env,number,arg,lower,upper,issue,fnLine,parameter,entryMemory,entrySlot,steps,num,invoke,put,updateCount] {
    [spec,f] var s = spec[f];
    [parameterRow,argc,entryOffset,arity,f,extent,s] if (argc!=entryOffset(4,arity[f],extent[parameterRow(s*8),8])) { [] return 2; }
    [] var j = 0;
    // Entry arrays occupy the region after all 1024 local frames.
    [] var base = 1048576;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var width = extent[parameterRow(p)];
        [parameterRow,entryOffset,j,extent,s] var offset = entryOffset(4,j,extent[parameterRow(s*8),8]);
        [width] if (width) {
            [env,argumentSlot,j,base] env[argumentSlot(0,j)] = base;
            [] var idx = 0;
            [idx,width] while (idx<width) {
                [number,arg,offset,idx] var x = number(arg(offset+idx));
                [x,lower,p,upper] if (x<lower[p] || x>upper[p]) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"argument-range",parameter[p]); }
                [entryCell,base,width,idx] var address = entryCell(base,width,idx);
                [entryMemory,entrySlot,address,x] entryMemory[entrySlot(address)] = x;
                [idx] idx = idx+1;
            }
            [entryEnd,base,width] base = entryEnd(base,width);
        } else {
            [paramUnit,p] if (paramUnit[p]=="$string") {
                [arg,offset] var inputText = arg(offset);
                [len,inputText] if (len(inputText)>4096) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"string-length",parameter[p]); }
                [env,argumentSlot,j,inputText] env[argumentSlot(0,j)] = inputText;
            } else { [env,argumentSlot,j,number,arg,offset] env[argumentSlot(0,j)] = number(arg(offset)); }
        }
        [j] j = j+1;
    }
    [steps] steps[0] = 0;
    [invoke,f] var answer = invoke(f);
    [outUnit,s] if (outUnit[s]=="$string") { [put,answer] put(answer); }
    else { [num,answer] num(answer); }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [env,argumentSlot,j] base = env[argumentSlot(0,j)];
            [parameterRow,extent,p] var width = extent[parameterRow(p)];
            [] var idx = 0;
            [idx,width] while (idx<width) {
                [entryCell,base,width,idx] var current = entryCell(base,width,idx);
                [put] put(" "); [num,entryMemory,entrySlot,current] num(entryMemory[entrySlot(current)]);
                [idx] idx = idx+1;
            }
        }
        [j] j = j+1;
    }
    [put] return put("\n");
}

// Frame starts are multiples of 64 scalar slots. Each of 1024 activations
// owns 1024 array cells. A final 1024-cell region holds entry arguments.
buffer flowMemory[1048576];
buffer entryMemory[1024];

// An array declaration clears every logical cell, an indexed assignment
// visits one cell. Both use the same checked addressing path.
unverified proc stepFlow(f,i,frame,l) uses [frameSlot,argumentSlot,logicalWidth,executable,action,evalValue,rhs,yes,no,extent,flowMemory,entryMemory,entrySlot,memOffset,lengthSlot,lengthName,error,elementAt,env,varSlot,target,child,slot,statementAfter,stepId] {
    [action,i] var k = action[i];
    [k] if (k=="return") { [] return 0; }
    [evalValue,rhs,i] var x = evalValue[rhs[i]];
    [statementAfter,i] var next = statementAfter[i];
    [k] if (k=="if" || k=="while") {
        [x,yes,i,no] var start = x ? yes[i] : no[i];
        [executable,start,statementAfter] var branch = executable(start,statementAfter[start]);
        [branch,k,x,i,next] next = branch ? branch : k=="while" && x ? i : next;
    }
    [k] if (k=="var" || k=="set") {
        [l,target,i] var owner = l ? target[l] : i;
        [extent,owner] if (extent[owner]) {
            [logicalWidth,argumentSlot,frame,env,lengthSlot,owner,lengthName,extent] var width =
                logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[owner],lengthName[owner]!=0,extent[owner]);
            [owner,memOffset,env,argumentSlot,frame,slot,l] var base = owner<16384 ? memOffset[owner] : env[argumentSlot(frame,slot[l])];
            [l,width] var remaining = l ? 1 : width;
            [remaining] while (remaining) {
                [remaining] remaining = remaining-1;
                [elementAt,owner,frame,base,width,l,evalValue,child,remaining] var address =
                    elementAt(owner,frame,base,width,l ? evalValue[child[l*8]] : remaining);
                [address] if (address<0) { [error] error("index-range"); }
                [address] if (address<1048576) { [flowMemory,address,x,l] flowMemory[address] = l ? x : 0; }
                else { [entryMemory,entrySlot,address,x] entryMemory[entrySlot(address)] = x; }
            }
        } else { [env,frameSlot,frame,l,slot,varSlot,i,x] env[frameSlot(frame,l ? slot[l] : varSlot[i])] = x; }
    }
    [stepId,f,next] stepId[f] = next;
    [next,rhs,error] return next ? rhs[next] : error("missing-return");
}

// Acyclic calls have at most one live activation per function. The caller
// and its pending expression survive the callee without a native C frame.
buffer stepId[1025];
buffer returnPoint[1025];
buffer callParent[1025];

// With e == 0, start the guard or body. Completing a guard enters the
// same body path. Only a completed body returns zero to the caller.
unverified proc nextRoot(f,frame,e) uses [publishPure,dataSlot,pre,spec,evalValue,issue,fnLine,contract,initBody,executable,statementAfter,stepId,body,order,env,arity,nodeCount,nodeExpr,rhs,lhs,op,child,stepFlow] {
    [pre,spec,f] var guard = pre[spec[f]];
    [e,guard] if (!e || e==guard) {
        [e,guard] if (!e && guard) { [guard] return guard; }
        [evalValue,e] if (e && !evalValue[e]) { [issue,fnLine,f,contract] issue(fnLine[f],"precondition",contract[f]); }
        [executable,body,f,statementAfter] var head = executable(body[f],statementAfter[body[f]]);
        [initBody,stepId,f,body,head,rhs,nodeExpr,order] return initBody(
            stepId[f,1],body[f],head,rhs[head],nodeExpr[order[f*32]]);
    }
    [stepId,f] var i = stepId[f];
    [body,f] if (!body[f]) {
        [order,f,i] var n = order[f*32+i];
        [publishPure,stepId,env,dataSlot,frame,arity,f,n,nodeCount,evalValue,e,order] var next = publishPure(
            stepId[f,1],env[dataSlot(frame,arity[f],f,n,nodeCount[f]),1],evalValue[e],nodeCount[f],order[f*32,32],f);
        [next,nodeExpr] return next ? nodeExpr[next] : 0;
    }
    [lhs,i] var l = lhs[i];
    [l,e,rhs,i,op] if (l && e==rhs[i] && op[l]=="at") { [child,l] return child[l*8]; }
    [stepFlow,f,i,frame,l] return stepFlow(f,i,frame,l);
}

buffer parentEdge[65536];
// resumeAt is negative when entering a frame (e == 0) or finishing a
// node. Zero starts a fresh node, positive positions resume after a child.
// Only a failed enterNode leaves both e and resumeAt zero.
unverified proc invoke(f) uses [frameArgument,parameterRow,spec,arity,extent,lower,upper,issue,fnLine,parameter,argumentSlot,enterNode,parentEdge,steps,error,op,evalValue,child,nextOperand,count,childEdge,pushFrame,env,target,enterCall,callParent,returnPoint,applyValue,resumePosition,resumeNode,nextRoot,leaveCall] {
    [] var frame = 0;
    [] var e = 0;
    [] var resumeAt = -1;
    [e,resumeAt] while (e || resumeAt) {
        [] var linkIndex = 0;
        [resumeAt] if (resumeAt>=0) {
            [op,e] var k = op[e];
            [nextOperand,count,e,resumeAt,k,evalValue,child] resumeAt = nextOperand(count[e],resumeAt,k=="?:",
                resumeAt && evalValue[child[e*8]],k=="&&",k=="||");
            [resumeAt] if (resumeAt>=0) {
                [childEdge,e,resumeAt] linkIndex = childEdge(e,resumeAt);
                [child,linkIndex] e = child[linkIndex];
                [] resumeAt = 0;
            } else {
                [k] if (k=="call") {
                    [pushFrame,frame] frame = pushFrame(frame);
                    [frame] if (!frame) { [error] error("runtime-depth"); }
                    [enterCall,callParent,returnPoint,target,f,e] f = enterCall(
                        callParent[target[e],1],returnPoint[target[e],1],f,target[e],e);
                    [] e = 0;
                } else {
                    [evalValue,e,applyValue,frame] evalValue[e] = applyValue(e,frame);
                }
            }
        } else {
            [parentEdge,e] var back = parentEdge[e];
            [back] if (back) {
                [resumePosition,back] resumeAt = resumePosition(back);
                [resumeNode,parentEdge,e] e = resumeNode(parentEdge[e,1]);
            } else {
                [e] if (!e) {
                    [] var j = 0;
                    [j,arity,f] while (j<arity[f]) {
                        [spec,f,j] var p = spec[f]*8+j;
                        [frameArgument,env,argumentSlot,frame,j,evalValue,child,childEdge,returnPoint,f,extent,parameterRow,p,lower,upper] var ok =
                            frameArgument(env[argumentSlot(frame,j),1],frame,frame ? evalValue[child[childEdge(returnPoint[f],j)]] : 0,
                                extent[parameterRow(p)],lower[p],upper[p]);
                        [ok] if (!ok) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"argument-range",parameter[p]); }
                        [j] j = j+1;
                    }
                }
                [nextRoot,f,frame,e] var next = nextRoot(f,frame,e);
                [next] if (next) {
                    [next] e = next;
                    [] resumeAt = 0;
                } else {
                    [frame] if (!frame) { [evalValue,e] return evalValue[e]; }
                    [returnPoint,f] var savedNode = returnPoint[f];
                    [callParent,f] var savedParent = callParent[f];
                    [leaveCall,callParent,f,returnPoint,evalValue,savedNode,e,frame] frame =
                        leaveCall(callParent[f,1],returnPoint[f,1],evalValue[savedNode,1],evalValue[e],frame);
                    [savedNode] e = savedNode;
                    [savedParent] f = savedParent;
                }
            }
        }
        [resumeAt] if (!resumeAt) {
            [enterNode,parentEdge,e,linkIndex,steps] e = enterNode(parentEdge[e,1],e,linkIndex,steps);
        }
    }
    [error] return error("runtime-budget");
}

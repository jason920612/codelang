// Concrete evaluation uses the resolved, acyclic graph. Each expression
// has one parent and can be active at most once. No recursive evaluation.
buffer evalValue[65536];
unverified proc applyValue(e,frame) uses [spanText,joinText,joinedSize,precedes,len,frameSlot,argumentSlot,logicalWidth,lengthSlot,lengthName,sliceLimit,error,evalValue,extent,memOffset,flowMemory,entryMemory,entrySlot,elementAt,op,env,slot,val,child,target,relation,orderSign,comparisonCode,byte] {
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
    [k] if (k=="neg") { [x] return -x; }
    [k] if (k=="?:") { [evalValue,child,e,x] return evalValue[child[e*8+(x ? 1 : 2)]]; }
    [k,x] if (k=="&&" && !x) { [] return 0; }
    [k,x] if (k=="||" && x) { [] return 1; }
    [evalValue,child,e] var y = evalValue[child[e*8+1]];
    [k,slot,e] if (k=="+" && slot[e]==3) {
        [joinedSize,len,x,y] if (joinedSize(len(x),len(y))<0) { [error] error("string-length"); }
        [joinText,x,y] return joinText(x,y);
    }
    [k] if (k=="+") { [x,y] return x+y; }
    [k] if (k=="-") { [x,y] return x-y; }
    [k] if (k=="*") { [x,y] return x*y; }
    [k] if (k=="/") { [x,y] return x/y; }
    [k] if (k=="%") { [x,y] return x%y; }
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

unverified proc stepFlow(i,frame) uses [frameSlot,argumentSlot,logicalWidth,executable,action,evalValue,rhs,yes,no,extent,flowMemory,entryMemory,entrySlot,cellAddress,memOffset,lengthSlot,lengthName,error,elementAt,env,varSlot,lhs,target,child,slot,statementAfter] {
    [action,i] var k = action[i];
    [evalValue,rhs,i] var x = evalValue[rhs[i]];
    [k] if (k=="if" || k=="while") {
        [x,yes,i,no] var start = x ? yes[i] : no[i];
        [executable,start,statementAfter] var branch = executable(start,statementAfter[start]);
        [branch] if (branch) { [branch] return branch; }
        [k,x] if (k=="while" && x) { [i] return i; }
    }
    [k] if (k=="var") {
        [extent,i] if (extent[i]) {
            [] var j = 0;
            [logicalWidth,argumentSlot,env,frame,lengthSlot,i,lengthName,extent] var width =
                logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[i],lengthName[i]!=0,extent[i]);
            [j,width] while (j<width) {
                [cellAddress,frame,memOffset,i,width,j] var address = cellAddress(frame,memOffset[i],width,j);
                [address] if (address<0) { [error] error("index-range"); }
                [flowMemory,address] flowMemory[address] = 0;
                [j] j = j+1;
            }
        } else { [env,frameSlot,frame,varSlot,i,x] env[frameSlot(frame,varSlot[i])] = x; }
    }
    [k] if (k=="set") {
        [lhs,i] var l = lhs[i];
        [target,l] var owner = target[l];
        [extent,owner] if (extent[owner]) {
            [evalValue,child,l] var idx = evalValue[child[l*8]];
            [logicalWidth,argumentSlot,frame,env,lengthSlot,owner,lengthName,extent] var available =
                logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[owner],lengthName[owner]!=0,extent[owner]);
            [owner,memOffset,env,argumentSlot,frame,slot,l] var base = owner<16384 ? memOffset[owner] : env[argumentSlot(frame,slot[l])];
            [elementAt,owner,frame,base,available,idx] var address = elementAt(owner,frame,base,available,idx);
            [address] if (address<0) { [error] error("index-range"); }
            [address] if (address<1048576) { [flowMemory,address,x] flowMemory[address] = x; }
            else { [entryMemory,entrySlot,address,x] entryMemory[entrySlot(address)] = x; }
        } else { [env,frameSlot,frame,slot,l,x] env[frameSlot(frame,slot[l])] = x; }
    }
    [statementAfter,i] return statementAfter[i];
}

// Acyclic calls have at most one live activation per function. The caller
// and its pending expression survive the callee without a native C frame.
buffer stepId[1025];
buffer returnPoint[1025];
buffer callParent[1025];
unverified proc loadFrame(f,frame) uses [parameterRow,argumentSlot,extent,spec,arity,env,lower,upper,issue,fnLine,parameter,pre,initBody,stepId,body,rhs,nodeExpr,order,executable,statementAfter] {
    [spec,f] var s = spec[f];
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [env,argumentSlot,frame,j] var x = env[argumentSlot(frame,j)];
        [parameterRow,x,lower,s,j,upper,extent] if (!extent[parameterRow(s*8+j)] && (x<lower[s*8+j] || x>upper[s*8+j])) { [issue,fnLine,f,parameter,s,j] issue(fnLine[f],"argument-range",parameter[s*8+j]); }
        [j] j = j+1;
    }
    [pre,s] if (pre[s]) { [pre,s] return pre[s]; }
    [executable,body,f,statementAfter] var head = executable(body[f],statementAfter[body[f]]);
    [initBody,stepId,f,body,head,rhs,nodeExpr,order] return initBody(
        stepId[f,1],body[f],head,rhs[head],nodeExpr[order[f*32]]);
}
// After evaluating a root, return the next root. Zero completes the call.
unverified proc nextRoot(f,frame,e) uses [dataSlot,pre,spec,evalValue,issue,fnLine,contract,initBody,executable,statementAfter,stepId,body,order,env,arity,nodeCount,nodeExpr,action,lhs,rhs,op,child,stepFlow,error] {
    [e,pre,spec,f] if (e==pre[spec[f]]) {
        [evalValue,e] if (!evalValue[e]) { [issue,fnLine,f,contract] issue(fnLine[f],"precondition",contract[f]); }
        [executable,body,f,statementAfter] var head = executable(body[f],statementAfter[body[f]]);
        [initBody,stepId,f,body,head,rhs,nodeExpr,order] return initBody(
            stepId[f,1],body[f],head,rhs[head],nodeExpr[order[f*32]]);
    }
    [stepId,f] var i = stepId[f];
    [body,f] if (!body[f]) {
        [order,f,i] var n = order[f*32+i];
        [env,dataSlot,frame,arity,f,n,nodeCount,evalValue,e] env[dataSlot(frame,arity[f],f,n,nodeCount[f])] = evalValue[e];
        [stepId,f,i] stepId[f] = i+1;
        [stepId,f,nodeCount,nodeExpr,order] return stepId[f]==nodeCount[f] ? 0 : nodeExpr[order[f*32+stepId[f]]];
    }
    [action,i] if (action[i]=="return") { [] return 0; }
    [lhs,i] var l = lhs[i];
    [l,e,rhs,i,op] if (l && e==rhs[i] && op[l]=="at") { [child,l] return child[l*8]; }
    [stepId,f,stepFlow,i,frame] stepId[f] = stepFlow(i,frame);
    [stepId,f] if (!stepId[f]) { [error] error("missing-return"); }
    [rhs,stepId,f] return rhs[stepId[f]];
}

buffer parentEdge[65536];
unverified proc invoke(f) uses [argumentSlot,loadFrame,enterNode,parentEdge,chargeSteps,steps,error,op,evalValue,child,nextOperand,count,childEdge,pushFrame,env,target,enterCall,callParent,returnPoint,applyValue,resumePosition,resumeNode,nextRoot,leaveCall] {
    [] var frame = 0;
    [loadFrame,f] var e = loadFrame(f,0);
    [enterNode,parentEdge,e] e = enterNode(parentEdge[e,1],e,0);
    [] var resumeAt = 0;
    [] var completeNode = 0;
    [e] while (e) {
        [completeNode] if (!completeNode) {
            [resumeAt] if (!resumeAt) {
                [chargeSteps,steps] var charged = chargeSteps(steps,1);
                [charged] if (!charged) { [error] error("runtime-budget"); }
            }
            [op,e] var k = op[e];
            [resumeAt,evalValue,child,e] var firstTrue = resumeAt && evalValue[child[e*8]]!=0;
            [k,firstTrue] var stop = (k=="&&" && !firstTrue) || (k=="||" && firstTrue);
            [nextOperand,count,e,resumeAt,k,firstTrue,stop] var pos = nextOperand(count[e],resumeAt,k=="?:",firstTrue,stop);
            [pos] if (pos>=0) {
                [childEdge,e,pos] var linkIndex = childEdge(e,pos);
                [child,linkIndex] var nextChild = child[linkIndex];
                [enterNode,parentEdge,nextChild,linkIndex] e = enterNode(parentEdge[nextChild,1],nextChild,linkIndex);
                [] resumeAt = 0;
            } else {
                [k] if (k=="call") {
                    [pushFrame,frame] frame = pushFrame(frame);
                    [frame] if (!frame) { [error] error("runtime-depth"); }
                    [] var j = 0;
                    [j,count,e] while (j<count[e]) {
                        [env,argumentSlot,frame,j,evalValue,child,childEdge,e] env[argumentSlot(frame,j)] = evalValue[child[childEdge(e,j)]];
                        [j] j = j+1;
                    }
                    [target,e] var g = target[e];
                    [enterCall,callParent,returnPoint,g,f,e] f = enterCall(callParent[g,1],returnPoint[g,1],f,g,e);
                    [loadFrame,f,frame] e = loadFrame(f,frame);
                    [enterNode,parentEdge,e] e = enterNode(parentEdge[e,1],e,0);
                    [] resumeAt = 0;
                } else {
                    [evalValue,e,applyValue,frame] evalValue[e] = applyValue(e,frame);
                    [] completeNode = 1;
                }
            }
        } else {
            [parentEdge,e] var back = parentEdge[e];
            [back] if (back) {
                [resumePosition,back] resumeAt = resumePosition(back);
                [resumeNode,parentEdge,e] e = resumeNode(parentEdge[e,1]);
                [] completeNode = 0;
            } else {
                [nextRoot,f,frame,e] var next = nextRoot(f,frame,e);
                [next] if (next) {
                    [enterNode,parentEdge,next] e = enterNode(parentEdge[next,1],next,0);
                    [] resumeAt = 0;
                    [] completeNode = 0;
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
    }
    [error] return error("missing-return");
}

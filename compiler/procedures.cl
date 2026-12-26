// Sequential procedures. Each statement has a declared edge set, plus its
// predecessor in the block. Buffer writes declare the target as well.
buffer nb[1];
buffer bufName[513];
buffer bufLine[513];
buffer size[513];
buffer body[1025];
buffer stTop[1];
buffer action[16384];
buffer stLine[16384];
buffer deps[16384];
buffer lhs[16384];
buffer rhs[16384];
buffer yes[16384];
buffer no[16384];
buffer after[16384];
buffer variable[16384];
buffer varLine[16384];

// Both input formats register through the same two-way map.
buffer bufIndex[65536];
// A vector statement names lanes with slices: target[start, W] = value,
// where every slice outside a call argument has the same literal width W.
// It stands for W ordinary statements in ascending lane order. In lane j a
// slice a[s, W] is the element a[s + j], and all other operands are repeated.
// A scalar target folds the lanes in order. The prover, the reports and the
// backends see only the expanded statements.
buffer laneArgs[520];
unverified proc laneWidth(e,inCall) uses [op,val,child,count,laneWidth] {
    [op,e] var k = op[e];
    [k] if (k=="slice") {
        [laneWidth,child,e] if (laneWidth(child[e*8],0)) { [] return -1; }
        [inCall,val,child,e] return inCall ? 0 : val[child[e*8+1]];
    }
    [] var w = 0;
    [] var j = 0;
    [j,count,e] while (j<count[e]) {
        [laneWidth,child,e,j,k] var inner = laneWidth(child[e*8+j],k=="call");
        [inner,w] if (inner<0 || inner && w && inner!=w) { [] return -1; }
        [inner] if (inner) { [inner] w = inner; }
        [j] j = j+1;
    }
    [w] return w;
}
unverified proc laneNode(k,v,at,n,level) uses [make,laneArgs,childEdge,attachOperand,count,height,child,eTop,issue] {
    [make,k,v,at] var e = make(k,v,at);
    [] var j = 0;
    [j,n] while (j<n) {
        [laneArgs,level,j] var a = laneArgs[level*8+j];
        [childEdge,e,j] var edgeId = childEdge(e,j);
        [attachOperand,count,e,height,child,edgeId,eTop,a] var attached = attachOperand(
            count[e,1],height[e,1],child[edgeId,1],e,eTop[0],a,height[a],edgeId);
        [attached] if (!attached) { [issue,at] issue(at,"limit","expression height"); }
        [j] j = j+1;
    }
    [e] return e;
}
unverified proc laneCopy(e,lane,level,keep) uses [op,loc,val,count,child,realText,make,laneArgs,laneNode,laneCopy,issue] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [level] if (level>=60) { [issue,at] issue(at,"limit","expression height"); }
    [k,keep] if (k=="slice" && !keep) {
        [child,e] var start = child[e*8];
        [op,start,realText] if (op[start]=="num" && !realText[start]) {
            [laneArgs,level,make,val,start,lane,at] laneArgs[level*8] = make("num",val[start]+lane,at);
        } else {
            [laneCopy,start,lane,level] var base = laneCopy(start,lane,level+2,0);
            [lane] if (lane) {
                [laneArgs,level,base] laneArgs[level*8+8] = base;
                [laneArgs,level,make,lane,at] laneArgs[level*8+9] = make("num",lane,at);
                [laneNode,at,level] base = laneNode("+",0,at,2,level+1);
            }
            [laneArgs,level,base] laneArgs[level*8] = base;
        }
        [laneNode,val,e,at,level] return laneNode("at",val[e],at,1,level);
    }
    [count,e] var n = count[e];
    [] var j = 0;
    [j,n] while (j<n) {
        [laneCopy,child,e,j,lane,level,k] var copy = laneCopy(child[e*8+j],lane,level+1,k=="call");
        [laneArgs,level,j,copy] laneArgs[level*8+j] = copy;
        [j] j = j+1;
    }
    [laneNode,k,val,e,at,n,level] var r = laneNode(k,val[e],at,n,level);
    [realText,r,e] realText[r] = realText[e];
    [r] return r;
}
// An exempt body has no declared kinds, so a binary64 literal in it would
// be computed with as its integer key. Reject the literal instead.
unverified proc realForbid(e) uses [op,realText,issue,loc,count,child,realForbid] {
    [e] if (!e) { [] return 0; }
    [op,e,realText] if (op[e]=="num" && realText[e]) { [issue,loc,e] issue(loc[e],"type","f64 in unverified definition"); }
    [] var j = 0;
    [j,count,e] while (j<count[e]) {
        [realForbid,child,e,j] realForbid(child[e*8+j]);
        [j] j = j+1;
    }
    [] return 0;
}
// Called once for each parsed statement, before it is linked to the next.
// The result is the last statement of the expansion, or the statement itself.
unverified proc laneExpand(i,safe) uses [realForbid,wire,lhs,rhs,op,val,child,laneWidth,issue,stLine,storeRow,stTop,error,action,deps,after,laneCopy] {
    [safe] if (!safe) { [realForbid,lhs,i] realForbid(lhs[i]); [realForbid,rhs,i] realForbid(rhs[i]); }
    [action,i,wire,safe] if (action[i]!="set" || wire[0] || !safe) { [i] return i; }
    [lhs,i] var sink = lhs[i];
    [rhs,i] var value = rhs[i];
    [laneWidth,value] var w = laneWidth(value,0);
    [op,sink,val,child] var declared = op[sink]=="slice" ? val[child[sink*8+1]] : 0;
    [w,declared] if (w<0 || w && declared && w!=declared) { [issue,stLine,i] issue(stLine[i],"lane-width","slices differ"); }
    [declared,w] var lanes = declared ? declared : w;
    [lanes] if (!lanes) { [i] return i; }
    [i] var r = i;
    [] var j = 0;
    [j,lanes] while (j<lanes) {
        [j] if (j) {
            [storeRow,stTop] var next = storeRow(stTop,16383);
            [next] if (!next) { [error] error("limit"); }
            [stLine,next,i] stLine[next] = stLine[i];
            [action,next] action[next] = "set";
            // Every lane reads and writes the same names, so the list is shared.
            [deps,next,i] deps[next] = deps[i];
            [after,r,next] after[r] = next;
            [next] r = next;
        }
        [lhs,r,laneCopy,sink,j] lhs[r] = laneCopy(sink,j,0,0);
        [rhs,r,laneCopy,value,j] rhs[r] = laneCopy(value,j,0,0);
        [j] j = j+1;
    }
    [r] return r;
}
// Decode one row. A source expression statement begins with a name,
// so its first expression is an assignment target or the complete call.
unverified proc procBlock(safe,json) uses [need,storeRow,stTop,error,stLine,row,currentToken,deps,edges,readWord,tokens,nextToken,cursor,sourceAction,tokenKind,tokenText,graphExpr,action,varLine,variable,readRange,op,lhs,rhs,actionError] {
    [json] if (json) { [need] need("["); }
    [storeRow,stTop] var i = storeRow(stTop,16383);
    [i] if (!i) { [error] error("limit"); }
    [stLine,i,row,currentToken] stLine[i] = row(currentToken);
    [deps,i,edges] deps[i] = edges();
    [] var k = 0;
    [] var first = 0;
    [json] if (json) {
        [need] need(",");
        [readWord] k = readWord(-1);
        [need] need(",");
    } else {
        [tokens,nextToken,cursor,currentToken] var ahead = tokens[nextToken(cursor,currentToken)];
        // Only identifiers are keywords. A malformed numeric spelling
        // can exceed the string limit and must still reach integer().
        [sourceAction,currentToken,safe,tokenKind,ahead,tokenText] if (tokenKind(currentToken[0])==1 && sourceAction(
            tokenText(currentToken[0]),safe,tokenKind(ahead),tokenText(ahead)=="=" || tokenText(ahead)=="[")) {
            [readWord] k = readWord(0);
        } else {
            [graphExpr,json] first = graphExpr(json);
            [readWord] k = readWord("=") ? "set" : "do";
        }
    }
    [action,i,k] action[i] = k;
    [k] if (k=="var") {
        [varLine,i,row,currentToken] varLine[i] = row(currentToken);
        [variable,i,readWord] variable[i] = readWord(-2);
        [json] if (json) { [need] need(","); }
        [safe] if (safe) { [readRange,i] readRange(i); }
        [json] if (!json) { [need] need("="); }
    }
    [k] if (k=="set") {
        [json] if (json) { [graphExpr,json] first = graphExpr(json); }
        [op,first,json,safe] if (op[first]!="id" && op[first]!="at" && (json || !safe || op[first]!="slice")) { [error] error("assignment"); }
        [lhs,i,first] lhs[i] = first;
        [json] if (json) { [need] need(","); }
    }
    [k] var branch = k=="if" || k=="while";
    [branch,json] if (branch && !json) { [need] need("("); }
    [rhs,i,k,json,first,graphExpr] rhs[i] = !json && k=="do" ? first : graphExpr(json);
    [branch] if (branch) {
        [need,json] need(json ? "," : ")");
    } else {
        [actionError,k,safe,json,op,rhs,i] var fault = actionError(k,safe,json,op[rhs[i]]=="call");
        [fault] if (fault!="") { [error,fault] error(fault); }
        [json] if (!json) { [need] need(";"); }
    }
    [i] return i;
}
// The outer reader has consumed the two keywords or their graph fields.
// Both formats now register argument names, slots and locations together.
unverified proc readProcs(json) uses [issue,local,nameSlots,field,need,readWord,error,row,readDeclaration,beginParameter,arity,argLine,addLocal,uses,edges,body,graphBlock,currentToken] {
    [readDeclaration] var f = readDeclaration(0);
    [json] if (json) { [field] field("args",","); }
    [need,json] need(json ? "[" : "(");
    [json] var close = json ? "]" : ")";
    [readWord,close] if (!readWord(close)) {
        // Reserve the source row before reading the name, as in readParams.
        // Its column counts only earlier parameters in this function.
        [arity,f,readWord] while (!arity[f] || readWord(",")) {
            [beginParameter,f,arity] var p = beginParameter(f,arity[f,1]);
            [p] if (!p) { [error] error("arity"); }
            [row,currentToken] var at = row(currentToken);
            [argLine,p,at] argLine[p] = at;
            [readWord] var key = readWord(-2);
            [addLocal,local,f,p,key,nameSlots] var added = addLocal(local[f*64,64],p%8,key,nameSlots[key/2,1]);
            [added] if (!added) { [issue,at,key] issue(at,"duplicate",key); }
        }
        [need,close] need(close);
    }
    [json] if (json) { [field] field("uses",","); } else { [need] need("uses"); }
    [uses,f,edges] uses[f] = edges();
    [json] if (json) { [field] field("body",","); }
    [body,f,graphBlock] body[f] = graphBlock(0,0);
    [] return 0;
}
// A stateful call occupies the root of one statement. Its 8 arguments
// have at most 28 unordered pairs. Bit order is (0,1), (0,2), (1,2), ...
// Both the C emitter and the cache key consume this same set of guards.
// Eight origins and their signed displacements. Binding all arguments
// precedes planning. No recursive expression walk can intervene.
buffer loanTerms[16];
buffer guardPairs[16384];
buffer lastGuard[1025];
unverified proc planGuards(e,f,s) uses [parameterRow,count,child,extent,updateCount,target,op,literalOffset,loanGuard,relativeGuard,loanTerms,appendGuard,publishGuards,size,issue,loc,val,writeRoot,writeSite,guardPairs,lastGuard] {
    [] var mask = 0;
    // Pack in reverse, including a zero for every pair with a scalar.
    [count,e] var j = count[e]-1;
    [j] while (j>0) {
        [s,j] var q = s*8+j;
        [child,e,j] var b = child[e*8+j];
        [j] var i = j;
        [i] while (i) {
            [i] i = i-1;
            [s,i] var p = s*8+i;
            [child,e,i] var a = child[e*8+i];
            [] var guard = 0;
            [parameterRow,extent,p,q] if (extent[parameterRow(p)] && extent[parameterRow(q)]) {
                [parameterRow,op,a,extent,p] var leftWidth = op[a]=="slice" ? extent[parameterRow(p)] : 0;
                [parameterRow,op,b,extent,q] var rightWidth = op[b]=="slice" ? extent[parameterRow(q)] : 0;
                [child,a] var x = child[a*8];
                [child,b] var y = child[b*8];
                [literalOffset,op,val,x] var left = literalOffset(op[x]=="num",val[x]);
                [literalOffset,op,val,y] var right = literalOffset(op[y]=="num",val[y]);
                [loanGuard,target,a,b,updateCount,p,q,size,leftWidth,rightWidth,left,right]
                    guard = loanGuard(target[a],target[b],updateCount[p]+updateCount[q],
                                      size[target[a]],leftWidth,rightWidth,left,right);
                [guard] if (guard==1) {
                    [relativeGuard,loanTerms,i,j,leftWidth,rightWidth] guard = relativeGuard(
                        loanTerms[i],loanTerms[j],loanTerms[8+i],loanTerms[8+j],leftWidth,rightWidth);
                }
                [guard] if (guard<0) { [issue,loc,e,val] issue(loc[e],"update-alias",val[e]); }
            }
            [appendGuard,mask,guard] mask = appendGuard(mask,guard);
        }
        [j] j = j-1;
    }
    [writeRoot] var site = writeRoot[0];
    [publishGuards,writeSite,e,guardPairs,site,lastGuard,f,mask] return publishGuards(
        writeSite[e,1],guardPairs[site,1],lastGuard[f,1],site,mask);
}

// Keep the base buffer ID for effects and alias checks. Only the offset
// may enter a numeric slot.
unverified proc bindBuffers(e,f,d,s) uses [parameterRow,writeContext,writeCount,writeRoot,rhs,count,extent,child,val,op,bufIndex,issue,loc,viewStarts,size,has,uses,target,mergeUse,edgeMode,updateCount,planGuards,loanTerms,loanShift,literalOffset] {
    [] var j = 0;
    // The raw caller can skip a proof, but must keep a write visible.
    [writeContext,writeCount,s,writeRoot,rhs,e] var site = writeContext(writeCount[s],writeRoot[0],rhs[writeRoot[0]],e);
    [site] if (site<0) {
        [issue,loc,e,val] issue(loc[e],"update-context",val[e]);
    }
    [j,count,e] while (j<count[e]) {
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var width = extent[parameterRow(p)];
        [width] if (width) {
            [child,e,j] var a = child[e*8+j];
            [val,a] var name = val[a];
            [op,a] var sliced = op[a]=="slice";
            [op,a,sliced,bufIndex,name] var b = (op[a]=="id" || sliced) ? bufIndex[name] : 0;
            [b] if (!b) { [issue,loc,a,val,e] issue(loc[a],"array-boundary",val[e]); }
            [viewStarts,size,b,sliced,val,child,a,width] if (!viewStarts(size[b],sliced ? val[child[a*8+1]] : 0,width)) { [issue,loc,a,name] issue(loc[a],"array-length",name); }
            [sliced,site] if (sliced && site) {
                [child,a] var start = child[a*8];
                [child,start] var lhsId = child[start*8];
                [child,start] var rhsId = child[start*8+1];
                [loanShift,loanTerms,j,op,start,val,lhsId,rhsId,literalOffset] var shift = loanShift(
                    loanTerms[j,1],op[start]=="id" ? val[start] : 0,
                    op[start]=="+" ? 1 : op[start]=="-" ? -1 : 0,
                    op[lhsId]=="id" ? val[lhsId] : 0,op[rhsId]=="id" ? val[rhsId] : 0,
                    literalOffset(op[lhsId]=="num",val[lhsId]),literalOffset(op[rhsId]=="num",val[rhsId]));
                [loanTerms,j,shift] loanTerms[8+j] = shift;
            }
            [has,d,name,loc,a] has(d,name,loc[a],1,0);
            [has,uses,f,name,loc,a] var idx = has(uses[f],name,loc[a],1,1);
            [target,a,b] target[a] = b;
            [edgeMode,idx,mergeUse,updateCount,p] mergeUse(edgeMode[idx,1],updateCount[p] ? 3 : 1);
        }
        [j] j = j+1;
    }
    [site] if (site) { [planGuards,e,f,s] planGuards(e,f,s); }
    [] return 0;
}
// Count temporary slots in the existing binding walk. Eager calls and
// binary operators save earlier operands. Lazy branches reuse the same slots.
buffer scratch[1025];
buffer literalCount[1025];
// A checked callee needs an ordinary boundary (1), a direct writer (2),
// both (3), or neither (0). Call slots start at zero. Only the producer
// immediately under a stream statement is marked as a direct writer.
buffer boundaryUse[1025];
unverified proc checkProcExpr(e,f,n,d,writing) uses [local,nameSlots,bindBuffers,saveOperands,advanceTemp,boundaryUse,spec,viewCells,mergeUse,edgeMode,op,val,has,loc,slot,localIndex,uses,target,bufIndex,issue,fnIndex,builtin,len,builtinNames,arity,count,checkProcExpr,child,peak,tempUse,literalSlot,literalCount] {
    [op,e] var k = op[e];
    [val,e] var name = val[e];
    [k,name] if (k=="text" && name) {
        [literalSlot,literalCount,f] var cell = literalSlot(literalCount[f,1]);
        [slot,e,cell] slot[e] = cell;
    }
    [k] if (k=="slice") {
        // Only bindBuffers marks a direct contracted array argument.
        [target,e] if (!target[e]) { [issue,loc,e,name] issue(loc[e],"slice-context",name); }
        [checkProcExpr,child,e,f,n,d] return checkProcExpr(child[e*8],f,n,d,0);
    }
    [k] if (k=="span") { [issue,loc,e] issue(loc[e],"type","use part in an unverified procedure"); }
    [k] if (k=="#") { [issue,loc,e] issue(loc[e],"type","use len in an unverified procedure"); }
    [k] if (k=="id" || k=="call" || k=="at") {
        [has,d,name,loc,e] has(d,name,loc[e],1,0);
        [k] if (k=="id") {
            [slot,e,localIndex,local,f,n,name,nameSlots] slot[e] = localIndex(local[f*64,64],n,name,nameSlots[name/2]);
            [slot,e] if (slot[e]<0) { [issue,loc,e,name] issue(loc[e],"unknown-value",name); }
        } else {
            [has,uses,f,name,loc,e] var idx = has(uses[f],name,loc[e],1,1);
            [k] if (k=="at") {
                [target,e,bufIndex,name] target[e] = bufIndex[name];
                [target,e] if (!target[e]) { [issue,loc,e,name] issue(loc[e],"unknown-buffer",name); }
                [edgeMode,idx,mergeUse,writing] mergeUse(edgeMode[idx,1],writing ? 2 : 1);
            } else {
                [fnIndex,name] var g = fnIndex[name];
                [g,arity,builtin,len,builtinNames,name] var a = g ? arity[g] : builtin(name,len(name),builtinNames);
                [a,count,e] if (a!=count[e]) { [issue,loc,e,a,name] issue(loc[e],a<0 ? "unknown-function" : "arity",name); }
                [target,e,g] target[e] = g;
                [spec,g] if (spec[g]) {
                    [mergeUse,boundaryUse,g,slot,e] mergeUse(boundaryUse[g,1],slot[e]+1);
                    [viewCells,spec,g] if (viewCells[spec[g]]) { [bindBuffers,e,f,d,spec,g] bindBuffers(e,f,d,spec[g]); }
                }
            }
        }
    }
    [saveOperands,k,count,e] var save = saveOperands(k,count[e]);
    [] var words = 0;
    [] var held = 0;
    [] var j = 0;
    [j,count,e] while (j<count[e]) {
        [child,e,j] var argNode = child[e*8+j];
        [advanceTemp,held,op,target,argNode] var next = advanceTemp(held,op[argNode]=="id",target[argNode]);
        [next,held] if (next!=held) {
            [checkProcExpr,argNode,f,n,d] var sub = checkProcExpr(argNode,f,n,d,0);
            [peak,words,held,sub] words = peak(words,held,sub);
            [save] if (save) { [next] held = next; }
            [tempUse,words,held] words = tempUse(words,held);
            [words] if (words<0) { [issue,loc,e] issue(loc[e],"limit","temporary slots"); }
        }
        [j] j = j+1;
    }
    [words] return words;
}
unverified proc checkBlock(f,i,n) uses [has,uses,count,child,pureCount,exempt,multiResult,spec,outUnit,streamTarget,local,nameSlots,varLine,writeRoot,writeGate,issue,stLine,fnName,action,lhs,op,slot,localIndex,val,loc,checkProcExpr,deps,rhs,globalName,builtin,len,builtinNames,bufIndex,fnIndex,variable,addLocal,checkBlock,yes,no,after,scratch,peak,tempUse] {
    [] var exits = 0;
    [i] while (i) {
        [exits] if (exits) { [issue,stLine,i,fnName,f] issue(stLine[i],"dead-node",fnName[f]); }
        [action,i] var k = action[i];
        [lhs,i] var l = lhs[i];
        [] var held = 0;
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [slot,l,localIndex,local,f,n,val,nameSlots] slot[l] = localIndex(local[f*64,64],n,val[l],nameSlots[val[l]/2]);
                [slot,l] if (slot[l]<0) { [issue,loc,l,val] issue(loc[l],"unknown-value",val[l]); }
            } else {
                [scratch,f,peak,checkProcExpr,l,n,deps,i] scratch[f] = peak(scratch[f],0,checkProcExpr(l,f,n,deps[i],1));
                // Keep the destination index alive while evaluating the RHS.
                [] held = 1;
            }
        }
        [writeGate,writeRoot,i,k,op,l] var branch = writeGate(writeRoot,i,k,0,op[l]=="id",1);
        // Keep both calls in the graph. The outer put has no temporary
        // string handle. Bind the producer in the ordinary argument walk.
        [rhs,i] var root = rhs[i];
        [k] if (k=="stream") {
            [op,root,val,count,child] if (op[root]!="call" || val[root]!="put" || count[root]!=1 || op[child[root*8]]!="call") {
                [issue,stLine,i] issue(stLine[i],"stream-output","expected put(call)");
            }
            [has,deps,i,loc,root] has(deps[i],"put",loc[root],1,0);
            [has,uses,f,loc,root] has(uses[f],"put",loc[root],1,1);
            [child,root] root = child[root*8];
            [fnIndex,val,root] var g = fnIndex[val[root]];
            [streamTarget,g,pureCount,exempt,multiResult,spec,outUnit] if (!streamTarget(g,pureCount[0],exempt[g],multiResult[spec[g]],outUnit[spec[g]]=="$string")) {
                [issue,loc,root,val] issue(loc[root],"stream-result",val[root]);
            }
            [slot,root] slot[root] = 1;
        }
        [checkProcExpr,root,f,n,deps,i] var words = checkProcExpr(root,f,n,deps[i],0);
        [writeRoot] writeRoot[0] = 0;
        [tempUse,peak,scratch,f,held,words] var required = tempUse(peak(scratch[f],held,words),held);
        [required] if (required<0) { [issue,stLine,i] issue(stLine[i],"limit","temporary slots"); }
        [scratch,f,required] scratch[f] = required;
        [has,deps,i,stLine] has(deps[i],0,stLine[i],0,0);
        [k] if (k=="var") {
            [globalName,variable,i,builtin,len,builtinNames,bufIndex,fnIndex] if (globalName(bufIndex[variable[i]],fnIndex[variable[i]],builtin(variable[i],len(variable[i]),builtinNames))) { [issue,varLine,i,variable] issue(varLine[i],"reserved",variable[i]); }
            [n] if (n>=64) { [issue,varLine,i,variable] issue(varLine[i],"limit",variable[i]); }
            [addLocal,local,f,n,variable,i,nameSlots] n = addLocal(local[f*64,64],n,variable[i],nameSlots[variable[i]/2,1]);
            [n] if (!n) { [issue,varLine,i,variable] issue(varLine[i],"duplicate",variable[i]); }
        }
        [branch] if (branch) {
            [checkBlock,f,yes,i,n] var left = checkBlock(f,yes[i],n);
            // Check the second arm even when the first one falls through.
            [checkBlock,f,no,i,n,left] exits = checkBlock(f,no[i],n) && left;
        }
        [k] if (k=="return") { [] exits = 1; }
        [after,i] i = after[i];
    }
    [exits] return exits;
}
buffer pureCount[1];
unverified proc checkProcs() uses [indexLocal,nameSlots,argLine,nodeIdLine,spec,currentFn,bufIndex,fnName,builtin,len,builtinNames,issue,fnLine,nf,arity,local,globalName,fnIndex,nodeCount,checkBlock,body,has,uses,bodyStop,stTop,variable,varLine] {
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var contracted = spec[f]!=0;
        // Resolve all procedure names here, after reading every declaration.
        // Raw procedures have no intent and no result node to exclude.
        [bufIndex,fnName,f,builtin,len,builtinNames] if (bufIndex[fnName[f]] || builtin(fnName[f],len(fnName[f]),builtinNames)>=0) {
            [issue,fnLine,f,contracted,fnName,bufIndex] issue(fnLine[f],contracted || !bufIndex[fnName[f]] ? "reserved" : "duplicate",fnName[f]);
        }
        // Late buffer and procedure names are now available. Check the
        // contracted body's declarations before its parameters and lets.
        [body,f] var i = body[f];
        [contracted,i] if (contracted && i) {
            [f] var stop = -f;
            [stop] while (stop<0) {
                [bodyStop,stop,nf,body,stTop] stop = bodyStop(-stop,nf[0],-stop<nf[0] ? body[1-stop] : 0,stTop[0]);
            }
            [i,stop] while (i<stop) {
                [variable,i,globalName,builtin,len,builtinNames,bufIndex,fnIndex] if (variable[i] && globalName(bufIndex[variable[i]],fnIndex[variable[i]],builtin(variable[i],len(variable[i]),builtinNames))) {
                    [issue,varLine,i,variable] issue(varLine[i],"reserved",variable[i]);
                }
                [i] i = i+1;
            }
        }
        [] var j = 0;
        // Only a nonempty node list has a final result to exclude.
        [j,arity,f,nodeCount,contracted] while (j<arity[f]+nodeCount[f]-contracted) {
            [local,f,j] var key = local[f*64+j];
            [globalName,key,builtin,len,builtinNames,bufIndex,fnIndex] if (globalName(bufIndex[key],fnIndex[key],builtin(key,len(key),builtinNames))) {
                [issue,j,arity,f,argLine,contracted,spec,nodeIdLine,key] issue(j<arity[f] ? argLine[(contracted ? spec[f] : f)*8+j] : nodeIdLine[f*32+j-arity[f]],"reserved",key);
            }
            [contracted] if (!contracted) { [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j); }
            [j] j = j+1;
        }
        [contracted] if (!contracted) {
            [checkBlock,f,i,arity] if (!checkBlock(f,i,arity[f])) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
            [has,uses,f,fnLine] has(uses[f],0,fnLine[f],0,1);
        }
        [f] f = f+1;
    }
    [currentFn] currentFn[0] = 0;
    [] return 0;
}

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
        [op,first] if (op[first]!="id" && op[first]!="at") { [error] error("assignment"); }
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

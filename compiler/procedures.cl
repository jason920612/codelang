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
unverified proc readBuffer() uses [nb,nextIndex,error,bufLine,row,readWord,builtin,len,builtinNames,registerSymbol,bufIndex,bufName,issue,need,wire,size,integer,currentToken] {
    [nb,nextIndex] var b = nextIndex(nb[0],513);
    [b] if (!b) { [error] error("limit"); }
    [row,currentToken] var at = row(currentToken);
    [readWord] var name = readWord(1);
    [builtin,len,builtinNames,name] if (builtin(name,len(name),builtinNames)>=0) { [issue,at,name] issue(at,"duplicate",name); }
    [registerSymbol,bufIndex,name,bufName,b,nb,bufLine,at] var inserted = registerSymbol(bufIndex[name,1],bufName[b,1],nb,bufLine[b,1],name,b,at);
    [inserted] if (!inserted) { [issue,at,name] issue(at,"duplicate",name); }
    [need,wire] need(wire[0] ? "," : "[");
    [size,b,integer] size[b] = integer(0);
    [size,b] if (size[b]<1 || size[b]>1048576) { [error] error("buffer-size"); }
    [need] return need("]");
}
unverified proc procBlock(depth,safe) uses [varLine,tokenText,tokens,tokenKind,nextToken,cursor,storeRow,readProof,readRange,error,need,take,stTop,after,stLine,row,deps,edges,peek,action,rhs,expr,yes,procBlock,no,variable,readWord,op,lhs,currentToken] {
    [depth] if (depth>48) { [error] error("limit"); }
    [need] need("{");
    [] var start = 0;
    [] var tail = 0;
    // At the outer checked block the reader owns the optional proof
    // and closing brace. Every ordinary statement starts with its edges.
    [safe,depth,peek,currentToken,take] while (safe && !depth ? peek(currentToken,"$string")=="[" : !take("}")) {
        [storeRow,stTop] var i = storeRow(stTop,16383);
        [i] if (!i) { [error] error("limit"); }
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] start = i; }
        [i] tail = i;
        [stLine,i,row,currentToken] stLine[i] = row(currentToken);
        [deps,i,edges] deps[i] = edges();
        [peek,currentToken] var k = peek(currentToken,"$string");
        [k] if (k=="if" || k=="while") {
            [action,i,take] action[i] = take(0);
            [need] need("(");
            [rhs,i,expr] rhs[i] = expr();
            [need] need(")");
            [safe,k] if (safe && k=="while") { [readProof,i] readProof(i); }
            [yes,i,procBlock,depth,safe] yes[i] = procBlock(depth+1,safe);
            [k,take] if (k=="if" && take("else")) { [no,i,procBlock,depth,safe] no[i] = procBlock(depth+1,safe); }
        } else {
            [take] if (take("var")) {
                [action,i] action[i] = "var";
                [varLine,i,row,currentToken] varLine[i] = row(currentToken);
                [variable,i,readWord] variable[i] = readWord(1);
                [safe] if (safe) { [readRange,i] readRange(i); }
                [need] need("=");
                [rhs,i,expr] rhs[i] = expr();
            } else {
                [k,safe,tokenKind,tokens,nextToken,cursor,currentToken] var transfer = (safe ? k=="seal" || k=="release" : k=="stream") && tokenKind(tokens[nextToken(cursor,currentToken)])==1;
                [safe,k,tokenText,tokens,nextToken,cursor,currentToken] var proofStep = safe && k=="assert" && tokenText(tokens[nextToken(cursor,currentToken)])!="=" && tokenText(tokens[nextToken(cursor,currentToken)])!="[";
                [transfer,k,proofStep] if (transfer || k=="return" || proofStep) {
                    [action,i,take] action[i] = take(0);
                    [rhs,i,expr] rhs[i] = expr();
                } else {
                    [expr] var v = expr();
                    [take] if (take("=")) {
                        [op,v] if (op[v]!="id" && op[v]!="at") { [error] error("assignment"); }
                        [action,i] action[i] = "set";
                        [lhs,i,v] lhs[i] = v;
                        [rhs,i,expr] rhs[i] = expr();
                    } else {
                        [op,v] if (op[v]!="call") { [error] error("statement"); }
                        [action,i] action[i] = "do";
                        [rhs,i,v] rhs[i] = v;
                    }
                }
            }
            [need] need(";");
        }
    }
    [start] return start;
}
unverified proc readProcs() uses [issue,local,nameSlots,readBuffer,peek,take,readWord,builtin,len,builtinNames,error,row,need,readDeclaration,fnName,arity,argLine,addLocal,uses,edges,body,procBlock,currentToken] {
    [peek,currentToken] while (peek(currentToken,"$string")) {
        [take] if (take("buffer")) {
            [readBuffer] readBuffer();
            [need] need(";");
        } else {
            [need] need("unverified");
            [need] need("proc");
            [readDeclaration] var f = readDeclaration(0);
            [builtin,len,builtinNames,fnName,f] if (builtin(fnName[f],len(fnName[f]),builtinNames)>=0) { [error] error("reserved"); }
            [need] need("(");
            [take] if (!take(")")) {
                [] var more = 1;
                [more] while (more) {
                    [arity,f] if (arity[f]>=8) { [error] error("arity"); }
                    [row,currentToken] var at = row(currentToken);
                    [argLine,f,arity,at] argLine[f*8+arity[f]] = at;
                    [readWord] var key = readWord(1);
                    [arity,f,addLocal,local,key,nameSlots] var added = addLocal(local[f*64,64],arity[f],key,nameSlots[key/2,1]);
                    [arity,f,added] arity[f] = added;
                    [arity,f] if (!arity[f]) { [issue,at,key] issue(at,"duplicate",key); }
                    [take] more = take(",");
                }
                [need] need(")");
            }
            [need] need("uses");
            [uses,f,edges] uses[f] = edges();
            [body,f,procBlock] body[f] = procBlock(0,0);
        }
    }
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
unverified proc bindBuffers(e,f,d,s) uses [parameterRow,writeCount,writeRoot,rhs,count,extent,child,val,op,bufIndex,issue,loc,viewStarts,size,requireEdge,uses,target,mergeUse,edgeMode,updateCount,planGuards,loanTerms,loanShift,literalOffset] {
    [] var j = 0;
    // The raw caller can skip a proof, but must keep a write visible.
    [writeCount,s,writeRoot,rhs,e] if (writeCount[s] && (!writeRoot[0] || rhs[writeRoot[0]]!=e)) {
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
            [sliced,val,child,a] var window = sliced ? val[child[a*8+1]] : 0;
            [viewStarts,size,b,window,width] if (!viewStarts(size[b],window,width)) { [issue,loc,a,name] issue(loc[a],"array-length",name); }
            [sliced,writeCount,s] if (sliced && writeCount[s]) {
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
            [requireEdge,d,name,loc,a] requireEdge(d,name,loc[a],1,0);
            [requireEdge,uses,f,name,loc,a] var idx = requireEdge(uses[f],name,loc[a],1,1);
            [target,a,b] target[a] = b;
            [edgeMode,idx,mergeUse,updateCount,p] edgeMode[idx] = mergeUse(edgeMode[idx],updateCount[p] ? 3 : 1);
        }
        [j] j = j+1;
    }
    [writeCount,s] if (writeCount[s]) { [planGuards,e,f,s] planGuards(e,f,s); }
    [] return 0;
}
// Count temporary slots in the existing binding walk. Eager calls and
// binary operators save earlier operands. Lazy branches reuse the same slots.
buffer scratch[1025];
buffer literalCount[1025];
// Only string producers used by stream statements need a direct writer.
buffer streamed[1025];
unverified proc checkProcExpr(e,f,n,d,writing) uses [local,nameSlots,bindBuffers,advanceTemp,pureCount,spec,viewCells,mergeUse,edgeMode,op,val,requireEdge,loc,slot,localIndex,uses,target,bufIndex,issue,fnIndex,builtin,len,builtinNames,arity,count,checkProcExpr,child,peak,tempUse,literalSlot,literalCount] {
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
        [requireEdge,d,name,loc,e] requireEdge(d,name,loc[e],1,0);
        [k] if (k=="id") {
            [slot,e,localIndex,local,f,n,name,nameSlots] slot[e] = localIndex(local[f*64,64],n,name,nameSlots[name/2]);
            [slot,e] if (slot[e]<0) { [issue,loc,e,name] issue(loc[e],"unknown-value",name); }
        } else {
            [requireEdge,uses,f,name,loc,e] var idx = requireEdge(uses[f],name,loc[e],1,1);
            [k] if (k=="at") {
                [target,e,bufIndex,name] target[e] = bufIndex[name];
                [target,e] if (!target[e]) { [issue,loc,e,name] issue(loc[e],"unknown-buffer",name); }
                [edgeMode,idx,mergeUse,writing] edgeMode[idx] = mergeUse(edgeMode[idx],writing ? 2 : 1);
            } else {
                [fnIndex,name] var g = fnIndex[name];
                [builtin,len,builtinNames,name] var a = builtin(name,len(name),builtinNames);
                [g] if (g) { [arity,g] a = arity[g]; }
                [a] if (a<0) { [issue,loc,e,name] issue(loc[e],"unknown-function",name); }
                [a,count,e] if (a!=count[e]) { [issue,loc,e,name] issue(loc[e],"arity",name); }
                [target,e,g] target[e] = g;
                [g,pureCount,viewCells,spec] if (g && g<=pureCount[0] && viewCells[spec[g]]) { [bindBuffers,e,f,d,spec,g] bindBuffers(e,f,d,spec[g]); }
            }
        }
    }
    [k,count,e] var save = k=="call" || (count[e]==2 && k!="&&" && k!="||");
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
unverified proc checkBlock(f,i,n) uses [requireEdge,uses,count,child,pureCount,exempt,multiResult,spec,outUnit,streamed,streamTarget,local,nameSlots,varLine,writeRoot,issue,stLine,fnName,action,lhs,op,slot,localIndex,val,loc,checkProcExpr,deps,rhs,exact,globalName,len,builtinNames,bufIndex,fnIndex,variable,addLocal,checkBlock,yes,no,after,scratch,peak,tempUse] {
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
                [checkProcExpr,l,f,n,deps,i] var indexWords = checkProcExpr(l,f,n,deps[i],1);
                [scratch,f,peak,indexWords] scratch[f] = peak(scratch[f],0,indexWords);
                // Keep the destination index alive while evaluating the RHS.
                [] held = 1;
            }
        }
        [k,op,l] if (k=="var" || k=="return" || k=="do" || (k=="set" && op[l]=="id")) { [writeRoot,i] writeRoot[0] = i; }
        // Keep both calls in the graph. The outer put has no temporary
        // string handle. Bind the producer in the ordinary argument walk.
        [rhs,i] var root = rhs[i];
        [k] if (k=="stream") {
            [op,root,val,count,child] if (op[root]!="call" || val[root]!="put" || count[root]!=1 || op[child[root*8]]!="call") {
                [issue,stLine,i] issue(stLine[i],"stream-output","expected put(call)");
            }
            [requireEdge,deps,i,loc,root] requireEdge(deps[i],"put",loc[root],1,0);
            [requireEdge,uses,f,loc,root] requireEdge(uses[f],"put",loc[root],1,1);
            [child,root] root = child[root*8];
            [fnIndex,val,root] var g = fnIndex[val[root]];
            [streamTarget,g,pureCount,exempt,multiResult,spec,outUnit] if (!streamTarget(g,pureCount[0],exempt[g],multiResult[spec[g]],outUnit[spec[g]]=="$string")) {
                [issue,loc,root,val] issue(loc[root],"stream-result",val[root]);
            }
            [streamed,g] streamed[g] = 1;
            [slot,root] slot[root] = 1;
        }
        [checkProcExpr,root,f,n,deps,i] var words = checkProcExpr(root,f,n,deps[i],0);
        [writeRoot] writeRoot[0] = 0;
        [tempUse,peak,scratch,f,held,words] var required = tempUse(peak(scratch[f],held,words),held);
        [required] if (required<0) { [issue,stLine,i] issue(stLine[i],"limit","temporary slots"); }
        [scratch,f,required] scratch[f] = required;
        [exact,deps,i,stLine] exact(deps[i],stLine[i]);
        [k] if (k=="var") {
            [globalName,variable,i,len,builtinNames,bufIndex,fnIndex] if (globalName(variable[i],len(variable[i]),builtinNames,bufIndex[variable[i],1],fnIndex[variable[i],1])) { [issue,varLine,i,variable] issue(varLine[i],"reserved",variable[i]); }
            [n] if (n>=64) { [issue,varLine,i,variable] issue(varLine[i],"limit",variable[i]); }
            [addLocal,local,f,n,variable,i,nameSlots] n = addLocal(local[f*64,64],n,variable[i],nameSlots[variable[i]/2,1]);
            [n] if (!n) { [issue,varLine,i,variable] issue(varLine[i],"duplicate",variable[i]); }
        }
        [k] if (k=="if" || k=="while") {
            [checkBlock,f,yes,i,n] var left = checkBlock(f,yes[i],n);
            [checkBlock,f,no,i,n] var right = checkBlock(f,no[i],n);
            [left,right] exits = left && right;
        }
        [k] if (k=="return") { [] exits = 1; }
        [after,i] i = after[i];
    }
    [exits] return exits;
}
buffer pureCount[1];
unverified proc checkProcs() uses [indexLocal,nameSlots,argLine,nodeIdLine,spec,currentFn,checkFlowNames,pureCount,bufIndex,fnName,builtin,len,builtinNames,issue,fnLine,nf,arity,local,globalName,fnIndex,nodeCount,checkBlock,body,exact,uses] {
    [] var f = 1;
    [f,pureCount] while (f<=pureCount[0]) {
        [currentFn,f] currentFn[0] = f;
        [bufIndex,fnName,f,builtin,len,builtinNames] if (bufIndex[fnName[f]] || builtin(fnName[f],len(fnName[f]),builtinNames)>=0) { [issue,fnLine,f,fnName] issue(fnLine[f],"reserved",fnName[f]); }
        [body,f] if (body[f]) { [checkFlowNames,body,f] checkFlowNames(body[f]); }
        [] var k = 0;
        [k,arity,f,nodeCount] while (k<arity[f]+nodeCount[f]-1) {
            [local,f,k] var symbol = local[f*64+k];
            [globalName,symbol,len,builtinNames,bufIndex,fnIndex] if (globalName(symbol,len(symbol),builtinNames,bufIndex[symbol,1],fnIndex[symbol,1])) { [issue,k,arity,f,argLine,spec,nodeIdLine,symbol] issue(k<arity[f] ? argLine[spec[f]*8+k] : nodeIdLine[f*32+k-arity[f]],"reserved",symbol); }
            [k] k = k+1;
        }
        [f] f = f+1;
    }
    [f,nf] while (f<=nf[0]) {
        [currentFn,f] currentFn[0] = f;
        [bufIndex,fnName,f] if (bufIndex[fnName[f]]) { [issue,fnLine,f,fnName] issue(fnLine[f],"duplicate",fnName[f]); }
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [local,f,j] var key = local[f*64+j];
            [globalName,key,len,builtinNames,bufIndex,fnIndex] if (globalName(key,len(key),builtinNames,bufIndex[key,1],fnIndex[key,1])) { [issue,argLine,f,j,key] issue(argLine[f*8+j],"reserved",key); }
            [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
            [j] j = j+1;
        }
        [checkBlock,f,body,arity] if (!checkBlock(f,body[f],arity[f])) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        [exact,uses,f,fnLine] exact(uses[f],fnLine[f]);
        [f] f = f+1;
    }
    [currentFn] currentFn[0] = 0;
    [] return 0;
}

buffer capacity[1];

// C11 translates trigraphs before string processing. Fixed-width octal
// escapes preserve question marks, controls and non-ASCII bytes exactly.
unverified proc emitBytes(text) uses [put,len,byte,literalDigit,num,part] {
    [put] put("\"");
    [] var i = 0;
    [] var start = 0;
    [len,text] var sizeInBytes = len(text);
    [i,sizeInBytes] while (i<sizeInBytes) {
        [byte,text,i] var c = byte(text,i);
        [literalDigit,c] var first = literalDigit(c,0);
        [first] if (first>=0) {
            [start,i] if (start<i) { [put,part,text,start,i] put(part(text,start,i-start)); }
            [put] put("\\"); [num,first] num(first);
            [num,literalDigit,c] num(literalDigit(c,1)); [num,literalDigit,c] num(literalDigit(c,2));
            [i] start = i+1;
        }
        [i] i = i+1;
    }
    // A plain literal already owns the complete span.
    [start,i] if (start<i) { [put,start,part,text,i] put(start ? part(text,start,i-start) : text); }
    [put] return put("\"");
}

unverified proc emitGuards(e,t,mask) uses [child,put,emitBefore,capacity,val,advanceTemp,op,target] {
    [] var j = 0;
    [t] var right = t;
    [mask] while (mask) {
        [child,e,j] var b = child[e*8+j];
        [] var i = 0;
        [t] var left = t;
        [i,j] while (i<j) {
            [child,e,i] var a = child[e*8+i];
            [mask] if (mask%2) {
                [put] put("((");
                [put,emitBefore,capacity,left,val,child,a,right] stream put(emitBefore("0123456789",capacity[0],left,val[child[a*8+1]],right));
                [put] put("||");
                [put,emitBefore,capacity,right,val,child,b,left] stream put(emitBefore("0123456789",capacity[0],right,val[child[b*8+1]],left));
                [put] put(")?0:cl_stop(\"update-alias\")),");
            }
            [mask] mask = mask/2;
            [advanceTemp,left,op,target,a] left = advanceTemp(left,op[a]=="id",target[a]);
            [i] i = i+1;
        }
        [advanceTemp,right,op,target,b] right = advanceTemp(right,op[b]=="id",target[b]);
        [j] j = j+1;
    }
    [] return 0;
}
// Lower side effects left-to-right. Only short-circuit operators and
// conditionals use C evaluation order directly.
unverified proc procExpr(e,t) uses [len,byte,advanceTemp,target,count,op,child,put,showNumber,val,cname,emitBytes,procExpr,tmp,capacity,mathOp,num,writeSite,guardPairs,emitGuards,slot] {
    [op,e] var k = op[e];
    [child,e] var x = child[e*8];
    [child,e] var y = child[e*8+1];
    [k] if (k=="num") { [put] put("("); [showNumber,val,e] showNumber(val[e],2); [put] return put(")"); }
    [k] if (k=="id") { [put,cname,val,e] stream put(cname("v_",val[e])); [] return 0; }
    [k] if (k=="text") {
        [val,e] if (!val[e]) { [put] return put("(0LL)"); }
        [put] put("cl_literal(&l["); [num,slot,e] num(slot[e]); [put] put("],");
        [emitBytes,val,e] emitBytes(val[e]); [put] return put(")");
    }
    [k] if (k=="at") {
        [put,cname,val,e] stream put(cname("AT(b_",val[e])); [put] put(","); [procExpr,x,t] procExpr(x,t); [put] return put(")");
    }
    [k] if (k=="slice") {
        // Save a checked offset in argument order. sizeof binds the current
        // backing length even when this C body was reused from the cache.
        [put] put("cl_index("); [procExpr,x,t] procExpr(x,t);
        [put,cname,val,e] stream put(cname(",sizeof(b_",val[e])); [put,cname,val,e] stream put(cname(")/sizeof(b_",val[e]));
        [put] put("[0])-"); [num,val,y] num(val[y]); [put] return put("+1)");
    }
    [k] if (k=="call") {
        [put] put("(");
        [] var j = 0;
        [t] var next = t;
        [j,count,e] while (j<count[e]) {
            [child,e,j] var argNode = child[e*8+j];
            [advanceTemp,next,op,target,argNode] var end = advanceTemp(next,op[argNode]=="id",target[argNode]);
            [end,next] if (end!=next) {
                [put,tmp,next,capacity] stream put(tmp("0123456789",next,capacity[0])); [put] put("=");
                [procExpr,argNode,next] procExpr(argNode,next); [put] put(",");
                [end] next = end;
            }
            [j] j = j+1;
        }
        [guardPairs,writeSite,e] var mask = guardPairs[writeSite[e]];
        [mask] if (mask) { [emitGuards,e,t,mask] emitGuards(e,t,mask); }
        [put,cname,slot,e,val] stream put(cname(slot[e] ? "w_" : "z_",val[e])); [put] put("(");
        [] j = 0;
        [t] next = t;
        [j,count,e] while (j<count[e]) {
            [j] if (j) { [put] put(","); }
            [child,e,j] var a = child[e*8+j];
            [advanceTemp,next,op,target,a] var end = advanceTemp(next,op[a]=="id",target[a]);
            [end,next] if (end==next) { [put,cname,val,a] stream put(cname("b_",val[a])); }
            else {
                [op,a] if (op[a]=="slice") { [put,cname,val,a] stream put(cname("b_",val[a])); [put] put("+"); }
                [put,tmp,next,capacity] stream put(tmp("0123456789",next,capacity[0])); [end] next = end;
            }
            [j] j = j+1;
        }
        [put] return put("))");
    }
    [k] if (k=="neg" || k=="!") {
        [k] if (k=="neg") { [put] put("cl_sub(0,"); } else { [put] put("(!"); }
        [procExpr,x,t] procExpr(x,t);
        [put] return put(")");
    }
    [put] put("(");
    [k] if (k=="&&" || k=="||" || k=="?:") {
        [procExpr,x,t] procExpr(x,t);
        [k] if (k=="?:") { [put] put("?"); } else { [put,k] put(k); }
        [procExpr,y,t] procExpr(y,t);
        [k] if (k=="?:") { [put] put(":"); [procExpr,child,e,t] procExpr(child[e*8+2],t); }
    } else {
        [put,tmp,t,capacity] stream put(tmp("0123456789",t,capacity[0])); [put] put("=");
        [procExpr,x,t] procExpr(x,t); [put] put(",");
        [advanceTemp,t] var right = advanceTemp(t,0,0);
        [put,tmp,right,capacity] stream put(tmp("0123456789",right,capacity[0])); [put] put("=");
        [procExpr,y,right] procExpr(y,right); [put] put(",");
        [mathOp,len,byte,k] var m = mathOp(len(k),byte(k,0),"cl_add","cl_sub","cl_mul","cl_div","cl_mod");
        [m] if (m) {
            [put,m] put(m); [put] put("(");
            [put,tmp,t,capacity] stream put(tmp("0123456789",t,capacity[0])); [put] put(",");
            [put,tmp,right,capacity] stream put(tmp("0123456789",right,capacity[0])); [put] put(")");
        } else {
            [put,tmp,t,capacity] stream put(tmp("0123456789",t,capacity[0])); [put,k] put(k);
            [put,tmp,right,capacity] stream put(tmp("0123456789",right,capacity[0]));
        }
    }
    [put] return put(")");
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
unverified proc signature(f) uses [cname,fnName,put,arity,local] {
    [put,cname,fnName,f] stream put(cname("static V z_",fnName[f])); [put] put("(");
    [arity,f] if (!arity[f]) { [put] put("void"); }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [j] if (j) { [put] put(","); }
        [put,cname,local,f,j] stream put(cname("V v_",local[f*64+j]));
        [j] j = j+1;
    }
    [put] return put(")");
}
unverified proc emitProcs(entry) uses [streamed,ownedText,emitJoin,emitSpan,strings,arity,error,put,nb,cname,bufName,num,size,pureCount,schedule,emitUnit,boundary,nf,signature,fnName] {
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
        [boundary,g] boundary(g,0);
        [streamed,g] if (streamed[g]) { [boundary,g] boundary(g,1); }
        [i] i = i+1;
    }
    [pureCount] i = pureCount[0]+1;
    [i,nf] while (i<=nf[0]) { [signature,i] signature(i); [put] put(";\n"); [i] i = i+1; }
    [pureCount] i = pureCount[0]+1;
    [i,nf] while (i<=nf[0]) {
        [emitUnit,i] emitUnit(i);
        [i] i = i+1;
    }
    [put] put("int main(int n,char **a){cl_ac=n;cl_av=a;V r=");
    [put,cname,fnName,entry] stream put(cname("z_",fnName[entry]));
    [put] return put("();return fflush(stdout)||ferror(stdout)?2:(int)r;}\n");
}

// Recheck a contract's inputs when entering from unverified code.
unverified proc boundary(f,direct) uses [parameterRow,paramUnit,outUnit,rangeGuard,extent,updateCount,spec,cname,fnName,put,arity,num,lower,upper,pre,showExpr,showNumber] {
    [spec,f] var s = spec[f];
    [put,cname,direct,fnName,f] stream put(cname(direct ? "static V w_" : "static V z_",fnName[f])); [put] put("(");
    [] var j = 0;
    [arity,f] if (!arity[f]) { [put] put("void"); }
    [j,arity,f] while (j<arity[f]) {
        [j] if (j) { [put] put(","); }
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var width = extent[parameterRow(p)];
        [width,updateCount,p] if (width && !updateCount[p]) { [put] put("const "); }
        [put,paramUnit,p] put(paramUnit[p]=="$string" ? "V t" : "V v"); [num,j] num(j);
        [width] if (width) { [put] put("["); [num,width] num(width); [put] put("]"); }
        [j] j = j+1;
    }
    [put] put("){\n");
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [paramUnit,p] if (paramUnit[p]=="$string") {
            [put] put("const char *v"); [num,j] num(j); [put] put("=cl_ptr(t"); [num,j] num(j);
            [put] put(");if(strlen(v"); [num,j] num(j); [put] put(")>4096) cl_stop(\"string-length\");\n");
        } else { [rangeGuard,lower,upper,p] if (rangeGuard(lower[p],upper[p])) {
            [parameterRow,extent,p] var width = extent[parameterRow(p)];
            [width] if (width) { [put] put("for(int j=0;j<"); [num,width] num(width); [put] put(";++j) "); }
            [put] put("if(v"); [num,j] num(j); [width] if (width) { [put] put("[j]"); }
            [put] put("<"); [showNumber,lower,p] showNumber(lower[p],2); [put] put("||v"); [num,j] num(j);
            [width] if (width) { [put] put("[j]"); }
            [put] put(">"); [showNumber,upper,p] showNumber(upper[p],2); [put] put(") cl_stop(\"argument-range\");\n");
        } }
        [j] j = j+1;
    }
    [pre,s] if (pre[s]) { [put] put("if(!("); [showExpr,pre,s] showExpr(pre[s],2); [put] put(")) cl_stop(\"precondition\");\n"); }
    [put,direct,outUnit,s] put(direct ? "struct cl_string out=f_" : outUnit[s]=="$string" ? "return cl_s(f_" : "return f_"); [put,fnName,f] put(fnName[f]); [put] put("(");
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [j] if (j) { [put] put(","); }
        [put] put("v"); [num,j] num(j);
        [j] j = j+1;
    }
    [put,direct,outUnit,s] return put(direct ? ");return cl_write(out.data,strlen(out.data));}\n" : outUnit[s]=="$string" ? ").data);}\n" : ");}\n");
}

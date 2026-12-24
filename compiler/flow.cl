// Contracted procedures have only local mutable state. Each local array
// belongs to its declaration, cannot escape and has no aliases.
buffer varLo[12296];
buffer varHi[12296];
// extent is the static allocation bound. A named length is an immutable
// parameter whose actual value is the access bound at every read/write.
buffer extent[12296];
buffer lengthName[12296];
buffer lengthSlot[12296];
buffer typed[8192];
buffer varSlot[8192];
// Temporary descriptors for the current lexical scope only.
buffer declSlot[64];
buffer memOffset[8192];
buffer cellsUsed[513];
buffer invDeps[8192];
buffer invExpr[8192];
buffer rankDeps[8192];
buffer rankExpr[8192];
buffer scopeAt[8192];
buffer flowScope[1];

unverified proc readRange(i) uses [dimension,tokenKind,tokens,cursor,lengthName,readUnit,indexUnit,varUnit,ident,typed,wire,take,need,natural,extent,error,varLo,varHi,integer] {
    [wire] var json = wire[0];
    [json,take] if (json || take("[")) {
        [json] if (json) { [need] need("["); }
        [tokenKind,tokens,cursor,json] if (tokenKind(tokens[cursor[0]])==(json ? 3 : 1)) { [lengthName,i,ident] lengthName[i] = ident(); }
        else {
            [extent,i,natural] extent[i] = natural();
            [extent,i,json] if (extent[i]>1024 || (!json && !extent[i])) { [error] error("array-size"); }
        }
        [json] if (!json) { [indexUnit,i,readUnit] indexUnit[i] = readUnit(); }
        [need,json] need(json ? "," : "]");
    }
    [json,take] if (json || take(":")) {
        [typed,i] typed[i] = 1;
        [varLo,i,integer] varLo[i] = integer();
        [need,json] need(json ? "," : "..");
        [varHi,i,integer] varHi[i] = integer();
        [varLo,i,varHi] if (varLo[i]>varHi[i]) { [error] error("range"); }
        [json] if (json) {
            [take] if (take(",")) {
                [take] if (!take("null")) { [varUnit,i,dimension] varUnit[i] = dimension(); }
                [indexUnit,i,readUnit] indexUnit[i] = readUnit();
                [indexUnit,i,extent,lengthName] if (indexUnit[i] && !extent[i] && !lengthName[i]) { [error] error("index-unit"); }
            }
            [need] need("]"); [need] need(",");
        } else { [varUnit,i,readUnit] varUnit[i] = readUnit(); }
    }
    [] return 0;
}
buffer invLine[8192];
buffer rankLine[8192];
unverified proc readProof(i) uses [invLine,rankLine,row,wire,need,take,error,invDeps,edges,invExpr,graphExpr,expr,rankDeps,rankExpr] {
    [wire] var json = wire[0];
    [invLine,i,row] invLine[i] = row();
    [json] if (json) { [need] need("["); }
    else { [take] if (!take("invariant")) { [error] error("loop-invariant"); } }
    [invDeps,i,edges] invDeps[i] = edges();
    [json] if (json) { [need] need(","); }
    [invExpr,i,json,graphExpr,expr] invExpr[i] = json ? graphExpr(1) : expr();
    [need,json] need(json ? "," : ";");
    [rankLine,i,row] rankLine[i] = row();
    [json,take] if (!json && !take("decreases")) { [error] error("loop-decreases"); }
    [rankDeps,i,edges] rankDeps[i] = edges();
    [json] if (json) { [need] need(","); }
    [rankExpr,i,json,graphExpr,expr] rankExpr[i] = json ? graphExpr(1) : expr();
    [json] if (json) { [need] need("]"); }
    [need,json] return need(json ? "," : ";");
}
unverified proc showRange(i,json) uses [lengthName,quote,varUnit,indexUnit,showUnit,typed,extent,put,num,showNumber,varLo,varHi] {
    [typed,i] if (!typed[i]) { [] return 0; }
    [json,extent,i] if (json || extent[i]) {
        [put] put("[");
        [lengthName,i] if (lengthName[i]) {
            [json] if (json) { [quote,lengthName,i] quote(lengthName[i]); }
            else { [put,lengthName,i] put(lengthName[i]); }
        } else { [num,extent,i] num(extent[i]); }
        [json] if (!json) { [showUnit,indexUnit,i] showUnit(indexUnit[i],0); }
        [put,json] put(json ? "," : "]");
    }
    [json] if (!json) { [put] put(": "); }
    [showNumber,varLo,i,json] showNumber(varLo[i],json); [put,json] put(json ? "," : ".."); [showNumber,varHi,i,json] showNumber(varHi[i],json);
    [showUnit,varUnit,i,json] showUnit(varUnit[i],json);
    [json] if (json) {
        [indexUnit,i,varUnit] if (indexUnit[i] && !varUnit[i]) { [put] put(",null"); }
        [showUnit,indexUnit,i] showUnit(indexUnit[i],1);
        [put] put("],");
    }
    [] return 0;
}
unverified proc showProof(i,json) uses [invExpr,put,showEdges,invDeps,showExpr,rankDeps,rankExpr] {
    [invExpr,i] if (!invExpr[i]) { [] return 0; }
    [put,json] put(json ? "[" : "invariant ");
    [showEdges,invDeps,i,json] showEdges(invDeps[i],json);
    [put,json] put(json ? "," : " "); [showExpr,invExpr,i,json] showExpr(invExpr[i],json);
    [put,json] put(json ? "," : "; decreases ");
    [showEdges,rankDeps,i,json] showEdges(rankDeps[i],json);
    [put,json] put(json ? "," : " "); [showExpr,rankExpr,i,json] showExpr(rankExpr[i],json);
    [put,json] return put(json ? "]," : "; ");
}

unverified proc checkFlowNames(i) uses [variable,globalName,issue,varLine,yes,no,checkFlowNames,after] {
    [i] while (i) {
        [variable,i,globalName] if (variable[i] && globalName(variable[i])) { [issue,varLine,i,variable] issue(varLine[i],"reserved",variable[i]); }
        [yes,i] if (yes[i]) { [checkFlowNames,yes,i] checkFlowNames(yes[i]); }
        [no,i] if (no[i]) { [checkFlowNames,no,i] checkFlowNames(no[i]); }
        [after,i] i = after[i];
    }
    [] return 0;
}
// Negative links skip proof annotations. A live statement's link is its
// fall-through continuation, including exits from nested blocks.
buffer statementAfter[8192];
unverified proc bindFlow(f,i,n,depth,used,tail) uses [planFlow,statementAfter,executable,local,nameSlots,varLine,requireWrite,writeRoot,loopDepth,wide,spec,typed,varLo,varHi,lengthName,bindLength,reserveCells,accessState,transition,bindBranches,max,issue,stLine,fnName,action,flowScope,lhs,op,slot,localIndex,val,target,declSlot,extent,bind,deps,rhs,exact,variable,fnIndex,addLocal,varSlot,memOffset,cellsUsed,scopeAt,invExpr,invDeps,rankExpr,rankDeps,after] {
    [] var exits = 0;
    [i] while (i) {
        [stLine,i] var at = stLine[i];
        [exits] if (exits) { [issue,at,fnName,f] issue(at,"dead-node",fnName[f]); }
        [action,i] var k = action[i];
        [k] if (k=="do") { [issue,at] issue(at,"unused-result","call"); }
        [flowScope,n] flowScope[0] = n;
        [lhs,i] var l = lhs[i];
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [slot,l,localIndex,local,f,n,val,nameSlots] slot[l] = localIndex(local[f*64,64],n,val[l],nameSlots[val[l]/2]);
                [slot,l] if (slot[l]<0) { [issue,at,val,l] issue(at,"unknown-value",val[l]); }
                [target,l,declSlot,slot] target[l] = declSlot[slot[l]];
                [target,l,extent] if (!target[l] || extent[target[l]]) { [issue,at,val,l] issue(at,"immutable",val[l]); }
            } else {
                [bind,l,f,deps,i] bind(l,f,-1-deps[i]);
                [requireWrite,l] requireWrite(l);
            }
        }
        [lengthName,i] if (lengthName[i]) { [bindLength,f,i] bindLength(f,i); }
        [k] var branch = k=="if" || k=="while";
        [k] if (k=="seal" || k=="release") { [transition,f,i,n] transition(f,i,n); }
        else {
            [k,extent,i,l,op] if (k=="return" || (k=="var" && !extent[i]) || (k=="set" && op[l]=="id")) { [writeRoot,i] writeRoot[0] = i; }
            [bind,rhs,i,f,deps,branch,k] if (bind(rhs[i],f,-1-deps[i])!=(branch || k=="assert")) { [issue,at,k] issue(at,"type",k); }
            [writeRoot] writeRoot[0] = 0;
        }
        [exact,deps,i,at] exact(deps[i],at);
        [k] if (k=="var") {
            [wide,spec,f] var big = wide[spec[f]];
            [typed,i] if (!typed[i]) {
                [typed,i] typed[i] = 1;
                [varLo,i,big] varLo[i] = big ? -9223372036854775808 : -2147483648;
                [varHi,i,big] varHi[i] = big ? 9223372036854775807 : 2147483647;
            }
            [big,varLo,i,varHi] if (!big && (varLo[i] < -2147483648 || varHi[i]>2147483647)) { [issue,at] issue(at,"range","i32"); }
            [variable,i] var name = variable[i];
            [name,fnIndex] if (name=="result" || fnIndex[name]) { [issue,varLine,i,name] issue(varLine[i],"reserved",name); }
            [varSlot,i,n] varSlot[i] = n;
            [n] if (n>=64) { [issue,varLine,i,name] issue(varLine[i],"limit",name); }
            [addLocal,local,f,n,name,nameSlots] n = addLocal(local[f*64,64],n,name,nameSlots[name/2,1]);
            [n] if (!n) { [issue,varLine,i,name] issue(varLine[i],"duplicate",name); }
            [declSlot,n,i] declSlot[n-1] = i;
            [accessState,n,extent,i] accessState[n-1] = extent[i] ? 1 : 0;
            [extent,i] if (extent[i]) {
                [op,rhs,i,val] if (op[rhs[i]]!="num" || val[rhs[i]]!=0) { [issue,at,name] issue(at,"zero-initializer",name); }
                [memOffset,i,used] memOffset[i] = used;
                [reserveCells,used,extent,i] used = reserveCells(used,extent[i]);
                [used] if (used<0) { [issue,at,name] issue(at,"array-size",name); }
                [cellsUsed,f,max,used] cellsUsed[f] = max(cellsUsed[f],used);
            }
        }
        [k] if (k=="while") {
            [scopeAt,i,n] scopeAt[i] = n;
            [bind,invExpr,i,f,invDeps] if (!bind(invExpr[i],f,-1-invDeps[i])) { [issue,at] issue(at,"type","invariant"); }
            [exact,invDeps,i,at] exact(invDeps[i],at);
            [bind,rankExpr,i,f,rankDeps] if (bind(rankExpr[i],f,-1-rankDeps[i])) { [issue,at] issue(at,"type","decreases"); }
            [exact,rankDeps,i,at] exact(rankDeps[i],at);
        }
        [planFlow,statementAfter,i,executable,after,tail,k] var resume = planFlow(statementAfter[i,1],i,
            executable(after[i],statementAfter[after[i]]),tail,k=="while");
        [branch] if (branch) {
            [k] if (k=="while") { [loopDepth] loopDepth[0] = loopDepth[0]+1; }
            [bindBranches,f,i,n,depth,used,resume] exits = bindBranches(f,i,n,depth,used,resume);
            [k] if (k=="while") { [loopDepth] loopDepth[0] = loopDepth[0]-1; }
        }
        [k] if (k=="return") { [] exits = 1; }
        [after,i] i = after[i];
    }
    [exits] return exits;
}

// A path executes each static assignment at most once. Store its proof row
// and link it to earlier writes to the same declaration. Skip disjoint writes,
// stop at a possible alias, and never assume an initial value after havoc.
buffer lastStore[12296];
buffer priorStore[131057];
buffer storeKey[131057];
buffer storeValue[131057];
buffer axes[1];
buffer havocTag[8192];
buffer epoch[1];

unverified proc bindLength(f,i) uses [local,nameSlots,lengthName,stLine,requireEdge,deps,localIndex,arity,lengthSlot,spec,lower,upper,issue,extent,paramUnit,indexUnit] {
    [lengthName,i] var name = lengthName[i];
    [stLine,i] var at = stLine[i];
    [requireEdge,deps,i,name,at] requireEdge(deps[i],name,at,1,0);
    [lengthSlot,i,localIndex,local,f,arity,name,nameSlots] lengthSlot[i] = localIndex(local[f*64,64],arity[f],name,nameSlots[name/2]);
    [lengthSlot,i] if (lengthSlot[i]<0) { [issue,at,name] issue(at,"unknown-value",name); }
    [spec,f,lengthSlot,i] var p = spec[f]*8+lengthSlot[i];
    [extent,p] if (extent[8192+p]) { [issue,at,name] issue(at,"array-length",name); }
    [lower,p,upper] if (lower[p]<0 || upper[p]<1 || upper[p]>1024) { [issue,at,name] issue(at,"array-size",name); }
    [paramUnit,p,indexUnit,i] if (paramUnit[p] && paramUnit[p]!=indexUnit[i]) { [issue,at,name] issue(at,"index-unit",name); }
    [extent,i,upper,p] extent[i] = upper[p];
    [] return 0;
}
unverified proc proveIndex(e,x) uses [inRange,extent,target,issue,loc,val,lengthName,lengthSlot,env,compareValues] {
    [target,e] var d = target[e];
    [inRange,x,extent,d] if (!inRange(x,0,extent[d]-1)) { [issue,loc,e,val] issue(loc[e],"index-range",val[e]); }
    [lengthName,d] if (lengthName[d]) {
        [compareValues,x,env,lengthSlot,d,loc,e] if (!compareValues(x,env[lengthSlot[d]],1,loc[e],0)) { [issue,loc,e,val] issue(loc[e],"index-range",val[e]); }
    }
    [x] return x;
}
unverified proc readCell(e,x,frame) uses [savedValue,shiftIndex,slot,collecting,axes,entryAxis,axisRow,axisSource,axisKey,readCount,lo,hi,proveIndex,symbolicView,storedCell,lastStore,loc] {
    [proveIndex,e,x] proveIndex(e,x);
    [symbolicView,e,frame] var d = symbolicView(e,frame);
    [frame] if (frame) { [shiftIndex,frame,slot,e,x,loc] x = shiftIndex(frame+slot[e],x,loc[e]); }
    [axes] var axis = axes[0];
    [readCount] var prior = readCount[0];
    [storedCell,d,x,lastStore,loc,e] var v = storedCell(d,x,lastStore[d],loc[e],0);
    [collecting,axis,prior,readCount,lo,v,hi] if (collecting[0] && axis<16 && prior<readCount[0] && lo[v]!=hi[v]) {
        [entryAxis,axisRow,axisSource,axisKey,axis,v,e,x] var nextAxis = entryAxis(axisRow,axisSource,axisKey,axis,v,e,x);
        [axes,nextAxis] axes[0] = nextAxis;
    }
    [savedValue,v,loc,e] return savedValue(v,loc[e]);
}
// Recheck an earlier read against its own store chain. Each statement
// executes at most once on this path. A newer write must not participate.
unverified proc resolveRead(v,at) uses [formA,readCount,readSlot,identity,readHead,storedCell,readOwner,readIndex] {
    [readCount] if (!readCount[0]) { [v] return v; }
    // A stored value can itself be an unresolved read. Every such source
    // predates its consumer. Stop on an unresolved fallback or entry view.
    [readCount] var limit = readCount[0];
    [readSlot,formA,identity,v,readCount] var j = readSlot(formA[identity[v]],readCount[0]);
    [j,limit,readHead] while (j>=0 && j<limit && readHead[j]!=0 && readHead[j]> -8192) {
        [j] limit = j;
        [storedCell,readOwner,j,readIndex,readHead,at,v] v = storedCell(readOwner[j],readIndex[j],readHead[j],at,v);
        [readSlot,formA,identity,v,readCount] j = readSlot(formA[identity[v]],readCount[0]);
    }
    [v] return v;
}
// Each region records a possible loop write, independently of the
// actual store executed when proving a step. The table belongs to one
// proof path. A dynamic base or full table hides the entire array under
// a distinct version for this loop. Never recycle a live row.
buffer regionCount[1];
buffer regionPrior[8192];
buffer regionFirst[8192];
buffer regionLimit[8192];
buffer bodyReturns[8192];

unverified proc maskWrite(d,e,site,relative,width) uses [op,child,val,literalOffset,projectWrite,regionCount,lastStore,maskArray,maskRegion,regionPrior,regionFirst,regionLimit] {
    [op,e] var whole = op[e]=="id";
    [child,e] var key = child[e*8];
    [whole,literalOffset,op,key,val] var start = whole ? 0 : literalOffset(op[key]=="num",val[key]);
    [projectWrite,start,width,relative,regionCount] var point = projectWrite(start,width,relative,regionCount[0]);
    [point,whole] if (point==-2 || (point==-1 && whole)) {
        [lastStore,d,maskArray,site] lastStore[d] = maskArray(site);
    } else {
        [point] if (point>=0) { [point] start = point; [] width = 1; }
        [regionCount] var rowId = regionCount[0]+1;
        [maskRegion,lastStore,d,regionPrior,rowId,regionFirst,regionLimit,start,width] var usedRows =
            maskRegion(lastStore[d,1],regionPrior[rowId,1],regionFirst[rowId,1],regionLimit[rowId,1],rowId,start,width);
        [regionCount,usedRows] regionCount[0] = usedRows;
    }
    [] return 0;
}

unverified proc storedCell(d,x,i,at,fallback) uses [regionFirst,regionLimit,regionPrior,outsideRegion,lo,hi,matchCell,snapshotCell,storeKey,storeValue,checked,refine,clone,priorStore,constVal,chargeSteps,steps,error] {
    // A saved read may reach a masked region through newer concrete
    // stores. Only refine its old index if we reach such a region.
    [fallback] var revisit = fallback!=0;
    [i] while (i!=0 && i> -8192) {
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
        [i] if (i<0) {
            [revisit] if (revisit) {
                [checked,refine,clone,x,at] x = checked(refine(clone(x),at),at);
                [] revisit = 0;
            }
            [outsideRegion,lo,x,hi,regionFirst,i,regionLimit] if (!outsideRegion(lo[x],hi[x],regionFirst[-i],regionLimit[-i])) {
                [fallback] if (fallback) { [fallback] return fallback; }
                [snapshotCell,d,x,i,at] return snapshotCell(d,x,i,at);
            }
            [regionPrior,i] i = regionPrior[-i];
        } else {
            [matchCell,x,storeKey,i,at] var match = matchCell(x,storeKey[i],at);
            [match] if (match==1) {
                [checked,refine,clone,storeValue,i,at] return checked(refine(clone(storeValue[i]),at),at);
            }
            [match] if (match<0) {
                [fallback] if (fallback) { [fallback] return fallback; }
                [snapshotCell,d,x,i,at] return snapshotCell(d,x,i,at);
            }
            [priorStore,i] i = priorStore[i];
        }
    }
    [i,d] if (!i && d<8192) { [constVal] return constVal(0); }
    [snapshotCell,d,x,i,at] return snapshotCell(d,x,i,at);
}

// Preserve the range already established for this read when a later
// premise identifies the source. Never narrow the shared source row.
unverified proc savedValue(v,at) uses [clone,facts,readCount,resolveRead,identity,narrow,lo,hi,checked] {
    [facts,readCount] if (!facts[0] || !readCount[0]) { [v] return v; }
    [resolveRead,v,at] var source = resolveRead(v,at);
    [identity,source,v] if (identity[source]==identity[v]) { [v] return v; }
    [lo,source,v,hi] if (lo[source]<lo[v] || hi[source]>hi[v]) {
        [clone,source] source = clone(source);
        [narrow,lo,source,hi,v] narrow(lo[source,1],hi[source,1],lo[v],hi[v]);
    }
    [checked,source,at] return checked(source,at);
}

// A loop may change a scalar once or write several disjoint regions.
// Scan all nested branches before using the invariant. Locals created
// inside the body do not exist at the loop head.
unverified proc havocBlock(i,n,site) uses [rhs,op,spec,target,updateSize,updateParam,callWrite,varSlot,updateIndex,literalOffset,val,maskWrite,child,extent,lhs,havocTag,epoch,arbitrary,varLo,varHi,env,yes,no,havocBlock,after] {
    [i] while (i) {
        // Stateful calls are statement roots. Use their declared writes
        // without traversing the callee or narrowing the borrowed window.
        [rhs,i] var e = rhs[i];
        [op,e] if (op[e]=="call") {
            [spec,target,e] var s = spec[target[e]];
            [] var k = 0;
            [k,updateSize,s] while (k<updateSize[s]) {
                [s,k] var u = s*16+k;
                [updateParam,u] var p = updateParam[u];
                [p,s] var j = p-s*8;
                [callWrite,i,j] var loan = callWrite[i*8+j];
                [loan,varSlot,n] if (loan && loan<8192 && varSlot[loan]<n) {
                    [updateIndex,u] var idx = updateIndex[u];
                    [literalOffset,op,idx,val] var relative = literalOffset(op[idx]=="num",val[idx]);
                    [maskWrite,loan,child,e,j,site,relative,extent,p] maskWrite(loan,child[e*8+j],site,relative,extent[8192+p]);
                }
                [k] k = k+1;
            }
        }
        [lhs,i,target] var d = lhs[i] ? target[lhs[i]] : 0;
        [d,varSlot,n] if (d && d<8192 && varSlot[d]<n) {
            [extent,d] if (extent[d]) { [maskWrite,d,lhs,i,site] maskWrite(d,lhs[i],site,0,1); }
            else {
                [havocTag,d,epoch] if (havocTag[d]!=epoch[0]) {
                    [havocTag,d,epoch] havocTag[d] = epoch[0];
                    [env,varSlot,d,arbitrary,varLo,varHi] env[varSlot[d]] = arbitrary(varLo[d],varHi[d]);
                }
            }
        }
        [yes,i] if (yes[i]) { [havocBlock,yes,i,n,site] havocBlock(yes[i],n,site); }
        [no,i] if (no[i]) { [havocBlock,no,i,n,site] havocBlock(no[i],n,site); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc checkStore(i,v) uses [lhs,target,inRange,varLo,varHi,issue,stLine,variable,extent,env,varSlot,lastStore,proveIndex,symbolic,child,recordWrite,parameter] {
    [lhs,i] var l = lhs[i];
    [l,target,i] var d = l ? target[l] : i;
    [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) {
        [d] if (d>=8192) { [issue,stLine,i,parameter,d] issue(stLine[i],"update-value",parameter[d-8192]); }
        [issue,stLine,i,variable,d] issue(stLine[i],"local-range",variable[d]);
    }
    [extent,d] if (!extent[d]) { [env,varSlot,d,v] env[varSlot[d]] = v; }
    else {
        [l] if (!l) { [lastStore,d] lastStore[d] = 0; }
        else {
            [proveIndex,l,symbolic,child] var x = proveIndex(l,symbolic(child[l*8],0));
            [recordWrite,i,d,x,v] recordWrite(i,0,d,x,v);
        }
    }
    [] return 0;
}
// A simple scalar comparison can rule out the first iteration without
// splitting the path. More complex guards use the ordinary induction
// proof. A body which always returns has no induction obligation.
unverified proc emptyLoop(e) uses [op,child,symbolic,comparisonCode,byte,orderSign,lo,hi,decideRelation,knownOrder,orderAnswer] {
    [op,e] var k = op[e];
    [k] if (k!=">" && k!="<" && k!="==" && k!="!=" && k!="<=" && k!=">=") { [] return 0; }
    [child,e] var left = child[e*8];
    [child,e] var right = child[e*8+1];
    [op,left,right] if ((op[left]!="num" && op[left]!="id") || (op[right]!="num" && op[right]!="id")) { [] return 0; }
    [symbolic,left] var a = symbolic(left,0);
    [symbolic,right] var b = symbolic(right,0);
    [comparisonCode,byte,k] var code = comparisonCode(byte(k,0),byte(k,1));
    [decideRelation,code,orderSign,lo,a,hi,b] var truth = decideRelation(code,orderSign(lo[a],hi[b]),orderSign(hi[a],lo[b]));
    [truth] if (truth!=2) { [truth] return !truth; }
    [knownOrder,a,b] var side = knownOrder(a,b,0);
    [side,orderAnswer,code] return orderAnswer(code,side)==0;
}
// A positive row is a function return. Zero falls through, -1 closes an
// induction obligation, with no path from that step directly to the tail.
unverified proc proveLoop(i) uses [emptyLoop,bodyReturns,lo,symbolic,invExpr,issue,stLine,epoch,havocBlock,yes,scopeAt,corner,rhs,rankExpr,proveBlock,compareValues] {
    [stLine,i] var at = stLine[i];
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0)]) { [issue,at] issue(at,"loop-invariant","entry"); }
    [bodyReturns,i] if (!bodyReturns[i]) {
        [emptyLoop,rhs,i] if (emptyLoop(rhs[i])) { [] return 0; }
        [epoch] epoch[0] = epoch[0]+1;
        [havocBlock,yes,i,scopeAt] havocBlock(yes[i],scopeAt[i],i);
        [corner] corner[0] = 0;
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0)]) { [] return -1; }
    }
    [lo,symbolic,rhs,i] if (!lo[symbolic(rhs[i],0)]) { [] return 0; }
    [symbolic,rankExpr,i] var before = symbolic(rankExpr[i],0);
    [lo,before] if (lo[before]<0) { [issue,at] issue(at,"loop-decreases","negative"); }
    [proveBlock,yes,i] var out = proveBlock(yes[i]);
    [out] if (out) { [out] return out; }
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0)]) { [issue,at] issue(at,"loop-invariant","step"); }
    [symbolic,rankExpr,i] var next = symbolic(rankExpr[i],0);
    [compareValues,next,before,at] if (!compareValues(next,before,1,at,0)) { [issue,at] issue(at,"loop-decreases","step"); }
    [] return -1;
}
unverified proc proveBlock(i) uses [issue,stLine,action,proveLoop,symbolic,rhs,proveBlock,lo,yes,no,checkStore,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="while") {
            [proveLoop,i] var loopOut = proveLoop(i);
            [loopOut] if (loopOut) { [loopOut] return loopOut; }
        } else {
            [k] if (k!="seal" && k!="release") {
                [symbolic,rhs,i] var v = symbolic(rhs[i],0);
                [k] if (k=="return") { [v] return v; }
                [k,lo,v] if (k=="assert" && !lo[v]) { [issue,stLine,i] issue(stLine[i],"assertion","proof required"); }
                [k] if (k=="if") {
                    [proveBlock,lo,v,yes,i,no] var out = proveBlock(lo[v] ? yes[i] : no[i]);
                    [out] if (out) { [out] return out; }
                }
                [k] if (k=="var" || k=="set") { [checkStore,i,v] checkStore(i,v); }
            }
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

// State 1 permits reads and writes, 2 permits reads, 3 is released.
// Branches must agree on every outer resource on paths that rejoin.
// For loops the fall-through state also represents the zero-trip path.
buffer accessState[64];
buffer entryState[3136];
buffer leftState[3136];
unverified proc transition(f,i,n) uses [local,nameSlots,changeAccess,rhs,stLine,op,issue,val,slot,localIndex,target,declSlot,extent,requireEdge,deps,action,accessState] {
    [rhs,i] var e = rhs[i];
    [stLine,i] var at = stLine[i];
    [op,e] if (op[e]!="id") { [issue,at] issue(at,"resource","array name required"); }
    [val,e] var name = val[e];
    [localIndex,local,f,n,name,nameSlots] var j = localIndex(local[f*64,64],n,name,nameSlots[name/2]);
    [j] if (j<0) { [issue,at,name] issue(at,"unknown-value",name); }
    [slot,e,j] slot[e] = j;
    [target,e,declSlot,j] target[e] = declSlot[j];
    [extent,target,e] if (target[e]>=8192 || !extent[target[e]]) { [issue,at,name] issue(at,"resource",name); }
    [requireEdge,deps,i,name,at] requireEdge(deps[i],name,at,1,0);
    [action,i] var sealOnly = action[i]=="seal";
    [changeAccess,accessState,j,sealOnly] var next = changeAccess(accessState[j],sealOnly);
    [next] if (!next) { [issue,at,name,accessState,j] issue(at,accessState[j]==3 ? "released" : "read-only",name); }
    [accessState,j,next] accessState[j] = next;
    [] return 0;
}
unverified proc bindBranches(f,i,n,depth,used,resume) uses [bodyReturns,mergeAccess,arity,entryState,accessState,bindFlow,yes,leftState,no,issue,stLine,local] {
    [depth] var base = depth*64;
    [arity,f] var j = arity[f];
    [j,n] while (j<n) {
        [entryState,base,j,accessState] entryState[base+j] = accessState[j];
        [j] j = j+1;
    }
    [bindFlow,f,yes,i,n,depth,used,resume] var left = bindFlow(f,yes[i],n,depth+1,used,resume);
    [bodyReturns,i,left] bodyReturns[i] = left;
    [arity,f] j = arity[f];
    [j,n] while (j<n) {
        [leftState,base,j,accessState] leftState[base+j] = accessState[j];
        [accessState,j,entryState,base] accessState[j] = entryState[base+j];
        [j] j = j+1;
    }
    [bindFlow,f,no,i,n,depth,used,resume] var right = bindFlow(f,no[i],n,depth+1,used,resume);
    [arity,f] j = arity[f];
    [j,n] while (j<n) {
        [mergeAccess,leftState,base,j,accessState,left,right] var out = mergeAccess(leftState[base+j],accessState[j],left,right);
        [out] if (out<0) {
            [issue,stLine,i,local,f,j] issue(stLine[i],"state-merge",local[f*64+j]);
        }
        [accessState,j,out] accessState[j] = out;
        [j] j = j+1;
    }
    [left,right] return left && right;
}

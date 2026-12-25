// Each contract has at most 16 exact writes. Count both the individual
// clauses and the distinct borrowed parameters that they may modify.
buffer updateSize[1025];
buffer writeCount[1025];
buffer updateCount[8200];
buffer remainingWrites[9];
buffer updateParam[16400];
buffer updateIndex[16400];
buffer updateValue[16400];
buffer updateLine[16400];

unverified proc readClause(s,at,json) uses [parameterRow,updateSize,issue,intentName,readWord,inputs,parameter,extent,declareWrite,writeCount,updateCount,updateLine,updateParam,need,updateIndex,graphExpr,expr,updateValue] {
    [updateSize,s] if (updateSize[s]>=16) { [issue,at,intentName,s] issue(at,"update-limit",intentName[s]); }
    [readWord] var name = readWord(1);
    [] var j = 0;
    [j,inputs,s,parameter,name] while (j<inputs[s] && parameter[s*8+j]!=name) { [j] j = j+1; }
    [s,j] var p = s*8+j;
    [parameterRow,j,inputs,s,extent,p] if (j==inputs[s] || !extent[parameterRow(p)]) { [issue,at,name] issue(at,"update-parameter",name); }
    [declareWrite,updateSize,s,writeCount,updateCount,p] var u =
        declareWrite(updateSize[s,1],writeCount[s,1],updateCount[p,1],s);
    [updateLine,u,at] updateLine[u] = at;
    [updateParam,u,p] updateParam[u] = p;
    [need,json] need(json ? "," : "[");
    [updateIndex,u,json,graphExpr,expr] updateIndex[u] = json ? graphExpr(1) : expr();
    [json] if (!json) { [need] need("]"); }
    [need,json] need(json ? "," : "=");
    [updateValue,u,json,graphExpr,expr] updateValue[u] = json ? graphExpr(1) : expr();
    [need,json] return need(json ? "]" : ";");
}
unverified proc readUpdate(s) uses [wire,peek,row,need,readClause,field,take,currentToken] {
    [wire] if (!wire[0]) {
        [peek,currentToken] while (peek(currentToken,"$string")=="updates") {
            [row,currentToken] var at = row(currentToken);
            [need] need("updates");
            [readClause,s,at] readClause(s,at,0);
        }
        [] return 0;
    }
    [field] field("updates",0);
    [need] need("[");
    [take] if (!take("[")) { [readClause,s,row,currentToken] return readClause(s,row(currentToken),1); }
    [readClause,s,row,currentToken] readClause(s,row(currentToken),1);
    [need] need(",");
    [need] need("[");
    [readClause,s,row,currentToken] readClause(s,row(currentToken),1);
    [take] while (take(",")) {
        [need] need("[");
        [readClause,s,row,currentToken] readClause(s,row(currentToken),1);
    }
    [need] return need("]");
}
unverified proc showUpdate(s,json) uses [updateSize,put,updateParam,quote,parameter,showExpr,updateIndex,updateValue] {
    [updateSize,s] var n = updateSize[s];
    [n] if (!n) { [] return 0; }
    [json] if (json) {
        [put] put(",\"updates\":");
        [n] if (n>1) { [put] put("["); }
    }
    [] var k = 0;
    [k,n] while (k<n) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [json] if (json) {
            [put,k] put(k ? ",[" : "["); [quote,parameter,p] quote(parameter[p]); [put] put(",");
        } else {
            [put] put("    updates "); [put,parameter,p] put(parameter[p]); [put] put("[");
        }
        [showExpr,updateIndex,u,json] showExpr(updateIndex[u],json);
        [put,json] put(json ? "," : "] = ");
        [showExpr,updateValue,u,json] showExpr(updateValue[u],json);
        [put,json] put(json ? "]" : ";\n");
        [k] k = k+1;
    }
    [json,n] if (json && n>1) { [put] put("]"); }
    [] return 0;
}
unverified proc bindUpdate(f,s) uses [parameterRow,updateSize,body,issue,intentLine,intentName,updateParam,updateLine,mentions,height,bind,updateIndex,updateValue,unitPair,indexUnit,measure,paramUnit] {
    [updateSize,s,body,f] if (updateSize[s] && !body[f]) { [issue,intentLine,s,intentName] issue(intentLine[s],"update-context",intentName[s]); }
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateLine,u] var at = updateLine[u];
        [bind,updateIndex,u,f,updateValue,mentions,height] if (bind(updateIndex[u],f,-1) || bind(updateValue[u],f,-1) ||
            mentions(height[updateIndex[u]]) || mentions(height[updateValue[u]])) {
            [issue,at] issue(at,"contract","updates requires input expressions");
        }
        [parameterRow,unitPair,indexUnit,p,measure,updateIndex,u,f,at] unitPair(indexUnit[parameterRow(p)],measure(updateIndex[u],f),0,at);
        [unitPair,paramUnit,p,measure,updateValue,u,f,at] unitPair(paramUnit[p],measure(updateValue[u],f),0,at);
        [k] k = k+1;
    }
    [] return 0;
}

// A stateful call must be the sole root on the right of a scalar
// statement. Its arguments are pure and are all read before the writes.
buffer writeRoot[1];
buffer loanCount[1];
buffer writeSite[65536];
// The bound child already identifies each written array. Only the
// statement of the fully checked root call needs a separate link.
unverified proc bindWriteCall(e,s) uses [parameterRow,loanCount,accessState,slot,op,writeCount,writeRoot,rhs,issue,loc,val,inputs,updateCount,child,requireWrite,varLo,varHi,extent,target,writeSite] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [writeRoot] var i = writeRoot[0];
    [i,rhs,e] if (!i || rhs[i]!=e) { [issue,loc,e,val] issue(loc[e],"update-context",val[e]); }
    [] var j = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [child,e,j] var argNode = child[e*8+j];
            [target,argNode] var d = target[argNode];
            [requireWrite,loanCount,d,updateCount,accessState,slot,argNode] var allowed = requireWrite(
                loanCount,d,d>=16384 ? updateCount[d-16384] : 0,d>=16384 ? 0 : accessState[slot[argNode]]);
            [allowed] if (!allowed) {
                [issue,loc,argNode,val] issue(loc[argNode],"read-only",val[argNode]);
            }
            [parameterRow,varLo,d,p,varHi] if (varLo[d]!=varLo[parameterRow(p)] || varHi[d]!=varHi[parameterRow(p)]) {
                [issue,loc,e,val,argNode] issue(loc[e],"array-range",val[argNode]);
            }
            [] var h = 0;
            [h,inputs,s] while (h<inputs[s]) {
                // A whole-array loan necessarily overlaps. Two slices
                // need a proof with the caller's actual path facts.
                [parameterRow,h,j,extent,s,target,child,e,d,op,argNode] if (h!=j && extent[parameterRow(s*8+h)] && target[child[e*8+h]]==d &&
                    (op[argNode]!="slice" || op[child[e*8+h]]!="slice")) {
                    [issue,loc,e,val,argNode] issue(loc[e],"update-alias",val[argNode]);
                }
                [h] h = h+1;
            }
        }
        [j] j = j+1;
    }
    [writeSite,e,i] writeSite[e] = i;
    [] return 0;
}

// Check the argument regions before taking any facts from the callee.
// Offsets are saved once. Every pair involving a writer must be disjoint,
// including pairs which do not involve the first formal parameter.
unverified proc proveLoans(e,s,base) uses [parameterRow,writeCount,inputs,extent,env,updateCount,viewOwner,viewOffset,issue,loc,parameter,checked,add,sliceGap,lo,hi,inRange,compareReads,shiftIndex,interval] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [loc,e] var at = loc[e];
    [] var j = 1;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var w = extent[parameterRow(p)];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [s,i] var q = s*8+i;
            [parameterRow,extent,q] var n = extent[parameterRow(q)];
            [n,updateCount,p,q,viewOwner,env,base,i,j] if (n && (updateCount[p] || updateCount[q]) &&
                viewOwner(env[base+i])==viewOwner(env[base+j])) {
                [viewOffset,env,base,i] var x = viewOffset(env[base+i]);
                [viewOffset,env,base,j] var y = viewOffset(env[base+j]);
                [x,y] if (!x || !y) { [issue,at,parameter,p] issue(at,"update-alias",parameter[p]); }
                [checked,add,y,x,at] var gap = checked(add(y,x,-1,at),at);
                [sliceGap,lo,gap,hi,n,w] var apart = sliceGap(lo[gap],hi[gap],n,w);
                // Two directed premises may supply a separating bound
                // through an intermediate value absent from either slice.
                [apart,inRange,gap,n,w] if (apart<0 && (inRange(gap,n,1023) || inRange(gap,-1023,-w))) { [] apart = 1; }
                [apart] if (apart<0) {
                    // Preserve either orientation, including disjunctions.
                    // A pair of single cells can use a known disequality.
                    [n,w] if (n==1 && w==1) {
                        [compareReads,x,y,at,e] apart = compareReads(x,y,"!=",at,e,0);
                    } else {
                        [compareReads,shiftIndex,x,interval,n,at,y,e,w] apart =
                            compareReads(shiftIndex(x,interval(n,0,2),at),y,"<=",at,e,0) ||
                            compareReads(shiftIndex(y,interval(w,0,2),at),x,"<=",at,e,0);
                    }
                }
                [apart] if (apart!=1) { [issue,at,parameter,p] issue(at,"update-alias",parameter[p]); }
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] return 0;
}

// Contract expressions cannot call procedures. Stage every index and
// value before changing any chain, including those of other arguments.
buffer plannedKey[16];
buffer plannedValue[16];
unverified proc planUpdates(s,base) uses [parameterRow,shiftIndex,viewOffset,env,updateSize,updateParam,symbolic,updateIndex,updateValue,inRange,extent,issue,updateLine,parameter,varLo,varHi,plannedKey,plannedValue] {
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [symbolic,updateIndex,u,base] var x = symbolic(updateIndex[u],base,0);
        [parameterRow,inRange,x,extent,p] if (!inRange(x,0,extent[parameterRow(p)]-1)) { [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-index",parameter[p]); }
        [symbolic,updateValue,u,base] var v = symbolic(updateValue[u],base,0);
        [parameterRow,inRange,v,varLo,p,varHi] if (!inRange(v,varLo[parameterRow(p)],varHi[parameterRow(p)])) { [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-value",parameter[p]); }
        [plannedKey,k,base,shiftIndex,viewOffset,env,p,s,x,updateLine,u] plannedKey[k] =
            base ? shiftIndex(viewOffset(env[base+p-s*8]),x,updateLine[u]) : x;
        [plannedValue,k,v] plannedValue[k] = v;
        [k] k = k+1;
    }
    [] return 0;
}
unverified proc applyUpdate(e,s,base) uses [updateSize,writeSite,planUpdates,updateParam,target,child,viewOwner,env,issue,loc,recordWrite,plannedKey,plannedValue,writePosition,spec,currentFn,storeRow,regionCount,error,remainingWrites,lastStore,stores,stLine,parameter] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    [writeSite,e] var i = writeSite[e];
    [planUpdates,s,base] planUpdates(s,base);
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [updateParam,s,k] var j = updateParam[s*16+k]-s*8;
        [target,child,e,j] var d = target[child[e*8+j]];
        [i,d,viewOwner,env,base,j] if (!i || !d || viewOwner(env[base+j])!=d) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
        [writePosition,spec,currentFn,d] var position = writePosition(spec[currentFn[0]],d);
        [storeRow,regionCount] var id = storeRow(regionCount[1,1],32767);
        [id] if (!id) { [error] error("proof-budget"); }
        [recordWrite,remainingWrites,lastStore,d,stores,id,position,plannedKey,k,plannedValue] var ok = recordWrite(
            remainingWrites,lastStore[d,1],stores[id,1],position,id,plannedKey[k],plannedValue[k]);
        [ok] if (!ok) { [issue,stLine,i,parameter,d] issue(stLine[i],"update-multiple",parameter[d-16384]); }
        [k] k = k+1;
    }
    [] return 0;
}

// Check distinctness before matching. Look for an already known match
// first to avoid unnecessary path splits for writes in reverse order.
buffer updateHead[8];
unverified proc findStore(head,x,a) uses [matchCell,historyFirst,stores,loc,historyPrevious,compareReads] {
    [head] var id = head;
    [id] while (id>0) {
        [matchCell,historyFirst,stores,id,x,loc,a] if (matchCell(historyFirst(stores[id]),x,loc[a])==1) { [id] return id; }
        [historyPrevious,stores,id] id = historyPrevious(stores[id]);
    }
    [head] while (head>0) {
        [compareReads,historyFirst,stores,head,x,loc,a] if (compareReads(historyFirst(stores[head]),x,"==",loc[a],a,0)) { [head] return head; }
        [historyPrevious,stores,head] head = historyPrevious(stores[head]);
    }
    [] return 0;
}
unverified proc proveUpdate(s) uses [parameterRow,matchCell,updateSize,inputs,updateCount,updateHead,lastStore,finishWrites,remainingWrites,issue,intentLine,parameter,planUpdates,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,findStore,historySecond,stores,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    // Restore all entry views together, including for the scalar postcondition.
    [] var j = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var paramId = s*8+j;
        [updateCount,paramId] if (updateCount[paramId]) {
            [parameterRow,finishWrites,lastStore,paramId,updateHead,j,remainingWrites] var fulfilled =
                finishWrites(lastStore[parameterRow(paramId),1],updateHead[j,1],remainingWrites[j]);
            [fulfilled] if (!fulfilled) {
                [issue,intentLine,s,parameter,paramId] issue(intentLine[s],"update-required",parameter[paramId]);
            }
        }
        [j] j = j+1;
    }
    [planUpdates,s] planUpdates(s,0);
    // Rule out overlapping declarations before attempting to choose an
    // actual store, even if the competing updates give different values.
    [] var k = 1;
    [k,updateSize,s] while (k<updateSize[s]) {
        [updateParam,s,k] var owner = updateParam[s*16+k];
        [updateIndex,s,k] var keyExpr = updateIndex[s*16+k];
        [] var h = 0;
        [h,k] while (h<k) {
            [updateParam,s,h,owner,matchCell,plannedKey,k,loc,keyExpr,compareReads] if (updateParam[s*16+h]==owner &&
                matchCell(plannedKey[k],plannedKey[h],loc[keyExpr])!=0 &&
                !compareReads(plannedKey[k],plannedKey[h],"!=",loc[keyExpr],keyExpr,0)) {
                [issue,loc,keyExpr,parameter,owner] issue(loc[keyExpr],"update-overlap",parameter[owner]);
            }
            [h] h = h+1;
        }
        [k] k = k+1;
    }
    // Pairwise distinct keys and exact counts force a bijection.
    [] k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateIndex,u] var a = updateIndex[u];
        [updateValue,u] var b = updateValue[u];
        [findStore,updateHead,p,s,plannedKey,k,a] var id = findStore(updateHead[p-s*8],plannedKey[k],a);
        [id] if (!id) { [issue,loc,a,parameter,p] issue(loc[a],"update-index",parameter[p]); }
        [compareReads,historySecond,stores,id,plannedValue,k,loc,b] if (!compareReads(historySecond(stores[id]),plannedValue[k],"==",loc[b],b,0)) {
            [issue,loc,b,parameter,p] issue(loc[b],"update-value",parameter[p]);
        }
        [k] k = k+1;
    }
    [] return 0;
}

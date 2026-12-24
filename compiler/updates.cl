// Each contract has at most 16 exact writes. Count both the individual
// clauses and the distinct borrowed parameters that they may modify.
buffer updateSize[513];
buffer writeCount[513];
buffer updateCount[4104];
buffer updateParam[8208];
buffer updateIndex[8208];
buffer updateValue[8208];
buffer updateLine[8208];

unverified proc readClause(s,at,json) uses [updateSize,issue,intentName,ident,inputs,parameter,extent,writeCount,updateCount,updateLine,updateParam,need,updateIndex,graphExpr,expr,updateValue] {
    [updateSize,s] var k = updateSize[s];
    [k] if (k>=16) { [issue,at,intentName,s] issue(at,"update-limit",intentName[s]); }
    [s,k] var u = s*16+k;
    [ident] var name = ident();
    [] var j = 0;
    [j,inputs,s,parameter,name] while (j<inputs[s] && parameter[s*8+j]!=name) { [j] j = j+1; }
    [s,j] var p = s*8+j;
    [j,inputs,s,extent,p] if (j==inputs[s] || !extent[8192+p]) { [issue,at,name] issue(at,"update-parameter",name); }
    [updateCount,p] if (!updateCount[p]) { [writeCount,s] writeCount[s] = writeCount[s]+1; }
    [updateCount,p] updateCount[p] = updateCount[p]+1;
    [updateSize,s,k] updateSize[s] = k+1;
    [updateLine,u,at] updateLine[u] = at;
    [updateParam,u,p] updateParam[u] = p;
    [need,json] need(json ? "," : "[");
    [updateIndex,u,json,graphExpr,expr] updateIndex[u] = json ? graphExpr(1) : expr();
    [json] if (!json) { [need] need("]"); }
    [need,json] need(json ? "," : "=");
    [updateValue,u,json,graphExpr,expr] updateValue[u] = json ? graphExpr(1) : expr();
    [need,json] return need(json ? "]" : ";");
}
unverified proc readUpdate(s) uses [wire,peek,row,need,readClause,field,take] {
    [wire] if (!wire[0]) {
        [peek] while (peek()=="updates") {
            [row] var at = row();
            [need] need("updates");
            [readClause,s,at] readClause(s,at,0);
        }
        [] return 0;
    }
    [field] field("updates");
    [need] need("[");
    [take] if (!take("[")) { [readClause,s,row] return readClause(s,row(),1); }
    [readClause,s,row] readClause(s,row(),1);
    [need] need(",");
    [need] need("[");
    [readClause,s,row] readClause(s,row(),1);
    [take] while (take(",")) {
        [need] need("[");
        [readClause,s,row] readClause(s,row(),1);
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
unverified proc bindUpdate(f,s) uses [updateSize,body,issue,intentLine,intentName,updateParam,updateLine,sawResult,bind,updateIndex,updateValue,sameUnit,indexUnit,measure,paramUnit] {
    [updateSize,s,body,f] if (updateSize[s] && !body[f]) { [issue,intentLine,s,intentName] issue(intentLine[s],"update-context",intentName[s]); }
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateLine,u] var at = updateLine[u];
        [sawResult] sawResult[0] = 0;
        [bind,updateIndex,u,f,updateValue,sawResult] if (bind(updateIndex[u],f,-1) || bind(updateValue[u],f,-1) || sawResult[0]) {
            [issue,at] issue(at,"contract","updates requires input expressions");
        }
        [sameUnit,indexUnit,p,measure,updateIndex,u,f,at] sameUnit(indexUnit[8192+p],measure(updateIndex[u],f),at);
        [sameUnit,paramUnit,p,measure,updateValue,u,f,at] sameUnit(paramUnit[p],measure(updateValue[u],f),at);
        [k] k = k+1;
    }
    [] return 0;
}

// A stateful call must be the sole root on the right of a scalar
// statement. Its arguments are pure and are all read before the writes.
buffer writeRoot[1];
buffer loopDepth[1];
buffer writeSite[65536];
buffer callWrite[65536];
unverified proc requireWrite(e) uses [target,accessState,slot,updateCount,writeAccess,loopDepth,issue,loc,val] {
    [target,e] var d = target[e];
    [d,accessState,slot,e] var status = d>=8192 ? 0 : accessState[slot[e]];
    [writeAccess,d,updateCount,status,loopDepth] var allowed = writeAccess(d>=8192,d>=8192 && updateCount[d-8192]!=0,status,loopDepth[0]!=0);
    [allowed] if (!allowed) { [issue,loc,e,val] issue(loc[e],"read-only",val[e]); }
    [allowed] if (allowed<0) { [issue,loc,e,val] issue(loc[e],"update-loop",val[e]); }
    [d] return d;
}
unverified proc bindWriteCall(e,s) uses [op,writeCount,writeRoot,rhs,issue,loc,val,inputs,updateCount,child,requireWrite,varLo,varHi,extent,target,callWrite,writeSite] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [writeRoot] var i = writeRoot[0];
    [i,rhs,e] if (!i || rhs[i]!=e) { [issue,loc,e,val] issue(loc[e],"update-context",val[e]); }
    [] var j = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [child,e,j] var argNode = child[e*8+j];
            [requireWrite,argNode] var d = requireWrite(argNode);
            [varLo,d,p,varHi] if (varLo[d]!=varLo[8192+p] || varHi[d]!=varHi[8192+p]) {
                [issue,loc,e,val,argNode] issue(loc[e],"array-range",val[argNode]);
            }
            [] var h = 0;
            [h,inputs,s] while (h<inputs[s]) {
                // A whole-array loan necessarily overlaps. Two slices
                // need a proof with the caller's actual path facts.
                [h,j,extent,s,target,child,e,d,op,argNode] if (h!=j && extent[8192+s*8+h] && target[child[e*8+h]]==d &&
                    (op[argNode]!="slice" || op[child[e*8+h]]!="slice")) {
                    [issue,loc,e,val,argNode] issue(loc[e],"update-alias",val[argNode]);
                }
                [h] h = h+1;
            }
            [callWrite,i,j,d] callWrite[i*8+j] = d;
        }
        [j] j = j+1;
    }
    [writeSite,e,i] writeSite[e] = i;
    [] return 0;
}

// Check the argument regions before taking any facts from the callee.
// Offsets are saved once. Every pair involving a writer must be disjoint,
// including pairs which do not involve the first formal parameter.
unverified proc proveLoans(e,s,base) uses [writeCount,inputs,extent,env,updateCount,viewStart,issue,loc,parameter,checked,add,sliceGap,lo,hi,inRange,compareReads,shiftIndex,constVal] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [loc,e] var at = loc[e];
    [] var j = 1;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [extent,p] var w = extent[8192+p];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [s,i] var q = s*8+i;
            [extent,q] var n = extent[8192+q];
            [n,updateCount,p,q,env,base,i,j] if (n && (updateCount[p] || updateCount[q]) && env[base+i]==env[base+j]) {
                [viewStart,base,i] var x = viewStart[base+i];
                [viewStart,base,j] var y = viewStart[base+j];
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
                        [compareReads,x,y,at,e] apart = compareReads(x,y,"!=",at,e);
                    } else {
                        [compareReads,shiftIndex,base,i,constVal,n,at,y,e,j,w,x] apart =
                            compareReads(shiftIndex(base+i,constVal(n),at),y,"<=",at,e) ||
                            compareReads(shiftIndex(base+j,constVal(w),at),x,"<=",at,e);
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

// Distinct statement/ordinal pairs must never share a history record.
// Old reads keep their original head even after another call or store.
unverified proc countStores(head) uses [priorStore,error] {
    [] var n = 0;
    [head] while (head>0) {
        [n] n = n+1;
        [n] if (n>16) { [error] error("update-limit"); }
        [priorStore,head] head = priorStore[head];
    }
    [n] return n;
}
unverified proc recordWrite(i,k,d,x,v) uses [countStores,lastStore,updateCount,issue,stLine,parameter,storeRow,storeKey,storeValue,priorStore] {
    [d,countStores,lastStore,updateCount] if (d>=8192 && countStores(lastStore[d])>=updateCount[d-8192]) {
        [issue,stLine,i,parameter,d] issue(stLine[i],"update-multiple",parameter[d-8192]);
    }
    [storeRow,i,k] var id = storeRow(i,k);
    [storeKey,id,x] storeKey[id] = x;
    [storeValue,id,v] storeValue[id] = v;
    [priorStore,id,lastStore,d] priorStore[id] = lastStore[d];
    [lastStore,d,id] lastStore[d] = id;
    [] return 0;
}

// Contract expressions cannot call procedures. Stage every index and
// value before changing any chain, including those of other arguments.
buffer plannedKey[16];
buffer plannedValue[16];
unverified proc planUpdates(s,base) uses [shiftIndex,updateSize,updateParam,symbolic,updateIndex,updateValue,inRange,extent,issue,updateLine,parameter,varLo,varHi,plannedKey,plannedValue] {
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [symbolic,updateIndex,u,base] var x = symbolic(updateIndex[u],base);
        [inRange,x,extent,p] if (!inRange(x,0,extent[8192+p]-1)) { [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-index",parameter[p]); }
        [symbolic,updateValue,u,base] var v = symbolic(updateValue[u],base);
        [inRange,v,varLo,p,varHi] if (!inRange(v,varLo[8192+p],varHi[8192+p])) { [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-value",parameter[p]); }
        [plannedKey,k,base,shiftIndex,p,s,x,updateLine,u] plannedKey[k] = base ? shiftIndex(base+p-s*8,x,updateLine[u]) : x;
        [plannedValue,k,v] plannedValue[k] = v;
        [k] k = k+1;
    }
    [] return 0;
}
unverified proc applyUpdate(e,s,base) uses [updateSize,writeSite,planUpdates,updateParam,callWrite,env,issue,loc,recordWrite,plannedKey,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    [writeSite,e] var i = writeSite[e];
    [planUpdates,s,base] planUpdates(s,base);
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [updateParam,s,k] var j = updateParam[s*16+k]-s*8;
        [callWrite,i,j] var d = callWrite[i*8+j];
        [i,d,env,base,j] if (!i || !d || env[base+j]!=d) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
        [recordWrite,i,k,d,plannedKey,plannedValue] recordWrite(i,k,d,plannedKey[k],plannedValue[k]);
        [k] k = k+1;
    }
    [] return 0;
}

// Check distinctness before matching. Look for an already known match
// first to avoid unnecessary path splits for writes in reverse order.
buffer updateHead[8];
unverified proc findStore(head,x,a) uses [matchCell,storeKey,loc,priorStore,compareReads] {
    [head] var id = head;
    [id] while (id>0) {
        [matchCell,storeKey,id,x,loc,a] if (matchCell(storeKey[id],x,loc[a])==1) { [id] return id; }
        [priorStore,id] id = priorStore[id];
    }
    [head] while (head>0) {
        [compareReads,storeKey,head,x,loc,a] if (compareReads(storeKey[head],x,"==",loc[a],a)) { [head] return head; }
        [priorStore,head] head = priorStore[head];
    }
    [] return 0;
}
unverified proc proveUpdate(s) uses [matchCell,updateSize,inputs,updateCount,updateHead,lastStore,countStores,issue,intentLine,parameter,planUpdates,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,findStore,storeValue,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    // Restore all entry views together, including for the scalar postcondition.
    [] var j = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var paramId = s*8+j;
        [updateCount,paramId] if (updateCount[paramId]) {
            [updateHead,j,lastStore,paramId] updateHead[j] = lastStore[8192+paramId];
            [lastStore,paramId] lastStore[8192+paramId] = 0;
            [countStores,updateHead,j,updateCount,paramId] if (countStores(updateHead[j])!=updateCount[paramId]) {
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
                !compareReads(plannedKey[k],plannedKey[h],"!=",loc[keyExpr],keyExpr)) {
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
        [compareReads,storeValue,id,plannedValue,k,loc,b] if (!compareReads(storeValue[id],plannedValue[k],"==",loc[b],b)) {
            [issue,loc,b,parameter,p] issue(loc[b],"update-value",parameter[p]);
        }
        [k] k = k+1;
    }
    [] return 0;
}

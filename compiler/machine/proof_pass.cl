// Every checked definition keeps its global ID and rank. A batch is the
// half-open schedule slice [prior,last), containing IDs in (prior,last].
// The table of ranks is initially empty. Once occupied, a slot cannot
// advance the cursor twice, even in different modules or on a cache hit.
intent ProofCandidate(oldRank:0..1024, done:0..1024, candidate:0..1024,
                      prior:0..1024, last:0..1024, visitState:-1..65535) -> 0..1024 {
    uses [];
    ensures result==(prior<=done && done<last && prior<candidate && candidate<=last &&
                      visitState== -1 && oldRank==0 ? candidate : 0)
        && (result==0 || (done<last && result>prior && result<=last));
}
proc mProofCandidate implements ProofCandidate {
    [oldRank,visitState] if (oldRank!=0 || visitState!= -1) { [] return 0; }
    [prior,done,last] if (done<prior || done>=last) { [] return 0; }
    [prior,candidate,last] return candidate>prior && candidate<=last ? candidate : 0;
}

// Recheck the same candidate before publishing it. No rank is visible
// during its own proof. Only a completed check can advance the cursor.
intent ProofAdmission(rankCell[1]:0..1024, consumed[1]:0..1024, candidate:0..1024,
                      prior:0..1024, last:0..1024, visitState:-1..65535) -> 0..1024 {
    uses [ProofCandidate];
    updates rankCell[0] = (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? consumed[0]+1 : rankCell[0]);
    updates consumed[0] = (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? consumed[0]+1 : consumed[0]);
    ensures result == (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? candidate : 0)
        && (result==0 || (result>prior && result<=last && rankCell[0]==0 && consumed[0]+1<=last));
}
proc mAdmitProof implements ProofAdmission {
    [mProofCandidate,rankCell,consumed,candidate,prior,last,visitState] var accepted =
        mProofCandidate(rankCell[0],consumed[0],candidate,prior,last,visitState);
    [rankCell,accepted,consumed] rankCell[0] = accepted!=0 ? consumed[0]+1 : rankCell[0];
    [consumed,accepted] consumed[0] = accepted!=0 ? consumed[0]+1 : consumed[0];
    [accepted] return accepted;
}

// No gap between batches. A zero-length batch still has to match both
// cursors. In particular a missing last row cannot end the pass early.
intent ProofRange(prior:0..1024, last:0..1024, total:0..1024,
                  filled:0..1024, consumed:0..1024) -> 0..1 {
    uses [];
    ensures result == (prior<=last && last<=total && filled==last && consumed==prior ? 1 : 0);
}
fn mProofRange implements ProofRange {
    return [prior,last,total,filled,consumed] = prior>last || last>total || filled!=last || consumed!=prior ? 0 : 1;
}

// Binding and scheduling must agree with the declaration used to plan
// code reachability. Do not accept a later or still unprocessed provider.
intent ProofDependency(providerRank:0..1024, callerRank:1..1024,
                       needCaller:0..1, needProvider:0..1,
                       declared:0..1024, bound:0..1024) -> 0..1 {
    uses [];
    ensures result==(providerRank>0 && providerRank<callerRank && needProvider>=needCaller &&
        declared==bound && bound>0 ? 1 : 0);
}
proc mProofDependency implements ProofDependency {
    [declared,bound] if (bound==0 || declared!=bound) { [] return 0; }
    [needCaller,needProvider] if (needCaller>needProvider) { [] return 0; }
    [providerRank,callerRank] return providerRank==0 || providerRank>=callerRank ? 0 : 1;
}

buffer mProofRank[1025];
buffer mProofProgress[1];

unverified proc verify(prior,last) uses [mProofRange,nf,scheduled,mProofProgress,error,schedule,mProofCandidate,mProofRank,state,currentFn,spec,uses,edge,impl,seen,mProofDependency,reached,intentIndex,exempt,warn,fnName,extremeCount,resetExtreme,resultSides,pendingArms,solution,reducedFormula,post,retSlot,arity,nodeCount,projectSides,commonExtreme,incremental,reuseProof,verifyOne,mAdmitProof] {
    [mProofRange,prior,last,nf,scheduled,mProofProgress] if (!mProofRange(prior,last,nf[0],scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    [mProofProgress,last] while (mProofProgress[0]<last) {
        [schedule,mProofProgress] var id = schedule[mProofProgress[0]];
        [mProofCandidate,mProofRank,id,mProofProgress,prior,last,state] var f =
            mProofCandidate(mProofRank[id],mProofProgress[0],id,prior,last,state[id]);
        [f] if (!f) { [error] error("module-order"); }
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        [uses,s] var d = uses[s];
        [edge,d] while (edge[d]) {
            [impl,seen,d] var g = impl[seen[d]];
            [mProofDependency,mProofRank,g,mProofProgress,reached,f,intentIndex,edge,d,seen] if (!mProofDependency(
                mProofRank[g],mProofProgress[0]+1,reached[f],reached[g],intentIndex[edge[d]],seen[d])) {
                [error] error("module-order");
            }
            [d] d = d+1;
        }
        [exempt,f] if (exempt[f]) { [warn] warn("warning: unverified "); [warn,fnName,f] warn(fnName[f]); [warn] warn("\n"); }
        else {
            [extremeCount] extremeCount[0] = 0;
            [resetExtreme,resultSides,pendingArms] resetExtreme(resultSides,pendingArms);
            [solution,f,reducedFormula,post,s,retSlot,arity,nodeCount] solution[f] =
                reducedFormula(post[s],s,retSlot(arity[f],nodeCount[f]));
            [solution,f,extremeCount] if (!solution[f] && extremeCount[0]) {
                [projectSides,resultSides,pendingArms] projectSides(resultSides,pendingArms);
                [solution,f,commonExtreme,pendingArms,extremeCount] solution[f] = commonExtreme(pendingArms,extremeCount[0]);
            }
        }
        [incremental] if (incremental[0]) { [reuseProof,f,s] reuseProof(f,s); }
        else { [verifyOne,f,s] verifyOne(f,s); }
        [mAdmitProof,mProofRank,f,mProofProgress,prior,last,state] var committed =
            mAdmitProof(mProofRank[f,1],mProofProgress,f,prior,last,state[f]);
        [committed,f] if (committed!=f) { [error] error("module-order"); }
    }
    [currentFn] currentFn[0] = 0;
    [] return 0;
}

// Incremental state is optional. All names, types and edges are checked
// before lookup. Only successful requests publish a complete snapshot.
buffer incremental[1];
// Zero means changed or not yet checked. Only a confirmed match can
// enable reuse in a direct caller.
buffer interfaceMatch[1025];
buffer proofHits[1];
buffer codeHits[1];
buffer emitted[1];

// Contract and proof records always move together. A caller depends only
// on the contracts it actually imports, never on their internal proofs.
unverified proc reuseProof(f,s) uses [mEventId,mEventPolicy,put,fnName,capture,finish,interfaceMatch,cacheGet,cachePut,uses,edge,seen,intentName,nextImport,showSource,number,paths,steps,restoreProof,error,proofHits,warn,verifyOne,num,packProof,proofStart] {
    [fnName,f] var name = fnName[f];
    [capture] capture();
    [showSource,f] showSource(f,3);
    // Zero transfers the captured key for the next record only.
    [cacheGet,name] var own = cacheGet(1,name,0)!=0;
    [cachePut,name] cachePut(1,name,0,"1");

    // The pair is stored in one snapshot. A hit requires both keys
    // and the interfaces of all directly imported contracts.
    [capture] capture();
    // The identical body has a stronger obligation as an event handler.
    // Its ordinary call interface is unchanged, so callers can still hit.
    [mEventId,f] if (mEventId[0]==f) { [put,mEventPolicy] put(mEventPolicy[4] ? "events status " : "events "); }
    [showSource,f] showSource(f,4);
    [cacheGet,name] var proof = cacheGet(2,name,0);
    // Walk direct imports only for a candidate hit. A negative cursor
    // requests verification, zero certifies the end of the list.
    [proof,own,uses,s] var d = proof && own ? uses[s] : -1;
    [d] while (d>0) {
        [seen,d] var binding = seen[d];
        [nextImport,d,edge,binding,intentName,interfaceMatch]
            d = nextImport(d,edge[d],binding,intentName[binding],interfaceMatch[binding]);
    }
    [proof,number] var packed = proof ? number(proof) : 0;
    [restoreProof,paths,f,steps,proofHits,interfaceMatch,s,own,d,packed]
        var decision = restoreProof(paths[f,1],steps,proofHits,interfaceMatch[s,1],own,d,packed);
    [decision] if (decision<0) { [error] error("proof-budget"); }
    [decision] if (!decision) {
        [warn] warn("verify "); [warn,name] warn(name); [warn] warn("\n");
        [verifyOne,f,s] verifyOne(f,s);
        [capture] capture();
        [num,packProof,paths,f,proofStart,steps] num(packProof(paths[f],proofStart[0],steps[0]));
        [finish] proof = finish();
    }
    [cachePut,name,proof] return cachePut(2,name,0,proof);
}

// Check distinctness before matching. Look for an already known match
// first to avoid unnecessary path splits for writes in reverse order.
buffer updateHead[8];
unverified proc proveUpdate(s) uses [mEventGuard,mEventId,currentFn,pre,lo,symbolic,intentName,parameterRow,matchCell,updateSize,updateCount,updateHead,lastStore,finishWrites,remainingWrites,issue,intentLine,parameter,applyUpdate,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,updatePosition,storeIndex,storeStep,historyFirst,stores,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    // Return expressions, including calls with writes, have completed.
    // Re-evaluate the invariant on this path's live stores, before
    // restoring the entry snapshot for updates and ensures.
    [mEventGuard,currentFn,mEventId,pre,s] var guard = mEventGuard(currentFn[0],mEventId[0],pre[s],2);
    [guard,lo,symbolic] if (guard && !lo[symbolic(guard,0,0)]) {
        [issue,intentLine,s,intentName] issue(intentLine[s],"event-invariant",intentName[s]);
    }
    // Restore every parameter before evaluating any entry expression.
    [s] var start = s*8;
    [finishWrites,lastStore,parameterRow,start,updateHead,remainingWrites,updateCount] var missing =
        finishWrites(lastStore[parameterRow(start),8],updateHead,remainingWrites[0,8],updateCount[start,8],start);
    [missing] if (missing) {
        [issue,intentLine,s,parameter,missing] issue(intentLine[s],"update-required",parameter[missing]);
    }
    [applyUpdate,s] applyUpdate(0,s,0);
    // Check all pairs before matching any store. Distinct keys and
    // exact write counts make the final matching a bijection.
    [] var pass = 1;
    [pass,updateSize,s] while (pass<2*updateSize[s]) {
        [updatePosition,pass,updateSize,s] var k = updatePosition(pass,updateSize[s]);
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateIndex,u] var a = updateIndex[u];
        [loc,a] var at = loc[a];
        [pass,updateSize,s] if (pass<updateSize[s]) {
            [] var h = 0;
            [h,k] while (h<k) {
                [updateParam,s,h,p,matchCell,plannedKey,k,at,a,compareReads] if (updateParam[s*16+h]==p &&
                    matchCell(plannedKey[k],plannedKey[h],at) &&
                    !compareReads(plannedKey[k],plannedKey[h],"!=",at,a,0)) {
                    [issue,at,parameter,p] issue(at,"update-overlap",parameter[p]);
                }
                [h] h = h+1;
            }
        } else {
            [updateValue,u] var b = updateValue[u];
            // Prefer an established equality. Only restart with branch
            // splitting after every row in the saved history missed.
            [updateHead,p,start] var id = updateHead[p-start];
            [id] while (id>0) {
                [stores,storeIndex,id] var entry = stores[storeIndex(id)];
                [storeStep,id,updateHead,p,start,entry,matchCell,historyFirst,plannedKey,k,at,a,compareReads]
                    id = storeStep(id,updateHead[p-start],entry,
                        id>32768 ? matchCell(historyFirst(entry),plannedKey[k],at) :
                        compareReads(historyFirst(entry),plannedKey[k],"==",at,a,0));
            }
            [id] if (!id) { [issue,at,parameter,p] issue(at,"update-index",parameter[p]); }
            [compareReads,id,plannedValue,k,loc,b] if (!compareReads(-id,plannedValue[k],"==",loc[b],b,0)) {
                [issue,loc,b,parameter,p] issue(loc[b],"update-value",parameter[p]);
            }
        }
        [pass] pass = pass+1;
    }
    [] return 0;
}

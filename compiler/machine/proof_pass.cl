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

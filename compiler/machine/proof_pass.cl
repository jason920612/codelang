// Every checked definition keeps its global ID and rank. A batch is the
// half-open schedule slice [prior,last), containing IDs in (prior,last].
// The table of ranks is initially empty. Once occupied, a slot cannot
// advance the cursor twice, even in different modules or on a cache hit.
intent ProofCandidate(oldRank:0..1408, done:0..1408, candidate:0..1408,
                      prior:0..1408, last:0..1408, visitState:-1..65535) -> 0..1408 {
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
intent ProofAdmission(rankCell[1]:0..1408, consumed[1]:0..1408, candidate:0..1408,
                      prior:0..1408, last:0..1408, visitState:-1..65535, site[3]:0..129048577) -> 0..1408 {
    uses [ProofCandidate];
    updates rankCell[0] = (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? consumed[0]+1 : rankCell[0]);
    updates consumed[0] = (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? consumed[0]+1 : consumed[0]);
    updates site[0] = 0;
    ensures result == (prior<=consumed[0] && consumed[0]<last && prior<candidate &&
        candidate<=last && visitState== -1 && rankCell[0]==0 ? candidate : 0)
        && (result==0 || (result>prior && result<=last && rankCell[0]==0 && consumed[0]+1<=last));
}
proc mAdmitProof implements ProofAdmission {
    [mProofCandidate,rankCell,consumed,candidate,prior,last,visitState] var accepted =
        mProofCandidate(rankCell[0],consumed[0],candidate,prior,last,visitState);
    [rankCell,accepted,consumed] rankCell[0] = accepted!=0 ? consumed[0]+1 : rankCell[0];
    [consumed,accepted] consumed[0] = accepted!=0 ? consumed[0]+1 : consumed[0];
    [site] site[0] = 0;
    [accepted] return accepted;
}

// No gap between batches. A zero-length batch still has to match both
// cursors. In particular a missing last row cannot end the pass early.
intent ProofRange(prior:0..1408, last:0..1408, total:0..1408,
                  filled:0..1408, consumed:0..1408) -> 0..1 {
    uses [];
    ensures result == (prior<=last && last<=total && filled==last && consumed==prior ? 1 : 0);
}
fn mProofRange implements ProofRange {
    return [prior,last,total,filled,consumed] = prior>last || last>total || filled!=last || consumed!=prior ? 0 : 1;
}

// Binding and scheduling must agree with the declaration used to plan
// code reachability. Do not accept a later or still unprocessed provider.
intent ProofDependency(providerRank:0..1408, done:0..1408,
                       needCaller:0..1, needProvider:0..1,
                       declared:0..1408, bound:0..1408, allowCycle:0..1) -> 0..1 {
    uses [];
    ensures result==((allowCycle==1 || providerRank>0 && providerRank<=done) && needProvider>=needCaller &&
        declared==bound && bound>0 ? 1 : 0);
}
fn mProofDependency implements ProofDependency {
    return [allowCycle,providerRank,done,needProvider,needCaller,declared,bound] = (allowCycle==1 || providerRank>0 && providerRank<=done) && needProvider>=needCaller && declared==bound && bound>0 ? 1 : 0;
}

// Reject leading zeroes and non-decimal input. The guard keeps every
// intermediate inside the same bound as the original proof counter.
intent ProofBudgetDigit(prior:0..10000000, ch:0..255) -> -1..10000000 {
    uses [];
    ensures result==(ch<48 || ch>57 || prior==0 && ch==48 || prior*10+ch-48>10000000 ?
        -1 : prior*10+ch-48);
}
proc mBudgetDigit implements ProofBudgetDigit {
    [ch,prior] if (ch<48 || ch>57 || prior==0 && ch==48) { [] return -1; }
    [prior,ch] var value = prior*10+ch-48;
    [value] return value>10000000 ? -1 : value;
}

// Reserve the unused prefix of the normal meter. No change to the
// charging rule or the packed cache format. A zero request preserves
// the single shared meter across all batches.
intent ProofBudgetStart(meter[1]:0..10000000, requested:0..10000000) -> 0..10000000 {
    uses [];
    updates meter[0] = requested==0 ? meter[0] : 10000000-requested;
    ensures result==(requested==0 ? meter[0] : 10000000-requested);
}
proc mBudgetStart implements ProofBudgetStart {
    [requested,meter] meter[0] = requested==0 ? meter[0] : 10000000-requested;
    [meter] return meter[0];
}

// A cache hit has the same charge as a new proof. A rejected charge
// is not counted. Return the cost of this function or its entire scope.
intent ProofCost(meter:0..10000000, initial:0..10000000, requested:0..10000000, scope:0..1) -> 0..10000000 {
    uses [];
    requires meter>=initial && (requested==0 || initial+requested>=10000000);
    ensures result==(scope==0 ? meter-initial : requested==0 ? meter : meter+requested-10000000);
}
proc mProofCost implements ProofCost {
    [scope] if (scope==0) { [meter,initial] return meter-initial; }
    [requested] if (requested==0) { [meter] return meter; }
    [meter,requested] return meter+requested-10000000;
}

intent ProofCostLabel(owner:string, name:string, status:0..3) -> string {
    uses [];
    requires #owner<=63 && #name<=63;
    ensures result=="proof-cost module="+(owner=="" ? "-" : owner)+" function="+name+
        (status==0 ? " kind=fresh" : status==1 ? " kind=cache" : status==2 ? " kind=failed" : " kind=cache-denied")+" steps=";
}
fn mProofCostLabel implements ProofCostLabel {
    return [owner,name,status] = "proof-cost module="+(owner=="" ? "-" : owner)+" function="+name+
        (status==0 ? " kind=fresh" : status==1 ? " kind=cache" : status==2 ? " kind=failed" : " kind=cache-denied")+" steps=";
}

// A trial maps at most 16 distinct indices per dynamic view. Only the
// counter is reset between trials. Clear the next slot before exposing it.
intent TrialAddress<i64>(param:0..7, index:-9223372036854775808..9223372036854775807,
        length:0..1048576) -> -1..1136 {
    uses [];
    ensures result==(index<0 || index>=length ? -1 : 1024+param*16);
}
proc trialAddress implements TrialAddress {
    [index,length,param] return index<0 || index>=length ? -1 : 1024+param*16;
}
intent TrialAppend(used[1]:0..16, dest[1]:0..131071) -> 0..0 {
    uses [];
    requires used[0]<16;
    updates used[0]=used[0]+1;
    updates dest[0]=0;
    ensures result==0;
}
proc trialAppend implements TrialAppend {
    [used] used[0]=used[0]+1;
    [dest] dest[0]=0;
    [] return 0;
}

intent SolveExtreme(sol[1]:-1..131071, sides[8]:0..2, arms[8]:0..7, amount:0..8) -> 0..0 {
    uses [ProjectSides,CommonExtreme];
    requires amount==0 || amount>=2;
    updates arms[0] = sol[0]==0 && amount!=0 ? sides[arms[0]] : arms[0];
    updates arms[1] = sol[0]==0 && amount!=0 ? sides[arms[1]] : arms[1];
    updates arms[2] = sol[0]==0 && amount!=0 ? sides[arms[2]] : arms[2];
    updates arms[3] = sol[0]==0 && amount!=0 ? sides[arms[3]] : arms[3];
    updates arms[4] = sol[0]==0 && amount!=0 ? sides[arms[4]] : arms[4];
    updates arms[5] = sol[0]==0 && amount!=0 ? sides[arms[5]] : arms[5];
    updates arms[6] = sol[0]==0 && amount!=0 ? sides[arms[6]] : arms[6];
    updates arms[7] = sol[0]==0 && amount!=0 ? sides[arms[7]] : arms[7];
    updates sol[0] = sol[0]==0 && amount!=0 ? (
        sides[arms[0]]!=0 && (sides[arms[1]]-sides[arms[0]])*(sides[arms[1]]-sides[arms[0]])+
        (amount>=3 ? (sides[arms[2]]-sides[arms[0]])*(sides[arms[2]]-sides[arms[0]]) : 0)+
        (amount>=4 ? (sides[arms[3]]-sides[arms[0]])*(sides[arms[3]]-sides[arms[0]]) : 0)+
        (amount>=5 ? (sides[arms[4]]-sides[arms[0]])*(sides[arms[4]]-sides[arms[0]]) : 0)+
        (amount>=6 ? (sides[arms[5]]-sides[arms[0]])*(sides[arms[5]]-sides[arms[0]]) : 0)+
        (amount>=7 ? (sides[arms[6]]-sides[arms[0]])*(sides[arms[6]]-sides[arms[0]]) : 0)+
        (amount>=8 ? (sides[arms[7]]-sides[arms[0]])*(sides[arms[7]]-sides[arms[0]]) : 0)==0 ? -1 : 0) : sol[0];
    ensures result==0;
}
proc mSolveExtreme implements SolveExtreme {
    [sol,amount] if (sol[0]==0 && amount!=0) {
        [projectSides,sides,arms] var unused: 0..0 = projectSides(sides,arms);
        [] var p[8]: 0..2 = 0;
        [p,arms] p[0] = arms[0]; [p,arms] p[1] = arms[1]; [p,arms] p[2] = arms[2]; [p,arms] p[3] = arms[3];
        [p,arms] p[4] = arms[4]; [p,arms] p[5] = arms[5]; [p,arms] p[6] = arms[6]; [p,arms] p[7] = arms[7];
        [sol,commonExtreme,p,amount] sol[0] = commonExtreme(p,amount);
        [unused] return unused;
    }
    [arms] arms[0] = arms[0]; [arms] arms[1] = arms[1]; [arms] arms[2] = arms[2]; [arms] arms[3] = arms[3];
    [arms] arms[4] = arms[4]; [arms] arms[5] = arms[5]; [arms] arms[6] = arms[6]; [arms] arms[7] = arms[7];
    [sol] sol[0] = sol[0];
    [] return 0;
}

intent ProofBegin(sol[1]:-1..131071, hasEffect:0..65535,
                  site[3]:0..129048577, line:0..129048577,
                  start[1]:0..10000000, meter[1]:0..10000000, hits:0..1408) -> 0..1408 {
    uses [];
    updates sol[0] = sol[0]==0 && hasEffect!=0 ? -1 : sol[0];
    updates site[0] = line;
    updates start[0] = meter[0];
    ensures result==hits;
}
proc mProofBegin implements ProofBegin {
    [sol,hasEffect] sol[0] = sol[0]==0 && hasEffect!=0 ? -1 : sol[0];
    [site,line] site[0] = line;
    [start,meter] start[0] = meter[0];
    [hits] return hits;
}

buffer incremental[1]: 0..1;
buffer codeHits[1]: 0..2147483647;
buffer emitted[1]: 0..2147483647;

buffer mProofRank[1409];
buffer mProofProgress[1];
// Active source location, uncharged cost of a denied hit and failure code.
buffer mProofSite[3];

unverified proc verify(prior,last) uses [mSolveExtreme,effectList,mProofBegin,divergesFn,mLive,mLinkId,mLinkSlot,mBudgetStart,mFlags,steps,mProofSite,proofStart,proofHits,fnLine,reportProcs,mProofRange,nf,scheduled,mProofProgress,error,schedule,mProofCandidate,mProofRank,state,currentFn,spec,uses,edge,impl,seen,mProofDependency,reached,intentIndex,exempt,warn,fnName,extremeCount,resetExtreme,resultSides,pendingArms,solution,reducedFormula,post,retSlot,arity,nodeCount,incremental,reuseProof,verifyOne,mAdmitProof] {
    [mProofRange,prior,last,nf,scheduled,mProofProgress] if (!mProofRange(prior,last,nf[0],scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    [mBudgetStart,steps,mFlags] mBudgetStart(steps,mFlags[19]);
    [] var imported = 1;
    [mProofProgress,last,imported,mLive] while (imported<=mLive[0] || mProofProgress[0]<last) {
        [imported,mLive] var restore = imported<=mLive[0];
        [imported] var f = imported;
        [restore] if (!restore) {
            [schedule,mProofProgress] var id = schedule[mProofProgress[0]];
            [mProofCandidate,mProofRank,id,mProofProgress,prior,last,state] f =
                mProofCandidate(mProofRank[id],mProofProgress[0],id,prior,last,state[id]);
        }
        [f] if (!f) { [error] error("module-order"); }
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        [restore,uses,s] var d = restore ? 0 : uses[s];
        [edge,d] while (edge[d]) {
            [impl,seen,d] var g = impl[seen[d]];
            [mProofDependency,mProofRank,g,mProofProgress,reached,f,intentIndex,edge,d,seen,divergesFn,s] if (!mProofDependency(
                mProofRank[g],mProofProgress[0],reached[f],reached[g],intentIndex[edge[d]],seen[d],divergesFn[s])) {
                [error] error("module-order");
            }
            [d] d = d+1;
        }
        [exempt,f] if (exempt[f]) { [warn,fnName,f] if (warn("warning: unverified ") || warn(fnName[f]) || warn("\n")) {} }
        else {
            [extremeCount] extremeCount[0] = 0;
            [resetExtreme,resultSides,pendingArms] resetExtreme(resultSides,pendingArms);
            [solution,f,reducedFormula,post,s,retSlot,arity,nodeCount] solution[f] =
                reducedFormula(post[s],s,retSlot(arity[f],nodeCount[f]));
            [mSolveExtreme,solution,f,resultSides,pendingArms,extremeCount]
                mSolveExtreme(solution[f,1],resultSides,pendingArms,extremeCount[0]);
        }
        [restore] if (restore) { [imported] imported = imported+1; }
        else {
            [mProofBegin,solution,f,effectList,s,mProofSite,fnLine,proofStart,steps,proofHits] var hitsBefore =
                mProofBegin(solution[f,1],effectList[s],mProofSite,fnLine[f],proofStart,steps,proofHits[0]);
            [incremental] if (incremental[0]) {
                [mLinkSlot,mLinkId,f] mLinkSlot[0] = mLinkId(f,mLinkSlot[f]);
                [reuseProof,f,s] reuseProof(f,s);
            }
            else { [verifyOne,f,s] verifyOne(f,s); }
            [mFlags] if (mFlags[18]) { [reportProcs,proofHits,hitsBefore] reportProcs(4+(proofHits[0]!=hitsBefore)); }
            [mAdmitProof,mProofRank,f,mProofProgress,prior,last,state,mProofSite] var committed =
                mAdmitProof(mProofRank[f,1],mProofProgress,f,prior,last,state[f],mProofSite);
            [committed,f] if (committed!=f) { [error] error("module-order"); }
        }
    }
    [currentFn] currentFn[0] = 0;
    [] return 0;
}

// Incremental state is optional. All names, types and edges are checked
// before lookup. Only successful requests publish a complete snapshot.
// Zero means changed or not yet checked. Only a confirmed match can
// enable reuse in a direct caller.
buffer interfaceMatch[1409];
buffer proofHits[1];

// Contract and proof records always move together. A caller depends only
// on the contracts it actually imports, never on their internal proofs.
unverified proc reuseProof(f,s) uses [mProofSite,mEventId,mEventPolicy,put,fnName,capture,finish,interfaceMatch,cacheGet,cachePut,uses,edge,seen,intentName,nextImport,showSource,number,paths,steps,restoreProof,error,proofHits,warn,verifyOne,num,packProof,proofStart] {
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
    [decision] if (decision<0) { [mProofSite,packed] mProofSite[1] = packed%10000001; [error] error("proof-budget"); }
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
unverified proc proveUpdate(s) uses [op,target,mEventGuard,mEventId,currentFn,pre,lo,symbolic,intentName,parameterRow,matchCell,updateSize,updateCount,updateHead,lastStore,finishWrites,remainingWrites,issue,intentLine,parameter,applyUpdate,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,updateCheck,nextUpdateCheck,updateRow,storeIndex,storeStep,historyFirst,stores,plannedValue] {
    [updateSize,s] var total = updateSize[s];
    [total] if (!total) { [] return 0; }
    // A whole-slice loop is certified by checkUnits and the ordinary
    // induction step. Its exit has no single-cell write obligation.
    [op,updateIndex,s,target] if (op[updateIndex[s*16]]=="id" && target[updateIndex[s*16]]) { [] return 0; }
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
    [] var pass = 16;
    [pass,total] while (pass/16<=total) {
        [pass] var h = pass%16;
        [updateCheck,s,pass,h,total] var u = updateCheck(s,pass/16,h,total);
        [u] var k = u%16;
        [updateParam,u] var p = updateParam[u];
        [updateIndex,u] var a = updateIndex[u];
        [loc,a] var at = loc[a];
        [pass,total] if (pass/16<total) {
            [updateParam,updateRow,s,h,p,matchCell,plannedKey,k,at,a,compareReads] if (updateParam[updateRow(s,h)]==p &&
                matchCell(plannedKey[k],plannedKey[h],at) &&
                !compareReads(plannedKey[k],plannedKey[h],"!=",at,a,0)) {
                [issue,at,parameter,p] issue(at,"update-overlap",parameter[p]);
            }
        } else {
            [updateValue,u] var b = updateValue[u];
            // Prefer an established equality. Only restart with branch
            // splitting after every row in the saved history missed.
            // The cursor already contains the head for a possible retry.
            [updateHead,p] var id = updateHead[p%8];
            [id] while (id>0) {
                [stores,storeIndex,id] var entry = stores[storeIndex(id)];
                [storeStep,id,storeIndex,entry,matchCell,historyFirst,plannedKey,k,at,a,compareReads]
                    id = storeStep(id/32768,storeIndex(id),entry,
                        id>32768 ? matchCell(historyFirst(entry),plannedKey[k],at) :
                        compareReads(historyFirst(entry),plannedKey[k],"==",at,a,0));
            }
            [id] if (!id) { [issue,at,parameter,p] issue(at,"update-index",parameter[p]); }
            [compareReads,id,plannedValue,k,loc,b] if (!compareReads(-id,plannedValue[k],"==",loc[b],b,0)) {
                [issue,loc,b,parameter,p] issue(loc[b],"update-value",parameter[p]);
            }
        }
        [nextUpdateCheck,pass,h] pass = nextUpdateCheck(pass/16,h);
    }
    [] return 0;
}

// Before a proof can certify an implementation, its entry domain must
// contain at least one actual input. A reference to an array consumes no
// coordinate. Each fresh cell read by the guard may introduce one.
// Negative sources encode scalar parameters. Positive sources are reads.
buffer collecting[1];
buffer axisRow[16];
buffer axisSource[16];
buffer axisKey[16];
buffer axisBase[16];
buffer axisCeil[16];
buffer axisSample[16];
buffer chosenCell[1152];

// Evaluate just the guard with concrete arguments, using the interpreter's
// operand order and integer semantics. No path facts or symbolic reads are
// consulted. All reads of the same concrete address use the first value,
// including when two symbolic indices turn out to coincide.
// A trial can follow a short-circuit arm not yet checked symbolically.
// Return success separately from the computed value. Discard an invalid
// trial and let the symbolic pass diagnose the offending source expression.
unverified proc evaluateGuard(e) uses [realExpr,realCast,freshOwner,heapResult,spec,currentFn,trialAddress,trialAppend,lengthSlot,lengthName,mProofSite,loc,realOperator,realApply,realNone,byte,spanFits,env,argumentSlot,slot,joinedSize,len,chargeSteps,steps,error,op,nextOperand,count,evaluateGuard,child,evalValue,sampleCell,sampleAddress,firstSample,sampleAxis,target,extent,chosenCell,axes,axisSource,axisSample,varLo,varHi,applyValue,activeWidth,mathOp,tryArithmetic] {
    [mProofSite,loc,e] mProofSite[0] = loc[e];
    [chargeSteps,steps] var charged = chargeSteps(steps,1);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [op,e] var k = op[e];
    [k] if (k=="call") { [error] error("contract"); }
    [] var resumeAt = 0;
    [resumeAt] while (resumeAt>=0) {
        [nextOperand,count,e,resumeAt,k,evalValue,child] resumeAt = nextOperand(count[e],resumeAt,k=="?:",
            resumeAt && evalValue[child[e*8]],k=="&&",k=="||");
        [resumeAt] if (resumeAt>=0) {
            [evaluateGuard,child,e,resumeAt] if (!evaluateGuard(child[e*8+resumeAt])) { [] return 0; }
            [resumeAt] resumeAt = resumeAt+1;
        }
    }
    [k,spanFits,evalValue,child,e,len,env,argumentSlot,slot] if (k=="span" &&
        !spanFits(evalValue[child[e*8]],evalValue[child[e*8+1]],len(env[argumentSlot(64,slot[e])]))) { [] return 0; }
    [k] if (k=="at") {
        [target,e] var d = target[e];
        [evalValue,child,e] var index = evalValue[child[e*8]];
        [env,argumentSlot,slot,e] var base = env[argumentSlot(64,slot[e])];
        [] var address = 0;
        [lengthName,d] if (lengthName[d]) {
            [trialAddress,slot,e,index,env,argumentSlot,lengthSlot,d] var first =
                trialAddress(slot[e],index,env[argumentSlot(64,lengthSlot[d])]);
            [first] if (first<0) { [] return 0; }
            [freshOwner,d,heapResult,spec,currentFn] if (freshOwner(d,heapResult[spec[currentFn[0]]])) {
                [evalValue,e] evalValue[e]=0;
                [] return 1;
            }
            [chosenCell,base] var used = chosenCell[base];
            [] var pos = 0;
            [pos,used,evalValue,child,chosenCell,first,index] while (pos<used &&
                evalValue[child[chosenCell[first+pos]*8]]!=index) { [pos] pos = pos+1; }
            [pos] if (pos==16) { [] return 0; }
            [first,pos] address = first+pos;
            [pos,used] if (pos==used) { [trialAppend,chosenCell,base,address] trialAppend(chosenCell[base,1],chosenCell[address,1]); }
        } else { [sampleAddress,base,extent,d,index] address = sampleAddress(base,extent[d],index); }
        [address] if (address== -2) {
            [evalValue,e,byte,base,index] evalValue[e] = byte(base,index);
            [evalValue,e] return evalValue[e]!=0;
        }
        [address] if (address<0) { [] return 0; }
        [chosenCell,address] var earlier = chosenCell[address];
        [sampleAxis,firstSample,axisSource,e,axes] var axis = sampleAxis(firstSample(axisSource,e),axes[0]);
        [sampleCell,chosenCell,address,evalValue,e,axisSample,axis,varLo,d,varHi,earlier] var sampled=
            sampleCell(chosenCell[address,1],evalValue[e,1],axisSample,axis,varLo[d],varHi[d],e,earlier ? evalValue[earlier] : 0);
        // Trial coordinates range over widened keys. Only values on the
        // binary32 grid may witness a nonempty entry domain.
        [sampled,realExpr,e] if (sampled && realExpr[e]==2) {
            [evalValue,e,realApply] evalValue[e]=realApply(16,evalValue[e],0);
        }
        [sampled] return sampled;
    }
    // Floating-point operators evaluate on keys. An invalid trial is discarded.
    [realOperator,realCast,k] var realCode = realOperator(k,1)+realCast(k);
    [realCode] if (realCode) {
        [evalValue,child,e] var left = evalValue[child[e*8]];
        [realCode,left,evalValue,child,e] var right = realCode>=5 && realCode<=10 || realCode>=15 ? left : evalValue[child[e*8+1]];
        [realCode,right] if ((realCode==4 || realCode==14) && !right) { [] return 0; }
        [realApply,realCode,left,right] var folded = realApply(realCode,left,right);
        [folded,realNone] if (folded==realNone()) { [] return 0; }
        [evalValue,e,folded] evalValue[e] = folded;
        [] return 1;
    }
    // Text addition uses the string interpreter. All integer operators
    // share one checked evaluator, with unary minus encoded as 0-x.
    [k,slot,e,mathOp] var code = k=="+" && slot[e]==3 ? 0 : mathOp(k);
    [k,code,joinedSize,len,evalValue,child,e] if (k=="+" && !code &&
        joinedSize(len(evalValue[child[e*8]]),len(evalValue[child[e*8+1]]))<0) { [] return 0; }
    // A valid i64 operation may still overflow the narrow result.
    [evalValue,e] var prior = evalValue[e];
    [code] if (code) {
        [tryArithmetic,evalValue,e,code,k,child,activeWidth] var valid = tryArithmetic(evalValue[e,1],code,
            k=="neg" ? 0 : evalValue[child[e*8]],evalValue[child[e*8+(k!="neg")]],activeWidth[0]);
        [valid] if (!valid) { [] return 0; }
    }
    [code,evalValue,e,applyValue] var value = code ? evalValue[e] : applyValue(e,64);
    [k,realExpr,e] if (k=="id" && realExpr[e]==2) { [realApply,value] value=realApply(16,value,0); }
    [activeWidth,value] if (!activeWidth[0] && (value< -2147483648 || value>2147483647)) {
        [evalValue,e,prior] evalValue[e] = prior;
        [] return 0;
    }
    [evalValue,e,value] evalValue[e] = value;
    [] return 1;
}

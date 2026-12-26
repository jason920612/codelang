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

// Reject leading zeroes and non-decimal input. The guard keeps every
// intermediate inside the same bound as the original proof counter.
intent ProofBudgetDigit(prior:0..1000000, ch:0..255) -> -1..1000000 {
    uses [];
    ensures result==(ch<48 || ch>57 || prior==0 && ch==48 || prior*10+ch-48>1000000 ?
        -1 : prior*10+ch-48);
}
proc mBudgetDigit implements ProofBudgetDigit {
    [ch,prior] if (ch<48 || ch>57 || prior==0 && ch==48) { [] return -1; }
    [prior,ch] var value = prior*10+ch-48;
    [value] return value>1000000 ? -1 : value;
}

// Reserve the unused prefix of the normal meter. No change to the
// charging rule or the packed cache format. A zero request preserves
// the single shared meter across all batches.
intent ProofBudgetStart(meter[1]:0..1000000, requested:0..1000000) -> 0..1000000 {
    uses [];
    updates meter[0] = requested==0 ? meter[0] : 1000000-requested;
    ensures result==(requested==0 ? meter[0] : 1000000-requested);
}
proc mBudgetStart implements ProofBudgetStart {
    [requested,meter] meter[0] = requested==0 ? meter[0] : 1000000-requested;
    [meter] return meter[0];
}

// A cache hit has the same charge as a new proof. A rejected charge
// is not counted. Return the cost of this function or its entire scope.
intent ProofCost(meter:0..1000000, initial:0..1000000, requested:0..1000000, scope:0..1) -> 0..1000000 {
    uses [];
    requires meter>=initial && (requested==0 || initial+requested>=1000000);
    ensures result==(scope==0 ? meter-initial : requested==0 ? meter : meter+requested-1000000);
}
proc mProofCost implements ProofCost {
    [scope] if (scope==0) { [meter,initial] return meter-initial; }
    [requested] if (requested==0) { [meter] return meter; }
    [meter,requested] return meter+requested-1000000;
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

buffer mProofRank[1025];
buffer mProofProgress[1];
// Active source location, uncharged cost of a denied hit and failure code.
buffer mProofSite[3];

unverified proc verify(prior,last) uses [mLive,mLinkId,mLinkSlot,mBudgetStart,mFlags,steps,mProofSite,proofStart,proofHits,fnLine,reportProcs,mProofRange,nf,scheduled,mProofProgress,error,schedule,mProofCandidate,mProofRank,state,currentFn,spec,uses,edge,impl,seen,mProofDependency,reached,intentIndex,exempt,warn,fnName,extremeCount,resetExtreme,resultSides,pendingArms,solution,reducedFormula,post,retSlot,arity,nodeCount,projectSides,commonExtreme,incremental,reuseProof,verifyOne,mAdmitProof] {
    [mProofRange,prior,last,nf,scheduled,mProofProgress] if (!mProofRange(prior,last,nf[0],scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    // resolve calls verify once per request, or once per selected module
    // after its dependency ranks and public access have been checked.
    [mBudgetStart,steps,mFlags] mBudgetStart(steps,mFlags[19]);
    // Imported signatures have a completed rank in this request. Rebuild
    // their result formulas over these local parameter and expression rows.
    [] var imported = 1;
    [mProofProgress,last,imported,mLive] while (imported<=mLive[0] || mProofProgress[0]<last) {
        [imported,mLive] var restore = imported<=mLive[0];
        [schedule,mProofProgress,restore,imported] var id = restore ? imported : schedule[mProofProgress[0]];
        [restore,mProofCandidate,mProofRank,id,mProofProgress,prior,last,state] var f = restore ? id :
            mProofCandidate(mProofRank[id],mProofProgress[0],id,prior,last,state[id]);
        [f] if (!f) { [error] error("module-order"); }
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        [restore,uses,s] var d = restore ? 0 : uses[s];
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
        [restore] if (restore) { [imported] imported = imported+1; }
        else {
            [proofHits] var hitsBefore = proofHits[0];
            [proofStart,steps] proofStart[0] = steps[0];
            [mProofSite,fnLine,f] mProofSite[0] = fnLine[f];
            [incremental] if (incremental[0]) {
                [mLinkSlot,mLinkId,f] mLinkSlot[0] = mLinkId(f,mLinkSlot[f]);
                [reuseProof,f,s] reuseProof(f,s);
            }
            else { [verifyOne,f,s] verifyOne(f,s); }
            [mProofSite] mProofSite[0] = 0;
            [mFlags] if (mFlags[18]) { [reportProcs,proofHits,hitsBefore] reportProcs(4+(proofHits[0]!=hitsBefore)); }
            [mAdmitProof,mProofRank,f,mProofProgress,prior,last,state] var committed =
                mAdmitProof(mProofRank[f,1],mProofProgress,f,prior,last,state[f]);
            [committed,f] if (committed!=f) { [error] error("module-order"); }
        }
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
    [decision] if (decision<0) { [mProofSite,packed] mProofSite[1] = packed%1000001; [error] error("proof-budget"); }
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
unverified proc proveUpdate(s) uses [op,target,mEventGuard,mEventId,currentFn,pre,lo,symbolic,intentName,parameterRow,matchCell,updateSize,updateCount,updateHead,lastStore,finishWrites,remainingWrites,issue,intentLine,parameter,applyUpdate,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,updatePosition,storeIndex,storeStep,historyFirst,stores,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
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

unverified proc verifyOne(f,s) uses [parameterRow,beginProof,proofStart,steps,activeWidth,wide,witness,arity,split,splitSlot,issue,fnLine,loadDomain,low,lower,high,upper,firstBox,cut,extent,checkBox,secondBox,intentLine,intentName] {
    [beginProof,proofStart,activeWidth,witness,steps,wide,s,split,f,splitSlot,arity] var idx =
        beginProof(proofStart,activeWidth,witness,steps[0],wide[s],split[f],splitSlot[f],arity[f]);
    [idx] if (idx == -2) { [issue,fnLine,f,split] issue(fnLine[f],"invalid-proof",split[f]); }
    [loadDomain,low,high,lower,upper,s] loadDomain(low,high,lower[s*8,8],upper[s*8,8]);
    [idx] if (idx>=0) {
        [s,idx] var p = s*8+idx;
        [parameterRow,firstBox,high,idx,low,cut,f,extent,p] var valid = firstBox(high[idx,1],low[idx],cut[f],extent[parameterRow(p)]);
        [valid] if (!valid) {
            [issue,fnLine,f,split] issue(fnLine[f],"invalid-proof",split[f]);
        }
        [checkBox,f] checkBox(f);
        [secondBox,low,idx,high,cut,f,upper,p] secondBox(low[idx,1],high[idx,1],cut[f],upper[p]);
    }
    [checkBox,f] checkBox(f);
    [witness] if (witness[0]!=1) { [issue,intentLine,s,intentName,witness] issue(intentLine[s],witness[0] ? "domain-unproved" : "empty-domain",intentName[s]); }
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
unverified proc evaluateGuard(e) uses [realExpr,singleOperator,realCast,freshOwner,heapResult,spec,currentFn,trialAddress,trialAppend,lengthSlot,lengthName,mProofSite,loc,realOperator,realApply,realNone,byte,spanFits,env,argumentSlot,slot,joinedSize,len,chargeSteps,steps,error,op,nextOperand,count,evaluateGuard,child,evalValue,sampleCell,sampleAddress,firstSample,sampleAxis,target,extent,chosenCell,axes,axisSource,axisSample,varLo,varHi,applyValue,activeWidth,mathOp,tryArithmetic] {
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
    // Binary64 operators evaluate on keys. An invalid trial is discarded.
    [realOperator,realCast,singleOperator,k] var realCode = realOperator(k)+realCast(k)+singleOperator(k);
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

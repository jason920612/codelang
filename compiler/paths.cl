// The bound child already identifies each written array. Only the
// statement of the fully checked root call needs a separate link.
unverified proc bindWriteCall(e,s) uses [parameterRow,formalPosition,writeContext,loanCount,accessState,slot,op,writeCount,writeRoot,rhs,issue,loc,val,inputs,updateCount,child,outputAccess,wholeConflict,varLo,varHi,extent,target,writeSite] {
    [writeContext,writeCount,s,writeRoot,rhs,e] var i = writeContext(writeCount[s],writeRoot[0],rhs[writeRoot[0]],e);
    [i] if (i<=0) { [i,issue,loc,e,val] return i ? issue(loc[e],"update-context",val[e]) : 0; }
    [s] var p = s*8;
    [p,s,inputs] while (p<s*8+inputs[s]) {
        [updateCount,p] if (updateCount[p]) {
            [child,e,p] var argNode = child[e*8+p%8];
            [target,argNode] var d = target[argNode];
            [outputAccess,loanCount,d,updateCount,formalPosition,accessState,slot,argNode,varLo,varHi,parameterRow,p] var allowed =
                outputAccess(loanCount,d,updateCount[formalPosition(d)],accessState[slot[argNode]],
                    varLo[d],varHi[d],varLo[parameterRow(p)],varHi[parameterRow(p)]);
            [allowed] if (allowed!=1) {
                [issue,loc,allowed,e,argNode,val] issue(loc[allowed ? e : argNode],allowed ? "array-range" : "read-only",val[argNode]);
            }
            [] var h = 0;
            [h,inputs,s] while (h<inputs[s]) {
                [wholeConflict,p,h,extent,parameterRow,s,d,target,child,e,op,argNode] if (wholeConflict(
                    p%8,h,extent[parameterRow(s*8+h)],d,target[child[e*8+h]],op[argNode],op[child[e*8+h]])) {
                    [issue,loc,e,val,argNode] issue(loc[e],"update-alias",val[argNode]);
                }
                [h] h = h+1;
            }
        }
        [p] p = p+1;
    }
    [writeSite,e,i] writeSite[e] = i;
    [] return 0;
}

// The implementation has produced a legal result on this path. Substitute
// an independent arbitrary result, keeping the very same inputs and path
// facts. Every path satisfying the postcondition must force equality.
// A definition independent of result or a singleton range already does.
unverified proc proveUnique(f,s,actual) uses [formKind,formB,choiceCount,choiceRow,groupRow,choiceRows,groupOffset,opposingBound,formA,readCount,resolveRead,readSlot,identity,snapshotCell,readOwner,readIndex,readHead,opaque,knownOrder,hi,multiResult,outLo,outHi,solution,retSlot,arity,nodeCount,interval,env,lo,symbolic,post,loc,add,inRange,issue,intentName] {
    [multiResult,s,outLo,outHi,solution,f] if (multiResult[s] || outLo[s]==outHi[s] || solution[f]) { [] return 0; }
    [retSlot,arity,f,nodeCount] var idx = retSlot(arity[f],nodeCount[f]);
    [interval,outLo,s,outHi] var other = interval(outLo[s],outHi[s],1);
    [env,idx,other] env[idx] = other;
    [lo,symbolic,post,s] var accepts = lo[symbolic(post[s],0,0)];
    [env,idx,actual] env[idx] = actual;
    [accepts] if (accepts) {
        [loc,post,s] var at = loc[post[s]];
        // Align a saved read with the earliest equal cell now known to the
        // postcondition. Never substitute a newer version of that cell.
        [resolveRead,actual,at] actual = resolveRead(actual,at,0);
        [readSlot,formA,identity,actual,readCount] var readId = readSlot(formA[identity[actual]],readCount[0]);
        [readId] if (readId>0) {
            [snapshotCell,readOwner,readId,readIndex,readHead,at] actual = snapshotCell(readOwner[readId],readIndex[readId],readHead[readId],at);
        }
        // A chain of equalities can identify the candidate even when its
        // difference from the implementation has several independent axes.
        // A shorter strict path can coexist with a longer equality on
        // an infeasible branch. Check equality alone before rejecting.
        [knownOrder,other,actual] var prior = knownOrder(other,actual,0);
        [prior,knownOrder,other,actual] if (prior==0 || knownOrder(other,actual,1)==0) { [] return 0; }
        [identity,actual] var targetRow = identity[actual];
        [formKind,targetRow] if (formKind[targetRow]=="choice") {
            [formA,targetRow] var tag = formA[targetRow];
            [formB,targetRow] var payload = formB[targetRow];
            [choiceCount,tag,payload] var options = choiceCount(tag,payload);
            [] var covered = 0;
            [] var matched = 1;
            [covered,options,matched] while (covered<options && matched) {
                [options,choiceRow,targetRow,tag,payload,covered,groupRow,choiceRows,groupOffset] var candidate =
                    options==2 ? choiceRow(targetRow,tag,payload,covered) :
                    groupRow(choiceRows[groupOffset(tag),8],targetRow,options,covered);
                [opposingBound,prior,knownOrder,other,candidate] matched =
                    opposingBound(prior,knownOrder(other,candidate,0));
                [covered] covered = covered+1;
            }
            [matched] if (matched) { [] return 0; }
        }
        [opaque,other,actual] if (opaque[other] || opaque[actual]) {
            [issue,at,intentName,s] return issue(at,"intent-uniqueness-unproved",intentName[s]);
        }
        [add,other,actual,at] var diff = add(other,actual,-1,at);
        // A contradictory combination of signs has no candidate value.
        [inRange,diff,lo,hi] if (inRange(diff,0,0) || lo[diff]>hi[diff]) { [] return 0; }
        [issue,at,intentName,s] issue(at,"intent-uniqueness-unproved",intentName[s]);
    }
    [] return 0;
}
// Mode 2 proves a fixed input on this path. The trial modes +1 and -1
// combine rows, mode 0 solves both. Only trials may substitute fixed axes.
unverified proc projectEquations(a,b,k,n) uses [chargeSteps,steps,error,opaque,origin,delta,equationColumn,axisRow,basisWidth,top,identity,axisMin,axisMax,axisOffset,witnessProduct,witnessDifference,witnessOffset,pinCoordinate,forcedInput,lo,hi,narrow,residualRow] {
    [k] var proof = k==2;
    [proof,opaque,a,b] if (proof && (opaque[a] || opaque[b])) { [] return 0; }
    [chargeSteps,steps,proof,n] var charged = chargeSteps(steps,proof ? 33 : n+1);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [proof,k] var blend = proof ? 0 : k;
    [origin,b] var v = origin[b];
    [origin,a,blend,v] var u = origin[a]+blend*v;
    [] var used = 0;
    [] var j = 0;
    [j,proof,n] while (j<(proof ? 16 : n)) {
        [delta,a,j,blend,b] var left = delta[a*16+j]+blend*delta[b*16+j];
        [blend,delta,b,j] var right = blend ? 0 : delta[b*16+j];
        [left,right] if (left || right) {
            [axisRow,j] var rowId = axisRow[j];
            [proof,delta,rowId,j,n,basisWidth,top,opaque,identity,origin] var width = !proof ? delta[rowId*16+j] : j>=n ? 0 :
                basisWidth(rowId,top[0],opaque[rowId],identity[rowId],origin[rowId],delta[rowId*16,16],delta[rowId*16+j]);
            [width,left,right] if (width<=0 || left%width || right%width) { [] return 0; }
            [proof,axisMin,j,axisMax] if (!proof && axisMin[j]==axisMax[j]) {
                [u,left,width,axisMin,j] u = u+left/width*axisMin[j];
                [v,right,width,axisMin,j] v = v+right/width*axisMin[j];
            } else {
                [blend,used] if (blend && used) { [] return -1; }
                [equationColumn,residualRow,used,j,n,left,width,right] used =
                    equationColumn(residualRow[used*3,3],used,j,n,left/width,right/width);
                [used] if (used==3) { [] return 0; }
            }
        }
        [j] j = j+1;
    }
    [used,blend,a,b] if (used!=(blend || a==b ? 1 : 2)) { [] return 0; }
    // Columns occupy disjoint triples (axis, first slope, second slope).
    // The single-column divisor is ax. For a pair form both numerators
    // before replacing ax with the determinant.
    [residualRow] var divisor = residualRow[1];
    [u] var first = -u;
    [] var second = 0;
    [used] if (used==2) {
        [residualRow] var bx = residualRow[2];
        [residualRow] var ay = residualRow[4];
        [residualRow] var by = residualRow[5];
        [witnessDifference,witnessProduct,ay,v,by,u] first =
            witnessDifference(witnessProduct(ay,v),witnessProduct(by,u));
        [witnessDifference,witnessProduct,bx,u,divisor,v] second =
            witnessDifference(witnessProduct(bx,u),witnessProduct(divisor,v));
        [witnessDifference,witnessProduct,divisor,by,ay,bx] divisor =
            witnessDifference(witnessProduct(divisor,by),witnessProduct(ay,bx));
    }
    // Validate both answers before committing either one. The two rows
    // are distinct since each basis vector has just one nonzero column.
    [used] var commit = used==1;
    [commit] while (commit<2) {
        [] j = 0;
        [j,used] while (j<used) {
            [residualRow,j] var axis = residualRow[j*3];
            [witnessOffset,j,second,first,divisor] var value = witnessOffset(j ? second : first,divisor);
            [proof] if (proof) {
                [axisRow,axis] var axisId = axisRow[axis];
                [forcedInput,origin,axisId,delta,axis,value,lo,hi] value = forcedInput(origin[axisId],delta[axisId*16+axis],value,lo[axisId],hi[axisId]);
                [value] if (value== -9223372036854775808) { [] return 0; }
                [commit] if (commit) { [narrow,lo,axisId,hi,value] narrow(lo[axisId,1],hi[axisId,1],value,value); }
            } else {
                [value,axisMin,axis,axisMax] if (value<axisMin[axis] || value>axisMax[axis]) { [] return 0; }
                [commit] if (commit) { [pinCoordinate,axisMin,axis,axisMax,axisOffset,value] pinCoordinate(axisMin[axis,1],axisMax[axis,1],axisOffset[axis,1],value); }
            }
            [j] j = j+1;
        }
        [commit] commit = commit+1;
    }
    [] return 1;
}

unverified proc checkPath(f,s,byDefinition) uses [parameterRow,paramUnit,storeRow,equationFact,projectEquations,choiceKind,direction,choiceGroups,dataSlot,orderCount,regionCount,disjointCount,lastStore,beginWrites,remainingWrites,updateCount,proveUpdate,propagateEntry,intentLine,termCount,interval,entryAxis,axisRow,axisSource,axisKey,collecting,entryWitness,proveUnique,extent,viewCells,readCount,paths,issue,fnLine,top,nextFrame,corner,facts,resetPath,axes,body,proveBlock,arity,low,high,env,pre,lo,symbolic,witness,nodeCount,order,nodeExpr,retSlot,inRange,outLo,outHi,fnName,exempt,post,warn,parameter,warnNum,loc,intentName] {
    [storeRow,paths,f] var pathId = storeRow(paths[f,1],1024);
    [pathId] if (!pathId) { [issue,fnLine,f] issue(fnLine[f],"budget","paths"); }
    [resetPath,top,termCount,orderCount,choiceGroups,readCount,regionCount,disjointCount,axes]
        resetPath(top,termCount,orderCount,choiceGroups,readCount,regionCount,disjointCount,axes);
    [nextFrame] nextFrame[0] = 64;
    [corner] corner[0] = 1;
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [parameterRow,s,j] var descriptor = parameterRow(s*8+j);
        [extent,descriptor] if (extent[descriptor]) {
            [beginWrites,lastStore,descriptor,remainingWrites,j,updateCount,s] beginWrites(
                lastStore[descriptor,1],remainingWrites[j,1],updateCount[s*8+j]);
            [env,j,descriptor] env[j] = descriptor;
        }
        else {
            [axes] var axis = axes[0];
            [interval,low,j,high] var v = interval(low[j],high[j],1);
            [entryAxis,axisRow,axisSource,axisKey,axis,v,j] var nextAxis = entryAxis(axisRow,axisSource,axisKey,axis,v,-1-j,0);
            [axes,nextAxis] axes[0] = nextAxis;
            [env,j,v] env[j] = v;
        }
        [j] j = j+1;
    }
    [pre,s] if (pre[s]) {
        [collecting] collecting[0] = 1;
        [lo,symbolic,pre,s] var accepts = lo[symbolic(pre[s],0,1)];
        [collecting] collecting[0] = 0;
        [accepts] if (!accepts) { [] return 0; }
        [propagateEntry,axes,intentLine,s] if (propagateEntry(axes[0],intentLine[s])) { [] return 0; }
    }
    [witness] if (witness[0]!=1) {
        [top] var scratchStart = top[0];
        [witness,pre,s,entryWitness,axes] witness[0] = (!pre[s] || entryWitness(axes[0],s)) ? 1 : -1;
        [top,scratchStart] top[0] = scratchStart;
    }
    // Existence may have been established on an earlier path. A proof
    // about every input has to be reconstructed on each accepted path.
    [] var factId = 1;
    [factId,facts,axes] while (factId<=facts[0] && axes[0]) {
        [equationFact,choiceKind,direction,factId] if (equationFact(choiceKind[factId],direction[factId])) {
            [factId] var otherId = factId;
            [otherId,facts] while (otherId<=facts[0]) {
                [equationFact,choiceKind,direction,otherId] if (equationFact(choiceKind[otherId],direction[otherId])) {
                    [projectEquations,factId,otherId,axes] projectEquations(factId,otherId,2,axes[0]);
                }
                [otherId] otherId = otherId+1;
            }
        }
        [factId] factId = factId+1;
    }
    [viewCells,s] if (viewCells[s]) { [corner] corner[0] = 0; }
    [body,f] if (body[f]) {
        [proveBlock,body,f] var flowOut = proveBlock(body[f]);
        [flowOut] if (flowOut<0) { [] return 0; }
        [flowOut] if (!flowOut) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        [env,arity,f,flowOut] env[arity[f]] = flowOut;
    }
    [body,f,nodeCount] j = body[f] ? nodeCount[f] : 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
        [order,f,j] var n = order[f*32+j];
        [env,dataSlot,arity,f,n,nodeCount,symbolic,nodeExpr] env[dataSlot(0,arity[f],f,n,nodeCount[f])] = symbolic(nodeExpr[n],0,0);
        [j] j = j+1;
    }
    [proveUpdate,s] proveUpdate(s);
    [env,retSlot,arity,f,nodeCount] var out = env[retSlot(arity[f],nodeCount[f])];
    [inRange,out,outLo,s,outHi] if (!inRange(out,outLo[s],outHi[s])) { [issue,fnLine,f,fnName] issue(fnLine[f],"output-range",fnName[f]); }
    [exempt,f,byDefinition] var needsProof = !exempt[f] && !byDefinition;
    [needsProof,lo,symbolic,post,s] if (needsProof && !lo[symbolic(post[s],0,0)]) {
        [corner] if (corner[0]) {
            [warn] warn("counterexample: "); [warn,fnName,f] warn(fnName[f]); [warn] warn("(");
            [] j = 0;
            [j,arity,f] while (j<arity[f]) {
                [j] if (j) { [warn] warn(", "); }
                [warn,parameter,s,j] warn(parameter[s*8+j]); [warn] warn("=");
                // Strings cannot be split. Their lower corner is the empty string.
                [paramUnit,s,j] if (paramUnit[s*8+j]=="$string") { [warn] warn("\"\""); }
                else { [warnNum,low,j] warnNum(low[j]); }
                [j] j = j+1;
            }
            [warn] warn(")\n");
        }
        [issue,loc,post,s,corner,intentName] issue(loc[post[s]],corner[0] ? "postcondition" : "proof-required",intentName[s]);
    }
    [needsProof] if (needsProof) { [proveUnique,f,s,out] proveUnique(f,s,out); }
    [] return 0;
}
unverified proc checkBox(f) uses [returnExpression,action,after,rhs,writeCount,facts,direction,choiceInfo,choiceKind,issue,fnLine,body,solution,post,op,child,slot,directPost,retSlot,arity,identical,nodeExpr,nodeCount,checkPath,spec,advance] {
    [] var byDefinition = 0;
    [solution,f] var eq = solution[f];
    [post,spec,f] var e = post[spec[f]];
    [body,f] var head = body[f];
    [returnExpression,head,action,after,rhs,nodeExpr,f,nodeCount,writeCount,spec,op,e,eq] var returned =
        returnExpression(head,action[head]=="return",after[head],rhs[head],
            nodeExpr[f*32+nodeCount[f]-1],writeCount[spec[f]],op[e],eq);
    [returned] if (returned) {
        [child,e] var a = child[e*8];
        [child,e] var b = child[e*8+1];
        [directPost,a,b,op,slot,retSlot,arity,f,nodeCount,eq,identical,returned] byDefinition =
            directPost(a,b,op[a],op[b],slot[a],slot[b],retSlot(arity[f],nodeCount[f]),eq) && identical(eq,returned);
    }
    [] var more = 1;
    [more] while (more) {
        [checkPath,f,spec,byDefinition] checkPath(f,spec[f],byDefinition);
        [facts] var pivot = facts[2];
        [advance,facts,direction,pivot,choiceInfo,choiceKind] more =
            advance(facts,direction[pivot,1],choiceInfo[pivot*3,3],choiceKind[pivot]);
        [more] if (more<0) { [issue,fnLine,f] issue(fnLine[f],"proof-required","incomplete proof replay"); }
    }
    [] return 0;
}

// Preserve a single witness and step ledger across both subdomains.
// The second interval follows the verified endpoint of the first.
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
        [secondBox,low,idx,high,upper,p] secondBox(low[idx,1],high[idx,1],upper[p]);
    }
    [checkBox,f] checkBox(f);
    [witness] if (witness[0]!=1) { [issue,intentLine,s,intentName,witness] issue(intentLine[s],witness[0] ? "domain-unproved" : "empty-domain",intentName[s]); }
    [] return 0;
}

// A direct statement supplies i,v. A forwarded write also supplies the
// call, owner, translated index and binding from the caller's frame.
unverified proc checkStore(i,v,e,d,x,binding) uses [writeBorrow,issue,loc,lhs,target,inRange,varLo,varHi,stLine,parameter,variable,val,extent,env,varSlot,lastStore,proveWindow,recordWrite,remainingWrites,stores,nextIndex,regionCount,spec,currentFn] {
    [e] if (e) {
        [writeBorrow,i,d,x,binding] if (!writeBorrow(i,d,x,binding)) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
    } else {
        [lhs,i] var l = lhs[i];
        [l,target,i] d = l ? target[l] : i;
        [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) {
            // The allocation owns the bounds, but a write names its current owner.
            [issue,stLine,i,d,l,val,variable] issue(stLine[i],d>=16384?"update-value":"local-range",l ? val[l] : variable[i]);
        }
        [extent,d] if (extent[d]) {
            [l] if (l) { [proveWindow,l] x = proveWindow(l,0); }
            else { [lastStore,d] lastStore[d] = 0; }
        } else { [env,varSlot,d,v] env[varSlot[d]] = v; }
    }
    [x] if (x) {
        // nextIndex selects the unused row zero when the table is full.
        [recordWrite,remainingWrites,lastStore,d,stores,nextIndex,regionCount,spec,currentFn,x,v] var ok = recordWrite(
            remainingWrites,lastStore[d,1],stores[nextIndex(regionCount[1],32768),1],regionCount[1,1],spec[currentFn[0]],d,x,v);
        [ok,issue,stLine,i,parameter,d] return ok==1 ? 0 : issue(stLine[i],ok ? "proof-budget" : "update-multiple",
            ok ? "write history" : parameter[d-16384]);
    }
    [] return 0;
}

// A caller supplies the original allocation and the version at the
// time of the read. A hint must pass the same checks as a full scan.
// Only a successful probe may consult the next published row.
unverified proc snapshotCell(d,x,head,at) uses [readBucket,readCandidate,readStart,publishRead,readHint,lo,hi,recordRead,formA,sameSnapshot,readHead,matchCell,readCount,probeRead,steps,error,readOwner,readIndex,checked,refine,copyVal,readValue,varLo,varHi,interval] {
    [readBucket,d,lo,x,hi] var bucket = readBucket(d,lo[x],hi[x]);
    [readCandidate,readHint,bucket,head,readCount] var j = readCandidate(readHint[bucket%64],bucket,head,readCount);
    [j,readCount] if (j && j<readCount[0]) {
        [readStart,j,readOwner,readHead,d,head,lo,x,readIndex,hi] j = readStart(
            j,readOwner[j],readHead[j],d,head,lo[x],lo[readIndex[j]],hi[readIndex[j]]);
    }
    [j,readCount] while (j<readCount[0]) {
        [probeRead,steps,j,readCount] var nextRead = probeRead(steps,j,readCount);
        [nextRead] if (!nextRead) { [error] error("proof-budget"); }
        [sameSnapshot,readOwner,j,d,readHead,head,matchCell,x,readIndex,at] if (
            sameSnapshot(readOwner[j],readHead[j],d,head) && matchCell(x,readIndex[j],at)==1) {
            [checked,refine,copyVal,readValue,j,at] return checked(refine(copyVal(readValue[j],0),at),at);
        }
        [nextRead] j = nextRead;
    }
    [j] if (j>=1024) { [interval,varLo,d,varHi] return interval(varLo[d],varHi[d],0); }
    [interval,varLo,d,varHi,head] var v = interval(varLo[d],varHi[d],head<=0);
    [recordRead,readValue,j,formA,v,readCount,readHint,bucket] var active = recordRead(
        readValue[j,1],formA[v,1],j,v,readCount[1,1],readHint[bucket%64,1],bucket);
    [publishRead,readOwner,j,readIndex,readHead,readCount,d,x,head,active] publishRead(
        readOwner[j,1],readIndex[j,1],readHead[j,1],readCount,d,x,head,active);
    [v] return v;
}

// Compare against the original store chain. Each subsequent backlink
// must predate the read we just replayed. Slot zero has no predecessor.
// Value reads keep proven bounds. Comparisons and uniqueness use the
// resolved source directly, including when no path facts are present.
unverified proc resolveRead(v,at,retain) uses [readCount,facts,readSlot,formA,identity,liveHistory,readHead,storedCell,readOwner,readIndex,copyRead,lo,hi,copyVal,narrow,checked] {
    [v] var source = v;
    [readCount,retain,facts,readSlot,formA,identity,v] var j = readCount[0] && (!retain || facts[0]) ?
        readSlot(formA[identity[v]],readCount[0]) : -1;
    [j,liveHistory,readHead] while (j>=0 && liveHistory(readHead[j])) {
        [storedCell,readOwner,j,readIndex,readHead,at,source] source =
            storedCell(readOwner[j],readIndex[j],readHead[j],at,source,-1);
        [readSlot,formA,identity,source,j] j = readSlot(formA[identity[source]],j);
    }
    [retain,source,v,copyRead,identity,lo,hi] if (retain &&
        copyRead(identity[v],identity[source],lo[v],hi[v],lo[source],hi[source])) {
        [copyVal,source] source = copyVal(source,0);
        [narrow,lo,source,hi,v] narrow(lo[source,1],hi[source,1],lo[v],hi[v]);
    }
    [retain,source,identity,v,checked,at] return !retain ? source :
        identity[source]==identity[v] ? v : checked(source,at);
}

// A comparison such as i % 4 == j can establish aliasing without a
// linear difference. Consult the exact order before projecting offsets.
unverified proc matchCell(a,b,at) uses [indexBounds,indexOrder,opaque,sameTermOperand,inRange,knownOrder,identity,rootMatch,top,add,classifyOffset,lo,hi,facts,checked,refine,copyVal] {
    // Consult the current bounds before searching saved exclusions.
    [indexBounds,lo,hi,a,b] var match = indexBounds(lo[a],hi[a],lo[b],hi[b]);
    [match] if (match>=0) { [match] return match; }
    // The caller still selects the array owner and the write version.
    [identity,a] var rootA = identity[a];
    [identity,b] var rootB = identity[b];
    [sameTermOperand,indexOrder,knownOrder,a,b,rootA,rootB,top] match =
        sameTermOperand(a,b,-2) ? 0 : indexOrder(knownOrder(a,b,0),rootA,rootB,top[0]);
    [match] if (match== -2) {
        [rootMatch,lo,rootA,hi,rootB] match = rootMatch(rootA,rootB,lo[rootA],hi[rootA],lo[rootB],hi[rootB]);
    }
    [match] if (match>=0) { [match] return match; }
    // A concrete offset and the same offset from an equal, opaque base
    // can name the same cell even if neither row has an affine difference.
    [opaque,a,b,sameTermOperand] if ((opaque[a] || opaque[b]) && sameTermOperand(a,b,0)) { [] return 1; }
    // No allocated value escapes this comparison. A later guard can
    // constrain the two operands separately after their original read.
    [top] var savedTop = top[0];
    [add,a,b,at] var diff = add(a,b,-1,at);
    [classifyOffset,lo,diff,hi] match = classifyOffset(lo[diff],hi[diff]);
    [match,facts] if (match<0 && facts[0]) {
        [checked,refine,copyVal,a,at] var x = checked(refine(copyVal(a,0),at),at);
        [checked,refine,copyVal,b,at] var y = checked(refine(copyVal(b,0),at),at);
        [rootMatch,identity,x,y,lo,hi] match = rootMatch(identity[x],identity[y],lo[x],hi[x],lo[y],hi[y]);
    }
    // As with a call's region proof, an intermediate name can separate
    // two cells even when neither endpoint alone is tightly bounded.
    [match,facts] if (match<0 && facts[0]>=2) {
        [inRange,diff] inRange(diff,0,0);
        [classifyOffset,lo,diff,hi] match = classifyOffset(lo[diff],hi[diff]);
    }
    [top,savedTop] top[0] = savedTop;
    [match] return match;
}

// Read identities retain a direct link to the version at the original
// read. A copy remains usable even across a subsequent write.
unverified proc compareReads(a,b,k,at,e,demand) uses [recordDistinct,resetForm,formRow,choiceSite,activeCall,choiceInfo,choiceKind,choiceCount,groupRow,groupOffset,choiceRows,formB,formKind,facts,recordChoice,direction,addOrder,orderCount,orderLeft,orderRight,orderDir,choiceRow,knownOrder,orderAnswer,formA,comparisonCode,byte,sameSnapshot,resolveRead,compareValues,sameTermOperand,relation,readHead,readCount,identity,readPair,readExclusion,readOwner,matchCell,readIndex,disjointCount,disjointLeft,disjointRight] {
    [resolveRead,a,at] a = resolveRead(a,at,0);
    [resolveRead,b,at] b = resolveRead(b,at,0);
    [k,sameTermOperand,a,b] if ((k=="==" || k=="!=") && sameTermOperand(a,b,-2)) { [k] return k=="!="; }
    [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
    [readCount,readPair,identity,a,b,formA] var pair = readCount[0]<2 ? -1 :
        readPair(readCount[0],identity[a],identity[b],formA[identity[a]],formA[identity[b]]);
    [pair] var x = pair/1024;
    [pair] var y = pair%1024;
    // Only unknown aliasing can yield new information about the indices.
    [pair,x,y,sameSnapshot,readOwner,readHead,matchCell,readIndex,at] var alignment =
        pair>=0 && sameSnapshot(readOwner[x],readHead[x],readOwner[y],readHead[y]) ?
        matchCell(readIndex[x],readIndex[y],at) : 0;
    [alignment] if (alignment==1) { [relation,predicate] return relation(predicate,0); }
    // Split retained alternatives only for unresolved equality questions.
    // Satisfying the contract requires one of the alternatives.
    // A single equality edge records the choice for the entire path.
    [k,formKind,identity,a,b,orderAnswer,predicate,knownOrder] if ((k=="==" || k=="!=") &&
        (formKind[identity[a]]=="choice" || formKind[identity[b]]=="choice") &&
        orderAnswer(predicate,knownOrder(a,b,0))==2) {
        [] var pos = 0;
        [pos] while (pos<2) {
            [identity,pos,a,b] var current = identity[pos ? b : a];
            [formKind,current,facts] while (formKind[current]=="choice" && facts[0]<32) {
                [facts] var next = facts[0]+1;
                [formA,current] var tag = formA[current];
                [formB,current] var payload = formB[current];
                [choiceCount,tag,payload] var amount = choiceCount(tag,payload);
                [recordChoice,facts,choiceInfo,next,choiceKind,direction,choiceSite,activeCall,e,amount] recordChoice(
                    facts,choiceInfo[next*3,3],choiceKind[next,1],direction[next,1],choiceSite(activeCall[0],e),0,amount-1,3);
                [amount,choiceRow,current,tag,payload,direction,next,groupRow,choiceRows,groupOffset] var picked =
                    amount==2 ? choiceRow(current,tag,payload,direction[next]) :
                    groupRow(choiceRows[groupOffset(tag),8],current,amount,direction[next]);
                [addOrder,orderCount,orderLeft,orderRight,orderDir,current,picked]
                    addOrder(orderCount,orderLeft,orderRight,orderDir,current,picked,0,0);
                [resetForm,formRow,formKind,formA,formB,current] resetForm(
                    formRow[current,1],formKind[current,1],formA[current,1],formB[current,1],current);
                [identity,picked] current = identity[picked];
            }
            [pos] pos = pos+1;
        }
    }
    [compareValues,a,b,predicate,at,e,demand] var answer = compareValues(a,b,predicate,at,e,demand);
    [readExclusion,alignment,disjointCount,predicate,answer] if (readExclusion(alignment,disjointCount[0],predicate,answer)) {
        [recordDistinct,disjointCount,disjointLeft,disjointRight,readIndex,x,y] recordDistinct(
            disjointCount,disjointLeft,disjointRight,readIndex[x],readIndex[y]);
    }
    [answer] return answer;
}

unverified proc readCell(e,frame,first,last) uses [op,spanText,max,literalId,textRank,textEndpoint,narrow,joinSize,joinedPart,joinedSide,spanOrdered,relativeSpan,acrossJoin,identity,rejoinParts,add,chargeSteps,steps,error,sameTermOperand,child,extent,symbolic,checked,refine,copyVal,textBytes,interval,arithmeticTerm,inRange,compareValues,formRow,formKind,knownOrder,formA,formB,issue,val,strings,len,literalByte,resolveRead,slot,collecting,axes,readAxis,entryAxis,axisRow,axisSource,axisKey,readCount,lo,hi,proveWindow,target,env,viewOwner,viewOffset,storedCell,lastStore,loc] {
    [loc,e] var at = loc[e];
    // A pair of adjacent span forms supplies the already checked outer
    // endpoints. Reuse the ordinary span checks and its canonical result.
    [first,extent,target,e] if (first || !extent[target[e]]) {
        [first,formA,formB,symbolic,child,e,frame] var pos =
            first ? formA[formB[first]] : symbolic(child[e*8],frame,0);
        [first,formA,env,frame,slot,e] var owner = first ? formA[first] : env[frame+slot[e]];
        [checked,refine,copyVal,owner,at] var text = checked(refine(copyVal(owner,0),at),at);
        [checked,arithmeticTerm,text,at] var width = checked(arithmeticTerm(0,"#",text,text),at);
        [last,op,e] if (last || op[e]=="span") {
            [last,formB,symbolic,child,e,frame] var end =
                last ? formB[formB[last]] : symbolic(child[e*8+1],frame,0);
            [] var joinCut = 0;
            // Keep the absolute bounds of one checked part of the join.
            // A hint can only guide descent. Return an operand only after
            // matching both of its endpoints, including in nested joins.
            [formRow,text] var source = formRow[text];
            [] var baseRow = 0;
            [width] var limitRow = width;
            [source,formKind] while (source && formKind[source]=="join") {
                [chargeSteps,steps] var charged = chargeSteps(steps,1);
                [charged] if (!charged) { [error] error("proof-budget"); }
                [formA,source] var front = formA[source];
                [checked,arithmeticTerm,front,at] var cutRow = checked(arithmeticTerm(0,"#",front,front),at);
                [joinCut,cutRow] joinCut = joinCut ? joinCut : cutRow;
                [baseRow] if (baseRow) {
                    [checked,add,baseRow,cutRow,at] cutRow =
                        checked(add(baseRow,cutRow,0,at),at);
                }
                [joinedPart,baseRow,sameTermOperand,pos,lo,hi,end,cutRow,limitRow,joinedSide,knownOrder] var route =
                    joinedPart(baseRow ? sameTermOperand(pos,baseRow,0) : !lo[pos] && !hi[pos],sameTermOperand(end,cutRow,0),
                        sameTermOperand(pos,cutRow,0),sameTermOperand(end,limitRow,0),joinedSide(knownOrder(pos,cutRow,0)));
                [route,front,formB,source] var partRow = route<0 ? front : formB[source];
                [route] if (route== -1 || route==1) {
                    [checked,refine,copyVal,partRow,at] return checked(refine(copyVal(partRow,0),at),at);
                }
                [route] if (route<0) { [cutRow] limitRow = cutRow; }
                else { [cutRow] baseRow = cutRow; }
                [route,formRow,partRow] source = route ? formRow[partRow] : 0;
            }
            // A direct child also gives a second coordinate system for
            // partial ranges. Only cancel the actual length of the left
            // operand. Both translated endpoints must belong to the right.
            [text] var whole = text;
            [pos] var outerPos = pos;
            [end] var outerEnd = end;
            [joinCut] if (joinCut) {
                [spanOrdered,hi,end,lo,joinCut,knownOrder] if (spanOrdered(hi[end],lo[joinCut],knownOrder(end,joinCut,0))) {
                    [formA,formRow,whole] text = formA[formRow[whole]];
                    [joinCut] width = joinCut;
                } else {
                    [sameTermOperand,pos,joinCut,interval,rejoinParts,at] var beginAt =
                        sameTermOperand(pos,joinCut,0) ? interval(0,0,2) : rejoinParts("-",pos,joinCut,at,0);
                    [beginAt] if (beginAt) {
                        [formB,formRow,whole] var tailRow = formB[formRow[whole]];
                        [checked,arithmeticTerm,tailRow,at] var tailSize = checked(arithmeticTerm(0,"#",tailRow,tailRow),at);
                        [sameTermOperand,end,width,tailSize,rejoinParts,joinCut,at] var endAt =
                            sameTermOperand(end,width,0) ? tailSize : rejoinParts("-",end,joinCut,at,0);
                        [endAt,relativeSpan,lo,beginAt,hi,spanOrdered,knownOrder,tailSize] if (endAt &&
                            relativeSpan(lo[beginAt],hi[endAt],
                                spanOrdered(hi[beginAt],lo[endAt],knownOrder(beginAt,endAt,0)),
                                spanOrdered(hi[endAt],lo[tailSize],knownOrder(endAt,tailSize,0)))) {
                            [tailRow] text = tailRow;
                            [tailSize] width = tailSize;
                            [beginAt] pos = beginAt;
                            [endAt] end = endAt;
                        }
                    }
                }
            }
            [inRange,pos,end] if (!inRange(pos,0,4096) || !inRange(end,0,4096)) {
                [issue,at,val,e] issue(at,"slice-range",val[e]);
            }
            [knownOrder,pos,end] var sequence = knownOrder(pos,end,0);
            [sequence,joinCut,text,whole] if (sequence==3 && joinCut && text==whole) {
                [acrossJoin,sequence,knownOrder,pos,joinCut,end,sameTermOperand,width] sequence =
                    acrossJoin(sequence,knownOrder(pos,joinCut,0),knownOrder(end,joinCut,0),sameTermOperand(end,width,0));
            }
            [checked,arithmeticTerm,add,end,pos,at] var sizeInBytes =
                checked(arithmeticTerm(add(end,pos,-1,at),"-",end,pos),at);
            [sequence,lo,sizeInBytes,knownOrder,end,width,hi,add,at] if (
                sequence>0 && lo[sizeInBytes]<0 ||
                knownOrder(end,width,0)>0 && hi[add(end,width,-1,at)]>0) {
                [issue,at,val,e] issue(at,"slice-range",val[e]);
            }
            [narrow,lo,sizeInBytes,hi,width,sequence] narrow(lo[sizeInBytes,1],hi[sizeInBytes,1],sequence== -1,hi[width]);
            [checked,sizeInBytes,at] checked(sizeInBytes,at);
            // Bounds are proved before empty and full spans simplify.
            [hi,sizeInBytes,sequence] if (!sequence || !hi[sizeInBytes]) { [interval] return interval(0,0,2); }
            [hi,pos,knownOrder,end,width] if (!hi[pos] && knownOrder(end,width,0)==0) { [text] return text; }
            [literalId,lo,text,hi,strings] var sourceId = literalId(lo[text],hi[text],strings[1]);
            [sourceId,lo,pos,hi,end,len,textBytes,text] if (sourceId && lo[pos]==hi[pos] && lo[end]==hi[end] &&
                len(sourceId)==textBytes(lo[text])) {
                [spanText,sourceId,lo,pos,end] var literal = spanText(sourceId,lo[pos],lo[end]);
                [strings,max,literal] strings[1] = max(strings[1],literal);
                [interval,textRank,len,literal] return interval(textRank(len(literal),literal),0,2);
            }
            // Pair the ordered endpoints independently of their difference.
            // There are 4097 possible positions, including one-past-end.
            [arithmeticTerm,interval,pos,end] var ends = arithmeticTerm(interval(0,16785408,0),"ends",pos,end);
            [interval,textEndpoint,lo,sizeInBytes,hi] var resultRow =
                interval(textEndpoint(lo[sizeInBytes],0),textEndpoint(hi[sizeInBytes],1),0);
            [joinSize,resultRow,sizeInBytes] joinSize[resultRow] = sizeInBytes;
            [checked,arithmeticTerm,resultRow,text,ends,at] var piece = checked(arithmeticTerm(resultRow,"span",text,ends),at);
            [whole,text] if (whole!=text) {
                // Preserve the identity of the local slice and the original
                // span form, so adjacent ranges can still reassemble.
                [arithmeticTerm,interval,outerPos,outerEnd] var outerPair =
                    arithmeticTerm(interval(0,16785408,0),"ends",outerPos,outerEnd);
                [copyVal,piece] var outerRow = copyVal(piece,0);
                [joinSize,outerRow,sizeInBytes] joinSize[outerRow] = sizeInBytes;
                [checked,arithmeticTerm,outerRow,whole,outerPair,at] return checked(arithmeticTerm(outerRow,"span",whole,outerPair),at);
            }
            [piece] return piece;
        }
        // A length used as an index may still have upper bound 4096.
        // The strict comparison below excludes the one-past endpoint.
        [inRange,pos] var safe = inRange(pos,0,4096);
        [safe] if (safe) {
            [hi,pos,lo,width,compareValues,at] safe = hi[pos]<lo[width] || compareValues(pos,width,1,at,0,0);
            [formRow,pos] var root = formRow[pos];
            [safe,formKind,root,lo,formB] if (!safe && formKind[root]=="-" && lo[formB[root]]>0) {
                [knownOrder,formA,root,width] safe = knownOrder(formA[root],width,0)<=0;
            }
            [safe,sameTermOperand,pos,width] safe = safe || sameTermOperand(pos,width,1);
        }
        [safe] if (!safe) { [issue,at,val,e] issue(at,"index-range",val[e]); }
        // A projected span retains its absolute form for reconstruction.
        // Resolve bytes using its equivalent, component-relative identity.
        [formKind,formRow,text,identity] if (formKind[formRow[text]]=="span" && formKind[identity[text]]=="span") {
            [identity,text] text = identity[text];
        }
        // Walk a single proved path to a component. A position with
        // unknown side still denotes a valid byte of the entire string.
        [formKind,formRow,text] while (formKind[formRow[text]]=="join" || formKind[formRow[text]]=="span") {
            [chargeSteps,steps] var charged = chargeSteps(steps,1);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [formKind,formRow,text] if (formKind[formRow[text]]=="span") {
                [checked,add,formA,formB,formRow,text,pos,at] pos =
                    checked(add(formA[formB[formRow[text]]],pos,0,at),at);
                [formA,formRow,text] text = formA[formRow[text]];
            } else {
                [formA,formRow,text] var left = formA[formRow[text]];
                [checked,arithmeticTerm,left,at] var splitAt = checked(arithmeticTerm(0,"#",left,left),at);
                [joinedSide,knownOrder,pos,splitAt] var way = joinedSide(knownOrder(pos,splitAt,0));
                [way] if (!way) {
                    [checked,arithmeticTerm,interval,text,pos,at] return checked(arithmeticTerm(interval(1,255,0),"byte",text,pos),at);
                }
                [way] if (way<0) { [left] text = left; }
                else {
                    [formB,formRow,text] text = formB[formRow[text]];
                    [checked,arithmeticTerm,add,pos,splitAt,at] pos =
                        checked(arithmeticTerm(add(pos,splitAt,-1,at),"-",pos,splitAt),at);
                }
            }
        }
        [literalId,lo,text,hi,strings] var handle = literalId(lo[text],hi[text],strings[1]);
        [handle,literalByte,lo,pos,hi,textBytes,text] var octet =
            handle ? literalByte(handle,lo[pos],hi[pos],textBytes(lo[text])) : 0;
        [octet] if (octet) { [interval,octet] return interval(octet,0,2); }
        [checked,arithmeticTerm,interval,text,pos,at] return checked(arithmeticTerm(interval(1,255,0),"byte",text,pos),at);
    }
    [proveWindow,e,frame] var x = proveWindow(e,frame);
    [target,e] var d = target[e];
    [frame] if (frame) {
        [env,frame,slot,e] var binding = env[frame+slot[e]];
        [viewOwner,binding] d = viewOwner(binding);
        [add,viewOffset,binding,x,at] x = add(viewOffset(binding),x,0,at);
        // The two proved windows establish this physical bound even
        // when their correlated maxima cannot be attained together.
        [narrow,lo,x,hi] narrow(lo[x,1],hi[x,1],0,1048575);
    }
    [axes] var axis = axes[0];
    [readCount] var prior = readCount[0];
    [storedCell,d,x,lastStore,at] var v = storedCell(d,x,lastStore[d],at,0,-1);
    [readAxis,collecting,axis,prior,readCount,lo,v,hi] if (readAxis(collecting[0],axis,prior,readCount[0],lo[v],hi[v])) {
        [entryAxis,axisRow,axisSource,axisKey,axis,v,e,x] var nextAxis = entryAxis(axisRow,axisSource,axisKey,axis,v,e,x);
        [axes,nextAxis] axes[0] = nextAxis;
    }
    [resolveRead,v,at] return resolveRead(v,at,1);
}

// Merge resource access states across both arms of a branch or loop.
unverified proc bindBranches(f,i,n,depth,used,resume) uses [loopKind,loanCount,loopPlan,mergeAccess,arity,entryState,accessState,bindFlow,yes,saveAccess,accessRow,no,issue,stLine,local] {
    [arity,f] var first = arity[f];
    [first] var j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],0,j,first,n);
    }
    [loanCount] var prior = loanCount[0];
    [bindFlow,f,yes,i,n,depth,used,resume] var left = bindFlow(f,yes[i],n,depth+1,used,resume);
    [loopPlan,loopKind,i,prior,loanCount,left] loopKind[i] = loopPlan(prior,loanCount[0],left);
    [first] j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],1,j,first,n);
    }
    [bindFlow,f,no,i,n,depth,used,resume] var right = bindFlow(f,no[i],n,depth+1,used,resume);
    [first] j = first;
    [j,n] while (j<n) {
        [mergeAccess,entryState,accessRow,depth,accessState,left,right,j,first,n,f] j =
            mergeAccess(entryState[accessRow(depth,j)],accessState[j,1],left,right,j,first,n,f);
        [j] if (j<0) {
            [issue,stLine,i,local,j] issue(stLine[i],"state-merge",local[-j]);
        }
    }
    [left,right] return left && right;
}

// Emit source, graph, or proof-body representation of a statement block.
unverified proc showBlock(i,json,d) uses [groupHead,val,executable,statementAfter,extent,num,showRange,statementHead,proofHead,invExpr,invDeps,rankExpr,rankDeps,put,part,indent,effectRecord,deps,action,variable,showExpr,lhs,rhs,showBlock,yes,no,after] {
    // One space per column, including the deepest statement at level 49.
    [json,part,indent,d] var lead = json ? "[" : part("                                                                         ",0,indent(d+1));
    [put,json] put(json ? "[" : "{\n");
    [json] if (json==2) { [executable,statementAfter,i] i = executable(i,statementAfter[i]); }
    [i] while (i) {
        [put,lead] put(lead);
        [json] if (json!=2) { [effectRecord,deps,i,json] effectRecord(deps[i],json); }
        [action,i] var k = action[i];
        [k] var branch = k=="if" || k=="while";
        // Only assignments have a left operand. Calls group the callee instead.
        [groupHead,val,k,rhs,i,lhs] var grouped = groupHead(val[k=="do" ? rhs[i] : lhs[i]]);
        [put,statementHead,k,variable,i,json,grouped] stream put(statementHead(k,variable[i],json,grouped));
        [k] if (k=="var") {
            [json] if (json==2) { [num,extent,i] num(extent[i]); [put] put(","); }
            else {
                [showRange,i,json] showRange(i,json);
                [json] if (!json) { [put] put(" = "); }
            }
        }
        [lhs,i] if (lhs[i]) {
            [showExpr,lhs,i,json] showExpr(lhs[i],json==1);
            [put,json,grouped] put(json ? "," : grouped ? ") = " : " = ");
        }
        [showExpr,rhs,i,json] showExpr(rhs[i],json==1);
        [branch] if (branch) {
            [put,json] put(json ? "," : ") ");
            [json,invExpr,i] if (json!=2 && invExpr[i]) {
                [] var j = 0;
                [j] while (j<2) {
                    [put,proofHead,json,j] stream put(proofHead(json,j));
                    [effectRecord,j,rankDeps,i,invDeps,json] effectRecord(j ? rankDeps[i] : invDeps[i],json);
                    [put,json] put(json ? "," : " ");
                    [showExpr,j,rankExpr,i,invExpr,json] showExpr(j ? rankExpr[i] : invExpr[i],json);
                    [j] j = j+1;
                }
                [put,json] put(json ? "]," : "; ");
            }
            [showBlock,yes,i,json,d] showBlock(yes[i],json,d+1);
            [json,k,no,i] if (json ? k=="if" : no[i]) {
                [put,json] put(json ? "," : " else ");
                [showBlock,no,i,json,d] showBlock(no[i],json,d+1);
            }
        }
        [put,json,branch,k,grouped] put(json ? "]" : branch ? "\n" : k=="do" && grouped ? ");\n" : ";\n");
        [json,executable,statementAfter,after,i] i = json==2 ? executable(after[i],statementAfter[after[i]]) : after[i];
        [json,i] if (json && i) { [put] put(","); }
    }
    // Outer source blocks are closed by their owner after any proof.
    [json] if (json) { [put] return put("]"); }
    [d] if (!d) { [] return 0; }
    [put,part,lead,indent,d] put(part(lead,0,indent(d)));
    [put] return put("}");
}

// A positive row is a function return. Zero falls through, -1 closes an
// induction obligation, with no path from that step directly to the tail.
unverified proc proveLoop(i) uses [loopTurn,beginLoopEpoch,regionCount,loopKind,lo,symbolic,invExpr,issue,stLine,epoch,havocBlock,yes,scopeAt,corner,rhs,rankExpr,proveBlock,compareValues] {
    [stLine,i] var at = stLine[i];
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","entry"); }
    [loopKind,i] var mode = loopKind[i];
    [] var remaining = 17;
    [mode] if (!mode) {
        [symbolic,rhs,i] if (symbolic(rhs[i],0,2)) { [] return 0; }
        // A nested induction can be reached again from a repeated outer
        // body. A whole-array mask must then have a different identity.
        [beginLoopEpoch,regionCount,epoch] var stamp = beginLoopEpoch(regionCount[2,1],epoch);
        [stamp] if (stamp) {
            [havocBlock,yes,i,scopeAt,stamp] havocBlock(yes[i],scopeAt[i],stamp);
            [corner] corner[0] = 0;
            [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [] return -1; }
        } else { [] remaining = 0; }
    }
    // Sixteen possible body entries plus the final guard at the limit.
    [remaining] while (remaining) {
        [loopTurn,mode,remaining,lo,symbolic,rhs,i] var turn = loopTurn(mode,remaining,lo[symbolic(rhs[i],0,0)]);
        [turn] if (!turn) { [] return 0; }
        [turn] if (turn<0) { [issue,at] issue(at,"update-loop","more than 16 iterations"); }
        [symbolic,rankExpr,i] var before = symbolic(rankExpr[i],0,0);
        [lo,before] if (lo[before]<0) { [issue,at] issue(at,"loop-decreases","negative"); }
        [proveBlock,yes,i] var out = proveBlock(yes[i]);
        [out] if (out) { [out] return out; }
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","step"); }
        [symbolic,rankExpr,i] var next = symbolic(rankExpr[i],0,0);
        [compareValues,next,before,at] if (!compareValues(next,before,1,at,0,0)) { [issue,at] issue(at,"loop-decreases","step"); }
        [turn] if (turn==1) { [] return -1; }
        [remaining] remaining = remaining-1;
    }
    [issue,at] return issue(at,"proof-budget","loop");
}

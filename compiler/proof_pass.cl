unverified proc verify() uses [resetExtreme,projectSides,resultSides,extremeCount,pendingArms,commonExtreme,solution,reducedFormula,post,retSlot,arity,nodeCount,currentFn,nf,schedule,spec,exempt,warn,fnName,incremental,verifyOne,reuseProof] {
    [] var i = 0;
    [i,nf] while (i<nf[0]) {
        [schedule,i] var f = schedule[i];
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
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
        [i] i = i+1;
    }
    [currentFn] currentFn[0] = 0;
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
buffer chosenCell[1024];

// Evaluate just the guard with concrete arguments, using the interpreter's
// operand order and integer semantics. No path facts or symbolic reads are
// consulted. All reads of the same concrete address use the first value,
// including when two symbolic indices turn out to coincide.
// A trial can follow a short-circuit arm not yet checked symbolically.
// Return success separately from the computed value. Discard an invalid
// trial and let the symbolic pass diagnose the offending source expression.
unverified proc evaluateGuard(e) uses [byte,spanFits,env,argumentSlot,slot,joinedSize,len,chargeSteps,steps,error,op,nextOperand,count,evaluateGuard,child,evalValue,sampleCell,sampleAddress,firstSample,sampleAxis,target,extent,chosenCell,axes,axisSource,axisSample,varLo,varHi,applyValue,activeWidth,mathOp,tryArithmetic] {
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
        [sampleAddress,base,extent,d,index] var address = sampleAddress(base,extent[d],index);
        [address] if (address== -2) {
            [evalValue,e,byte,base,index] evalValue[e] = byte(base,index);
            [evalValue,e] return evalValue[e]!=0;
        }
        [address] if (address<0) { [] return 0; }
        [chosenCell,address] var earlier = chosenCell[address];
        [sampleAxis,firstSample,axisSource,e,axes] var axis = sampleAxis(firstSample(axisSource,e),axes[0]);
        [sampleCell,chosenCell,address,evalValue,e,axisSample,axis,varLo,d,varHi,earlier] return
            sampleCell(chosenCell[address,1],evalValue[e,1],axisSample,axis,varLo[d],varHi[d],e,earlier ? evalValue[earlier] : 0);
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
    [activeWidth,value] if (!activeWidth[0] && (value< -2147483648 || value>2147483647)) {
        [evalValue,e,prior] evalValue[e] = prior;
        [] return 0;
    }
    [evalValue,e,value] evalValue[e] = value;
    [] return 1;
}

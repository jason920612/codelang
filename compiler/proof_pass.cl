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

// Preserve the published AMD64 argument name for its effect baseline.
// The selected assembler interprets the target ID and rejects other IDs.
unverified proc mCompile(f,windows,self) uses [capture,put,builtinNames,mBuiltin,finish,summarize,mInit,spec,mApplication,mProgram,nf,reached,mFunction,mAlias,mBss,mLink] {
    [] var i = 0;
    [i] while (i<21) {
        [capture] capture();
        [put] put("rt_");
        [put,builtinNames,i] put(builtinNames[i]);
        [mBuiltin,builtinNames,i,finish] mBuiltin[builtinNames[i]] = finish();
        [i] i = i+1;
    }
    [summarize,f] summarize(f);
    [mInit,windows] mInit(windows);
    [spec,f] if (spec[f]) {
        [mApplication,f] mApplication(f);
    } else {
        [mProgram,f,self] mProgram(f,self);
    }
    [] i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [mFunction,i] mFunction(i);
        }
        [i] i = i+1;
    }
    [self] if (self) {
        [mAlias,mBss] mAlias("wipe_end",mBss(8));
    }
    [mLink] return mLink();
}


// A raw procedure occupies consecutive rows, in source order, in each
// arena. Its first child is allocated first and the final RHS last. All
// dependency lists include their terminal slot. Do not expand any callee.
unverified proc mExemptions() uses [put,pureCount,nf,body,stTop,lhs,rhs,count,child,uses,edgeTop,quote,fnName,num] {
    [put] put("{\"procedures\":{\n");
    [pureCount] var f = pureCount[0]+1;
    [f,nf] while (f<=nf[0]) {
        [body,f] var first = body[f];
        [f,nf,body,stTop] var end = f<nf[0] ? body[f+1] : stTop[0]+1;
        [lhs,first,rhs] var firstExpr = lhs[first] ? lhs[first] : rhs[first];
        [count,firstExpr] while (count[firstExpr]) {
            [child,firstExpr] firstExpr = child[firstExpr*8];
        }
        [f,nf,uses,edgeTop] var endEdge = f<nf[0] ? uses[f+1] : edgeTop[0]+1;
        [f,pureCount] if (f>pureCount[0]+1) {
            [put] put(",\n");
        }
        [quote,fnName,f] quote(fnName[f]);
        [put] put(":{\"statements\":");
        [num,end,first] num(end-first);
        [put] put(",\"expressions\":");
        [num,rhs,end,firstExpr] num(rhs[end-1]+1-firstExpr);
        [put] put(",\"dependencySlots\":");
        [num,endEdge,uses,f] num(endEdge-uses[f]);
        [put] put("}");
        [f] f = f+1;
    }
    [put] return put("\n}}");
}

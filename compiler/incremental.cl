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
unverified proc reuseProof(f,s) uses [fnName,capture,finish,interfaceMatch,cacheGet,cachePut,uses,edge,seen,intentName,nextImport,showSource,number,paths,steps,restoreProof,error,proofHits,warn,verifyOne,num,packProof,proofStart] {
    [fnName,f] var name = fnName[f];
    [capture] capture();
    [showSource,f] showSource(f,3);
    // Zero transfers the captured key for the next record only.
    [cacheGet,name] var own = cacheGet(1,name,0)!=0;
    [cachePut,name] cachePut(1,name,0,"1");

    // The pair is stored in one snapshot. A hit requires both keys
    // and the interfaces of all directly imported contracts.
    [capture] capture();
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

// C calls use stable source names. The key binds parameters and original
// local slot numbers as well as topological order. Each writable parameter
// changes the signature once, independent of its number of updated cells.
// Boundary wrappers and entry checks are always fresh.
unverified proc bodyKey(f) uses [ownedText,outUnit,paramUnit,uses,edge,seen,fnName,impl,showView,extent,parameterRow,spec,updateCount,capture,num,exempt,arity,quote,local,nodeCount,order,put,nodeName,showExpr,nodeExpr,moduleSignature,showBlock,body,lastGuard,guardPairs] {
    [capture] capture();
    [spec,f] if (spec[f]) {
        // checkUnits marks the function when it returns a string or
        // calls a string producer. Parameter tags matter independently.
        [ownedText,f] if (ownedText[f]) {
            [outUnit,spec,f] if (outUnit[spec[f]]=="$string") { [put] put("t"); }
            [uses,spec,f] var d = uses[spec[f]];
            // Edges are contiguous. Each value is a name, not a cursor.
            [edge,d] while (edge[d]) {
                [outUnit,seen,d] if (outUnit[seen[d]]=="$string") {
                    [put] put("+"); [quote,fnName,impl,seen,d] quote(fnName[impl[seen[d]]]);
                }
                [d] d = d+1;
            }
            [put] put("owned");
        }
        [num,exempt,f] num(exempt[f]);
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [quote,local,f,j] quote(local[f*64+j]);
            [spec,f,j] var p = spec[f]*8+j;
            [paramUnit,p] if (paramUnit[p]=="$string") { [put] put("t"); }
            [updateCount,p] if (updateCount[p]) { [put] put("!"); }
            // Only the width affects the C layout. Index units remain
            // in the contract and proof keys. Keep names in slot order.
            [extent,parameterRow,p] if (extent[parameterRow(p)]) {
                [put,showView,extent,parameterRow,p] stream put(showView("0123456789",extent[parameterRow(p)],"",2));
            }
            [j] j = j+1;
        }
        // Mode 2 omits proof-only clauses and keeps the array layout.
        [body,f] if (body[f]) { [showBlock,body,f] showBlock(body[f],2,0); [] return 0; }
        [] j = 0;
        [j,nodeCount,f] while (j<nodeCount[f]) {
            [order,f,j] var n = order[f*32+j];
            [put] put("|"); [num,n,f] num(n-f*32); [quote,nodeName,n] quote(nodeName[n]); [showExpr,nodeExpr,n] showExpr(nodeExpr[n],1);
            [j] j = j+1;
        }
    } else {
        [moduleSignature,f] moduleSignature(f);
        // checkProcs has validated every dependency. Its declaration
        // order has no effect on the emitted expressions or statements.
        [showBlock,body,f] showBlock(body[f],2,0);
        // A callee can gain or lose writes without changing the call text.
        // Statements are contiguous in parse order, including nested blocks.
        // Relative positions keep the key stable when declarations move.
        [body,f] var i = body[f];
        [i,lastGuard,f] while (i<=lastGuard[f]) {
            [guardPairs,i] if (guardPairs[i]) {
                [put] put("!"); [num,i,body,f] num(i-body[f]);
                [put] put("="); [num,guardPairs,i] num(guardPairs[i]);
            }
            [i] i = i+1;
        }
    }
    [] return 0;
}
unverified proc emitUnit(f) uses [incremental,showC,pureCount,fnName,bodyKey,cacheGet,codeHits,warn,capture,emitted,cachePut] {
    [incremental] if (incremental[0]) {
        [f,pureCount] var group = 3+(f>pureCount[0]);
        [fnName,f] var name = fnName[f];
        [bodyKey,f] bodyKey(f);
        [cacheGet,group,name] if (cacheGet(group,name,0)) {
            [codeHits] codeHits[0] = codeHits[0]+1;
        } else {
            [warn] warn("emit "); [warn,name] warn(name); [warn] warn("\n");
            [capture] capture();
            [showC,f] showC(f,0);
        }
        [emitted] emitted[0] = emitted[0]+1;
        // Code groups stream either the hit or the newly captured bytes.
        [cachePut,group,name] return cachePut(group,name,0,0);
    }
    [showC,f] return showC(f,0);
}
unverified proc complete(status) uses [incremental,cacheCommit,warn,warnNum,pureCount,proofHits,emitted,codeHits] {
    [status,incremental] if (status==0 && incremental[0]) {
        [cacheCommit] var saved = cacheCommit();
        [warn] warn("incremental verified="); [warnNum,pureCount,proofHits] warnNum(pureCount[0]-proofHits[0]);
        [warn] warn(" proof_hits="); [warnNum,proofHits] warnNum(proofHits[0]);
        [warn] warn(" emitted="); [warnNum,emitted,codeHits] warnNum(emitted[0]-codeHits[0]);
        [warn] warn(" code_hits="); [warnNum,codeHits] warnNum(codeHits[0]);
        [warn,saved] warn(saved==2 ? " cache=unchanged\n" : saved ? " cache=updated\n" : " cache=not-saved\n");
    }
    [status] return status;
}

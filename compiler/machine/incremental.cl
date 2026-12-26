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
unverified proc reuseProof(f,s) uses [mEventId,put,fnName,capture,finish,interfaceMatch,cacheGet,cachePut,uses,edge,seen,intentName,nextImport,showSource,number,paths,steps,restoreProof,error,proofHits,warn,verifyOne,num,packProof,proofStart] {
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
    [mEventId,f] if (mEventId[0]==f) { [put] put("events "); }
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

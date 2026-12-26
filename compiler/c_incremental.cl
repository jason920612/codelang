// C calls use stable source names. The key binds parameters and original
// local slot numbers as well as topological order. Each writable parameter
// changes the signature once, independent of its number of updated cells.
// Boundary wrappers and entry checks are always fresh.
unverified proc bodyKey(f) uses [ownedText,outUnit,paramUnit,uses,edge,seen,fnName,impl,layoutKey,extent,parameterRow,spec,updateCount,capture,num,exempt,arity,quote,local,nodeCount,order,put,nodeName,showExpr,nodeExpr,moduleSignature,showBlock,body,lastGuard,guardPairs] {
    [capture] capture();
    [spec,f] var s = spec[f];
    [s] if (s) {
        // Only string result types affect the emitted expression. An
        // annotation alone can set ownedText, so use it only to skip work.
        // Optional t and +"name" fields end at the 0/1 exemption flag.
        [ownedText,f] if (ownedText[f]) {
            [outUnit,s] if (outUnit[s]=="$string") { [put] put("t"); }
            [uses,s] var d = uses[s];
            // Edges are contiguous. Each value is a name, not a cursor.
            [edge,d] while (edge[d]) {
                [outUnit,seen,d] if (outUnit[seen[d]]=="$string") {
                    [put] put("+"); [quote,fnName,impl,seen,d] quote(fnName[impl[seen[d]]]);
                }
                [d] d = d+1;
            }
        }
        [num,exempt,f] num(exempt[f]);
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [quote,local,f,j] quote(local[f*64+j]);
            [s,j] var p = s*8+j;
            [put,layoutKey,extent,parameterRow,p,paramUnit,updateCount] stream put(
                layoutKey("0123456789",extent[parameterRow(p)],paramUnit[p]=="$string",updateCount[p],0));
            [j] j = j+1;
        }
    } else {
        [moduleSignature,f] moduleSignature(f,0);
    }
    // Raw and contracted blocks use the same executable projection.
    // Mode 2 omits proof-only clauses and keeps the array layout.
    // Both blocks and nodes use fully parenthesized source expressions.
    // A literal -1 differs from -(1), and only text gets quotes.
    [body,f] var i = body[f];
    [i] if (i) {
        [showBlock,i] showBlock(i,2,0);
        // A callee can gain or lose writes without changing the call text.
        // Statements are contiguous in parse order, including nested blocks.
        // Relative positions keep the key stable when declarations move.
        [s,i,lastGuard,f] while (!s && i<=lastGuard[f]) {
            [guardPairs,i] if (guardPairs[i]) {
                [put] put("!"); [num,i,body,f] num(i-body[f]);
                [put] put("="); [num,guardPairs,i] num(guardPairs[i]);
            }
            [i] i = i+1;
        }
    } else {
        [] var j = 0;
        [j,nodeCount,f] while (j<nodeCount[f]) {
            [order,f,j] var n = order[f*32+j];
            [put] put("|"); [num,n,f] num(n-f*32); [quote,nodeName,n] quote(nodeName[n]); [showExpr,nodeExpr,n] showExpr(nodeExpr[n],0);
            [j] j = j+1;
        }
    }
    [] return 0;
}
unverified proc emitUnit(f) uses [realUse,issue,fnLine,incremental,showC,pureCount,fnName,bodyKey,cacheGet,codeHits,warn,capture,emitted,cachePut] {
    // Binary64 is lowered by the AMD64 backend only.
    [realUse,f] if (realUse[f]) { [issue,fnLine,f] issue(fnLine[f],"f64-target","c"); }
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

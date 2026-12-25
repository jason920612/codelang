// A direct access belongs to the owning procedure's dependency slot.
// List one record at a time in buffer declaration order. The write pass
// drains listedMode, including cells which were only read.
buffer edgeMode[65536];
buffer listedMode[513];
buffer peakCells[1025];

unverified proc accessList(reachable,writing) uses [put,accessPrefix,nb,listedMode,takeAccess,quote,bufName] {
    [put,accessPrefix,reachable,writing] stream put(accessPrefix(reachable,writing));
    [] var b = 1;
    [] var found = 0;
    [b,nb] while (b<=nb[0]) {
        [takeAccess,listedMode,b,writing] var selected = takeAccess(listedMode[b,1],writing);
        [selected] if (selected) {
            [found] if (found) { [put] put(","); }
            [quote,bufName,b] quote(bufName[b]);
            [] found = 1;
        }
        [b] b = b+1;
    }
    [put] return put("]");
}
unverified proc effectRecord(f) uses [viewCells,spec,writeCount,updateCount,parameter,impl,seen,put,quote,fnName,pureCount,exempt,num,cellsUsed,peakCells,arity,local,accessList,uses,edge,bufIndex,mergeUse,listedMode,edgeMode] {
    [put] put("{\"name\":"); [quote,fnName,f] quote(fnName[f]);
    [f,pureCount] var pure = f<=pureCount[0];
    [pure] if (pure) {
        [put] put(",\"unverified\":"); [put,exempt,f] put(exempt[f] ? "true" : "false");
        [viewCells,spec,f] if (viewCells[spec[f]]) { [put] put(",\"inputCells\":"); [num,viewCells,spec,f] num(viewCells[spec[f]]); }
        // List each writable parameter once in signature order.
        [writeCount,spec,f] var writes = writeCount[spec[f]];
        [writes] if (writes) {
            [put] put(",\"updates\":");
            [writes] if (writes>1) { [put] put("["); }
            [] var pos = 0;
            [] var listed = 0;
            [pos,arity,f] while (pos<arity[f]) {
                [spec,f,pos] var p = spec[f]*8+pos;
                [updateCount,p] if (updateCount[p]) {
                    [listed] if (listed) { [put] put(","); }
                    [quote,parameter,p] quote(parameter[p]);
                    [] listed = 1;
                }
                [pos] pos = pos+1;
            }
            [writes] if (writes>1) { [put] put("]"); }
        }
        [put] put(",\"localCells\":"); [num,cellsUsed,f] num(cellsUsed[f]);
        [put] put(",\"peakCells\":"); [num,peakCells,f] num(peakCells[f]);
    } else {
        [put] put(",\"unverified\":true,\"args\":[");
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [j] if (j) { [put] put(","); }
            [quote,local,f,j] quote(local[f*64+j]);
            [j] j = j+1;
        }
        // Project declared buffer edges once for both access lists.
        [uses,f] var dep = uses[f];
        [edge,dep] while (edge[dep]) {
            [bufIndex,edge,dep] var b = bufIndex[edge[dep]];
            [b] if (b) { [mergeUse,listedMode,b,edgeMode,dep] mergeUse(listedMode[b,1],edgeMode[dep]); }
            [dep] dep = dep+1;
        }
        [accessList] accessList(0,0);
        [accessList] accessList(0,1);
    }
    // Calls keep their declared dependency order in both dialects.
    [put] put(",\"calls\":[");
    [uses,pure,spec,f] var d = uses[pure ? spec[f] : f];
    [] var found = 0;
    [edge,d] while (edge[d]) {
        [pure,bufIndex,edge,d] if (pure || !bufIndex[edge[d]]) {
            [found] if (found) { [put] put(","); }
            [quote,pure,fnName,impl,seen,d,edge] quote(pure ? fnName[impl[seen[d]]] : edge[d]);
            [] found = 1;
        }
        [d] d = d+1;
    }
    [put] return put("]}");
}
// Store direct edges once. The whole surface is checked before publishing
// any result. No transitive lists are duplicated in this file.
// Use the same dependency order as graph and source for contracted
// definitions. Raw procedures retain their declaration order.
unverified proc effects() uses [put,nb,quote,bufName,num,size,nf,pureCount,schedule,effectRecord] {
    [put] put("{\"version\":1,\"buffers\":[");
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [b] if (b>1) { [put] put(","); }
        [put] put("["); [quote,bufName,b] quote(bufName[b]); [put] put(","); [num,size,b] num(size[b]); [put] put("]");
        [b] b = b+1;
    }
    [put] put("],\"functions\":[");
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [f] if (f>1) { [put] put(","); }
        [effectRecord,f,pureCount,schedule] effectRecord(f<=pureCount[0] ? schedule[f-1] : f);
        [f] f = f+1;
    }
    [put] return put("]}");
}
buffer reached[1025];
buffer pending[1025];
// A symbol query and a local graph query are separate commands. Use
// the same ordered name set for builtins and for calls at a local site.
// Module output traverses contracted definitions only.
// Follow only declared edges, once per reachable function, including cycles.
unverified proc summarize(entry) uses [pushEffect,reached,pending,pureCount,uses,spec,edge,impl,seen,fnIndex,bufIndex,listedMode,mergeUse,edgeMode,traceCall,traceBits,callMask,traceCalls] {
    [] var head = 0;
    [pushEffect,reached,entry,pending] var tail = pushEffect(reached[entry,1],pending[0,1],0,entry);
    [head,tail] while (head<tail) {
        [pending,head] var f = pending[head];
        [head] head = head+1;
        [f,pureCount] var pure = f<=pureCount[0];
        [uses,pure,spec,f] var d = uses[pure ? spec[f] : f];
        [edge,d] while (edge[d]) {
            [pure,impl,seen,d,fnIndex,edge] var g = pure ? impl[seen[d]] : fnIndex[edge[d]];
            [g] if (g) {
                [pushEffect,reached,g,pending,tail] tail = pushEffect(reached[g,1],pending[tail,1],tail,g);
            } else {
                [bufIndex,edge,d] var b = bufIndex[edge[d]];
                [b] if (b) {
                    [mergeUse,listedMode,b,edgeMode,d] mergeUse(listedMode[b,1],edgeMode[d]);
                } else {
                    [edge,d] var key = edge[d];
                    [traceCalls] var rowId = traceCalls[0]+1;
                    [traceCall,traceBits,key,callMask,traceCalls,rowId] traceCall(
                        traceBits[(key-1)/32,1],callMask((key-1)%32),traceCalls[0,1],traceCalls[rowId,1],key,rowId);
                }
            }
            [d] d = d+1;
        }
    }
    [] return 0;
}
unverified proc showEffects(f) uses [isExempt,summarize,put,effectRecord,accessList,traceCalls,quote,nf,reached,pureCount,exempt,fnName] {
    // Finish the direct lists before reusing the table for the union.
    [put] put(",\"directEffects\":"); [effectRecord,f] effectRecord(f);
    [summarize,f] summarize(f);
    [accessList] accessList(1,0);
    [accessList] accessList(1,1);
    [put] put(",\"builtins\":[");
    [] var j = 1;
    [j,traceCalls] while (j<=traceCalls[0]) {
        [j] if (j>1) { [put] put(","); }
        [quote,traceCalls,j] quote(traceCalls[j]);
        [j] j = j+1;
    }
    [put] put("],\"exemptions\":[");
    [] j = 1;
    [] var found = 0;
    [j,nf] while (j<=nf[0]) {
        [isExempt,reached,j,pureCount,exempt] if (isExempt(reached[j],j,pureCount[0],exempt[j])) {
            [found] if (found) { [put] put(","); }
            [quote,fnName,j] quote(fnName[j]);
            [] found = 1;
        }
        [j] j = j+1;
    }
    [put] return put("]}");
}

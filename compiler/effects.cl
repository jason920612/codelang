// A direct access belongs to the owning procedure's dependency slot.
// List one record at a time in buffer declaration order. The write pass
// drains listedMode, including cells which were only read.
buffer edgeMode[65536];
buffer listedMode[513];
buffer peakCells[1025];

// Source (0), graph (1), direct effects (2), or a symbol query (3).
// Source and graph supply the first edge. Effect records supply the
// function and project its declared list to calls after recording buffers.
unverified proc effectRecord(f,mode) uses [argumentLabel,viewCells,spec,writeCount,updateCount,impl,seen,put,effectHead,fnName,exempt,num,cellsUsed,peakCells,arity,local,showEffects,uses,edge,bufIndex,mergeUse,listedMode,edgeMode] {
    [f] var d = f;
    [] var s = 0;
    [mode] var plain = mode<2;
    [plain] if (!plain) {
        [spec,f] s = spec[f];
        [uses,s,f] d = uses[s ? s : f];
        [put,effectHead,fnName,f,mode,s,exempt,viewCells] stream put(effectHead(fnName[f],mode,s,exempt[f],viewCells[s]));
        [viewCells,s] if (viewCells[s]) { [num,viewCells,s] num(viewCells[s]); }
        [writeCount,s] var writes = writeCount[s];
        [writes] if (writes) { [put,writes] put(writes>1 ? ",\"updates\":[" : ",\"updates\":"); }
        // Raw arguments and contracted writable parameters both use
        // the fixed prefix of local in declaration order.
        [s,writes] if (!s || writes) {
            [] var j = 0;
            [] var listed = 0;
            [j,arity,f] while (j<arity[f]) {
                [s,updateCount,j] if (!s || updateCount[s*8+j]) {
                    [put,argumentLabel,local,f,j,listed] stream put(argumentLabel(local[f*64+j],listed,0,1));
                    [] listed = 1;
                }
                [j] j = j+1;
            }
        }
        [s] if (s) {
            [put,writes] put(writes>1 ? "],\"localCells\":" : ",\"localCells\":"); [num,cellsUsed,f] num(cellsUsed[f]);
            [put] put(",\"peakCells\":"); [num,peakCells,f] num(peakCells[f]);
        } else {
            [d] var dep = d;
            [edge,dep] while (edge[dep]) {
                [bufIndex,edge,dep] var b = bufIndex[edge[dep]];
                [b] if (b) { [mergeUse,listedMode,b,edgeMode,dep] mergeUse(listedMode[b,1],edgeMode[dep]); }
                [dep] dep = dep+1;
            }
            [showEffects] showEffects(0);
        }
    }
    // Only raw effect records omit buffer edges. The first item emitted
    // has no comma even when a list starts with several buffers.
    [put,plain] put(plain ? "[" : ",\"calls\":[");
    [] var found = 0;
    [edge,d] while (edge[d]) {
        [plain,s,bufIndex,edge,d] if (plain || s || !bufIndex[edge[d]]) {
            [put,argumentLabel,s,fnName,impl,seen,d,edge,found,mode] stream put(argumentLabel(s ? fnName[impl[seen[d]]] : edge[d],found,0,mode!=0));
            [] found = 1;
        }
        [d] d = d+1;
    }
    [put,plain] put(plain ? "]" : "]}");
    [mode,showEffects,f] return mode==3 ? showEffects(f) : 0;
}
buffer reached[1025];
buffer pending[1025];
// A symbol query and a local graph query are separate commands. Use
// the same ordered name set for builtins and for calls at a local site.
// Module output traverses contracted definitions only.
// Follow only declared edges, once per reachable function, including cycles.
unverified proc summarize(entry) uses [pushEffect,reached,pending,calledFunction,uses,spec,edge,impl,seen,fnIndex,bufIndex,listedMode,mergeUse,edgeMode,traceCall,traceBits,callMask,traceCalls] {
    [] var head = 0;
    [pushEffect,reached,entry,pending] var tail = pushEffect(reached[entry,1],pending[0,1],0,entry);
    [head,tail] while (head<tail) {
        [pending,head] var f = pending[head];
        [head] head = head+1;
        [spec,f] var ruleId = spec[f];
        [uses,ruleId,f] var d = uses[ruleId ? ruleId : f];
        [edge,d] while (edge[d]) {
            [calledFunction,ruleId,impl,seen,d,fnIndex,edge] var g = calledFunction(ruleId,impl[seen[d]],fnIndex[edge[d]]);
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
// Direct accesses use zero, a transitive query supplies its function,
// and -1 selects the success diagnostic. Section 1 drains listedMode.
unverified proc showEffects(f) uses [summarize,put,reportLimit,accessPrefix,pureCount,reportSize,nb,traceCalls,nf,listedMode,reportMember,reached,exempt,multiResult,spec,reportLabel,bufName,fnName] {
    [f] if (f>0) { [summarize,f] summarize(f); }
    [f] var section = f<0 ? 4 : 0;
    [section,f,reportLimit] while (section<reportLimit(f)) {
        [put,accessPrefix,f,section,pureCount] stream put(accessPrefix("0123456789",f,section,pureCount[0]));
        [reportSize,section,nb,traceCalls,nf] var sizeOfList = reportSize(section,nb[0],traceCalls[0],nf[0]);
        [] var j = 1;
        [] var found = 0;
        [j,sizeOfList] while (j<=sizeOfList) {
            [reportMember,section,listedMode,j,reached,pureCount,exempt,multiResult,spec] var selected =
                reportMember(section,listedMode[section<2 ? j : 0,1],reached[j],j,pureCount[0],exempt[j],multiResult[spec[j]]);
            [selected] if (selected) {
                [put,reportLabel,section,bufName,j,traceCalls,fnName,found] stream put(reportLabel(
                    section<2 ? bufName[j] : section==2 ? traceCalls[j] : fnName[j],found,section));
                [] found = 1;
            }
            [j] j = j+1;
        }
        [section] section = section+1;
    }
    [put,f] return put(f<0 ? "]}\n" : f ? "]}" : "]");
}

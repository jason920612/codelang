// A direct access belongs to the owning procedure's dependency slot.
// List one record at a time in buffer declaration order. The write pass
// drains listedMode, including cells which were only read.
buffer edgeMode[65536];
buffer listedMode[513];
buffer peakCells[1025];

unverified proc effectRecord(f,query) uses [argumentLabel,viewCells,spec,writeCount,updateCount,parameter,impl,seen,put,quote,fnName,exempt,num,cellsUsed,peakCells,arity,local,showEffects,uses,edge,bufIndex,mergeUse,listedMode,edgeMode] {
    [query] if (query) { [put] put(",\"directEffects\":"); }
    [put] put("{\"name\":"); [quote,fnName,f] quote(fnName[f]);
    [spec,f] var ruleId = spec[f];
    [ruleId,f] var s = ruleId ? ruleId : f;
    [ruleId] if (ruleId) {
        [put] put(",\"unverified\":"); [put,exempt,f] put(exempt[f] ? "true" : "false");
        [viewCells,s] if (viewCells[s]) { [put] put(",\"inputCells\":"); [num,viewCells,s] num(viewCells[s]); }
        // List each writable parameter once in signature order.
        [writeCount,s] var writes = writeCount[s];
        [writes] if (writes) {
            [put,writes] put(writes>1 ? ",\"updates\":[" : ",\"updates\":");
            [] var pos = 0;
            [] var listed = 0;
            [pos,arity,f] while (pos<arity[f]) {
                [s,pos] var p = s*8+pos;
                [updateCount,p] if (updateCount[p]) {
                    [put,argumentLabel,parameter,p,listed] stream put(argumentLabel(parameter[p],listed,0,1));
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
            [put,argumentLabel,local,f,j] stream put(argumentLabel(local[f*64+j],j,0,1));
            [j] j = j+1;
        }
        // Project declared buffer edges once for both access lists.
        [uses,s] var dep = uses[s];
        [edge,dep] while (edge[dep]) {
            [bufIndex,edge,dep] var b = bufIndex[edge[dep]];
            [b] if (b) { [mergeUse,listedMode,b,edgeMode,dep] mergeUse(listedMode[b,1],edgeMode[dep]); }
            [dep] dep = dep+1;
        }
        [showEffects] showEffects(0);
    }
    // Calls keep their declared dependency order in both dialects.
    [put] put(",\"calls\":[");
    [uses,s] var d = uses[s];
    [] var found = 0;
    [edge,d] while (edge[d]) {
        [ruleId,bufIndex,edge,d] if (ruleId || !bufIndex[edge[d]]) {
            [put,argumentLabel,ruleId,fnName,impl,seen,d,edge,found] stream put(argumentLabel(ruleId ? fnName[impl[seen[d]]] : edge[d],found,0,1));
            [] found = 1;
        }
        [d] d = d+1;
    }
    [put] put("]}");
    [query,showEffects,f] return query ? showEffects(f) : 0;
}
// Store direct edges once. The whole surface is checked before publishing
// any result. No transitive lists are duplicated in this file.
// Use the same dependency order as graph and source for contracted
// definitions. Raw procedures retain their declaration order.
unverified proc effects() uses [put,nb,bufferLabel,bufName,num,size,nf,pureCount,schedule,effectRecord] {
    [put] put("{\"version\":1,\"buffers\":[");
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [put,bufferLabel,bufName,b] stream put(bufferLabel(bufName[b],b,1));
        [num,size,b] num(size[b]); [put] put("]");
        [b] b = b+1;
    }
    [put] put("],\"functions\":[");
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [f] if (f>1) { [put] put(","); }
        [effectRecord,f,pureCount,schedule] effectRecord(f<=pureCount[0] ? schedule[f-1] : f,0);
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

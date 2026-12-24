// Binding records direct accesses, including the difference between an
// indexed destination and a read of its subscript. Row zero is reserved
// for the union at the single symbol selected by the context command.
buffer readsBuffer[263169];
buffer writesBuffer[263169];
buffer peakCells[513];

unverified proc resources() uses [pureCount,schedule,uses,spec,edge,max,peakCells,impl,seen,cellsUsed] {
    [] var j = 0;
    [j,pureCount] while (j<pureCount[0]) {
        [schedule,j] var f = schedule[j];
        [uses,spec,f] var d = uses[spec[f]];
        [] var nested = 0;
        [edge,d] while (edge[d]) {
            [max,nested,peakCells,impl,seen,d] nested = max(nested,peakCells[impl[seen[d]]]);
            [d] d = d+1;
        }
        [peakCells,f,cellsUsed,nested] peakCells[f] = cellsUsed[f]+nested;
        [j] j = j+1;
    }
    [] return 0;
}
unverified proc accessList(f,writing) uses [put,nb,effectIndex,writesBuffer,readsBuffer,quote,bufName] {
    [put] put("[");
    [] var b = 1;
    [] var found = 0;
    [b,nb] while (b<=nb[0]) {
        [effectIndex,f,b] var idx = effectIndex(f,b);
        [writing,writesBuffer,idx,readsBuffer] if (writing ? writesBuffer[idx] : readsBuffer[idx]) {
            [found] if (found) { [put] put(","); }
            [quote,bufName,b] quote(bufName[b]);
            [] found = 1;
        }
        [b] b = b+1;
    }
    [put] return put("]");
}
unverified proc accessSummary(f) uses [put,accessList] {
    [put] put("\"reads\":"); [accessList,f] accessList(f,0);
    [put] put(",\"writes\":"); [accessList,f] return accessList(f,1);
}
unverified proc effectRecord(f) uses [viewCells,spec,writeCount,updateCount,parameter,impl,seen,put,quote,fnName,pureCount,exempt,num,cellsUsed,peakCells,arity,local,accessSummary,uses,edge,bufIndex] {
    [put] put("{\"name\":"); [quote,fnName,f] quote(fnName[f]);
    [f,pureCount] if (f<=pureCount[0]) {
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
        [put] put(",\"calls\":[");
        [uses,spec,f] var linkStart = uses[spec[f]];
        [linkStart] var offset = linkStart;
        [edge,offset] while (edge[offset]) {
            [offset,linkStart] if (offset!=linkStart) { [put] put(","); }
            [quote,fnName,impl,seen,offset] quote(fnName[impl[seen[offset]]]);
            [offset] offset = offset+1;
        }
        [put] put("]");
    } else {
        [put] put(",\"unverified\":true,\"args\":[");
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [j] if (j) { [put] put(","); }
            [quote,local,f,j] quote(local[f*64+j]);
            [j] j = j+1;
        }
        [put] put("],"); [accessSummary,f] accessSummary(f);
        [put] put(",\"calls\":[");
        [uses,f] var d = uses[f];
        [] var found = 0;
        [edge,d] while (edge[d]) {
            [bufIndex,edge,d] if (!bufIndex[edge[d]]) {
                [found] if (found) { [put] put(","); }
                [quote,edge,d] quote(edge[d]);
                [] found = 1;
            }
            [d] d = d+1;
        }
        [put] put("]");
    }
    [put] return put("}");
}
// Store direct edges once. The whole surface is checked before publishing
// any result. No transitive lists are duplicated in this file.
// Use the same dependency order as graph and source for contracted
// definitions. Raw procedures retain their declaration order.
unverified proc effects() uses [resources,put,nb,quote,bufName,num,size,nf,pureCount,schedule,effectRecord] {
    [resources] resources();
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
buffer reached[513];
buffer pending[513];
buffer intrinsic[64];
buffer intrinsicCount[1];
unverified proc remember(name) uses [intrinsicCount,intrinsic,error] {
    [intrinsicCount] var j = intrinsicCount[0];
    [j] while (j>0) {
        [j] j = j-1;
        [intrinsic,j,name] if (intrinsic[j]==name) { [] return 0; }
    }
    [intrinsicCount] if (intrinsicCount[0]>=64) { [error] error("limit"); }
    [intrinsic,intrinsicCount,name] intrinsic[intrinsicCount[0]] = name;
    [intrinsicCount] intrinsicCount[0] = intrinsicCount[0]+1;
    [] return 0;
}
// Follow only declared edges, once per reachable function, including cycles.
unverified proc summarize(entry) uses [pushEffect,reached,pending,pureCount,uses,spec,edge,impl,seen,fnIndex,bufIndex,effectIndex,readsBuffer,writesBuffer,remember] {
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
                [reached,g] if (!reached[g]) {
                    [pushEffect,reached,g,pending,tail] tail = pushEffect(reached[g,1],pending[tail,1],tail,g);
                }
            } else {
                [bufIndex,edge,d] var b = bufIndex[edge[d]];
                [b] if (b) {
                    [effectIndex,f,b] var idx = effectIndex(f,b);
                    [readsBuffer,idx] if (readsBuffer[idx]) { [readsBuffer,b] readsBuffer[b] = 1; }
                    [writesBuffer,idx] if (writesBuffer[idx]) { [writesBuffer,b] writesBuffer[b] = 1; }
                } else { [remember,edge,d] remember(edge[d]); }
            }
            [d] d = d+1;
        }
    }
    [] return 0;
}
unverified proc showEffects(f) uses [resources,summarize,put,effectRecord,accessSummary,intrinsicCount,quote,intrinsic,nf,reached,pureCount,exempt,fnName] {
    [resources] resources();
    [summarize,f] summarize(f);
    [put] put(",\"directEffects\":"); [effectRecord,f] effectRecord(f);
    [put] put(",\"reachableEffects\":{"); [accessSummary] accessSummary(0);
    [put] put(",\"builtins\":[");
    [] var j = 0;
    [j,intrinsicCount] while (j<intrinsicCount[0]) {
        [j] if (j) { [put] put(","); }
        [quote,intrinsic,j] quote(intrinsic[j]);
        [j] j = j+1;
    }
    [put] put("],\"exemptions\":[");
    [] j = 1;
    [] var found = 0;
    [j,nf] while (j<=nf[0]) {
        [reached,j,pureCount,exempt] if (reached[j] && (j>pureCount[0] || exempt[j])) {
            [found] if (found) { [put] put(","); }
            [quote,fnName,j] quote(fnName[j]);
            [] found = 1;
        }
        [j] j = j+1;
    }
    [put] return put("]}");
}

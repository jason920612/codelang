unverified proc describe(name,f,b) uses [body,put,quote,pureCount,showLocation,fnLine,spec,intentLine,showSource,bufLine,num,size] {
    [put] put("{\"name\":"); [quote,name] quote(name);
    [put] put(",\"kind\":"); [quote,f,pureCount,b,body] quote(f ? (f<=pureCount[0] && !body[f] ? "fn" : "proc") : (b ? "buffer" : "builtin"));
    [f] if (f) {
        [put] put(",\"location\":"); [showLocation,fnLine,f] showLocation(fnLine[f]);
        [f,pureCount] if (f<=pureCount[0]) {
            [put] put(",\"intentLocation\":"); [showLocation,intentLine,spec,f] showLocation(intentLine[spec[f]]);
            [put] put(",\"contract\":"); [showSource,f] showSource(f,3);
        } else { [put] put(",\"unverified\":true"); }
    }
    [b] if (b) {
        [put] put(",\"location\":"); [showLocation,bufLine,b] showLocation(bufLine[b]);
        [put] put(",\"size\":"); [num,size,b] num(size[b]);
    }
    [put] return put("}");
}
unverified proc context(name) uses [emitWaves,body,effectRecord,fnIndex,bufIndex,issue,put,describe,calledFunction,showSource,spec,uses,edge,impl,seen,fnName,nf,has,contract] {
    [fnIndex,name] var f = fnIndex[name];
    [bufIndex,name] var b = bufIndex[name];
    [f,b] if (!(f || b)) { [issue,name] issue(1,"unknown-symbol",name); }
    [put] put("{\"symbol\":"); [describe,name,f,b] describe(name,f,b);
    [f] if (f) { [effectRecord,f] effectRecord(f,3); }
    [f,spec] var ruleId = spec[f];
    [ruleId,body,f] if (ruleId && !body[f]) { [emitWaves,f] emitWaves(f,0); }
    [put] put(",\"definition\":");
    [f] if (f) { [showSource,f] showSource(f,1); } else { [put] put("null"); }
    [put] put(",\"dependencies\":[");
    [uses,ruleId,f] var list = uses[ruleId ? ruleId : f];
    [list] var d = list;
    [edge,d] while (edge[d]) {
        [d,list] if (d!=list) { [put] put(","); }
        [calledFunction,ruleId,impl,seen,d,fnIndex,edge] var g = calledFunction(ruleId,impl[seen[d]],fnIndex[edge[d]]);
        [describe,g,fnName,edge,d,bufIndex] describe(g ? fnName[g] : edge[d],g,g ? 0 : bufIndex[edge[d]]);
        [d] d = d+1;
    }
    [put] put("],\"dependents\":[");
    [] var i = 1;
    [] var found = 0;
    [i,nf] while (i<=nf[0]) {
        [i,spec,ruleId,has,uses,contract,f,name] var direct = spec[i] ? (ruleId && has(uses[spec[i]],contract[f],1,-1,1)) : has(uses[i],name,1,-1,1);
        [direct] if (direct) {
            [found] if (found) { [put] put(","); }
            [describe,fnName,i] describe(fnName[i],i,0);
            [] found = 1;
        }
        [i] i = i+1;
    }
    [put] return put("]}\n");
}

// Each graph is local to one function. IDs are assigned in declaration order,
// not by token, source line or a reusable storage slot. Build the dictionary
// before printing anything so an unknown name never emits a partial graph.
// At most 8 parameters, 16383 statements, 512 buffers and one implicit result.
// Row zero stores the count. Positive rows store (location, kind, name).
buffer traceRows[16905];
buffer traceSlots[64];
buffer traceGlobal[513];
buffer traceVar[16384];
// Selector and output flags. Bit zero requests links, bit one selects raw bindings.
buffer traceFilter[2];

unverified proc traceBindings(f,s,i) uses [arity,traceRows,traceSlots,traceParameter,traceParameterCell,traceDeclare,local,argLine,body,intentLine,nodeCount,nodeName,nodeIdLine,uses,edge,bufIndex,traceGlobal,bufLine,nf,bodyStop,stTop,action,traceVar,variable,varLine] {
    // The verified declaration returns the next slot. Contracted procedures
    // have one implicit result, dataflow nodes keep their source order.
    [] var j = 0;
    [j,arity,f,s,nodeCount] while (j<arity[f]+(s ? nodeCount[f] : 0)) {
        [j,arity,f] if (j<arity[f]) {
            [traceDeclare,traceRows,traceSlots,j,local,traceParameterCell,f,arity,argLine,s,traceParameter] j = traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceSlots[j,1],
                local[traceParameterCell(f,j,arity[f])],0,argLine[(s ? s : f)*8+j],traceParameter(j,arity[f]));
        } else {
            [f,j,arity] var d = f*32+j-arity[f];
            [traceDeclare,traceRows,traceSlots,j,i,nodeName,d,intentLine,s,nodeIdLine] j = traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceSlots[j,1],
                i ? "result" : nodeName[d],i || nodeName[d]=="result" ? 1 : 2,
                i ? intentLine[s] : nodeIdLine[d],j+1);
        }
    }
    [s,uses,f] var list = s ? 0 : uses[f];
    [list,edge] while (list && edge[list]) {
        [bufIndex,edge,list] var b = bufIndex[edge[list]];
        [b] if (b) {
            [traceGlobal,b,traceDeclare,traceRows,edge,list,bufLine] traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceGlobal[b,1],edge[list],3,bufLine[b],0);
        }
        [list] list = list+1;
    }
    // Both readers allocate the parent before its branches. This pass
    // assigns declaration IDs only. traceBlock still controls visibility.
    [f] var stop = -f;
    [i,stop] while (i && stop<0) {
        [bodyStop,stop,nf,body,stTop] stop = bodyStop(-stop,nf[0],-stop<nf[0] ? body[1-stop] : 0,stTop[0]);
    }
    [i,stop] while (i && i<stop) {
        [action,i] if (action[i]=="var") {
            [traceVar,traceRows,i,traceDeclare,variable,varLine] traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceVar[i,1],variable[i],4,varLine[i],0);
        }
        [i] i = i+1;
    }
    [] return 0;
}
// A positive function ID starts its dictionary and selects matching bindings.
// With f == 0 the selector is 0 for reads, 1 for writes or 2 to discard.
// takeAccess clears each mode on the final pass, including filtered sites.
unverified proc traceDictionary(f,selector) uses [isExempt,traceHeader,traceFilter,traceRows,traceMatch,issue,fnLine,put,traceFields,fnName,pureCount,exempt,num,traceKind,showLocation,tokenPosition,tokenKind,tokenText,traceRefs,traceMode,takeAccess] {
    [] var pos = 1;
    [f] if (f) {
        [traceFilter,selector] traceFilter[0] = selector;
        [pos,traceRows,traceMatch,selector] while (pos<=traceRows[0] && !traceMatch(selector,"--locals",traceRows[pos])) { [pos] pos = pos+1; }
        [selector,pos,traceRows] if (selector!="--locals" && pos>traceRows[0]) { [issue,fnLine,f,selector] issue(fnLine[f],"unknown-variable",selector); }
        [put,traceHeader,fnName,f,selector,isExempt,pureCount,exempt] stream put(traceHeader(fnName[f],selector,isExempt(1,f,pureCount[0],exempt[f])));
        [] var j = 1;
        [j,traceRows] while (j<=traceRows[0]) {
            [j] if (j>1) { [put] put(","); }
            [put] put("{\"id\":"); [num,j] num(j);
            [put,traceFields,tokenText,traceRows,j,traceKind,tokenKind] stream put(traceFields(tokenText(traceRows[j]),traceKind(tokenKind(traceRows[j]))));
            [showLocation,tokenPosition,traceRows,j] showLocation(tokenPosition(traceRows[j]));
            [put] put("}");
            [j] j = j+1;
        }
        [put] put("],\"matches\":[");
    }
    [] var printed = 0;
    [pos,f,traceRows,traceRefs] while (pos<=(f ? traceRows[0] : traceRefs[0])) {
        [f,pos,traceRefs] var id = f ? pos : traceRefs[pos];
        [] var selected = 0;
        [f] if (f) { [traceMatch,id,selector,traceRows] selected = traceMatch(selector,"--locals",traceRows[id]); }
        else { [takeAccess,traceMode,id,selector] selected = takeAccess(traceMode[id,1],selector); }
        [selected] if (selected) {
            [printed] if (printed) { [put] put(","); }
            [num,id] num(id);
            [] printed = 1;
        }
        [pos] pos = pos+1;
    }
    [f,put] return f ? put("],\"sites\":[") : 0;
}

// Count, 576 distinct binding IDs and one spare row. A repeat at
// full capacity borrows the spare without changing it. Only the
// touched modes need clearing before moving on to another site.
buffer traceRefs[578];
buffer traceMode[16905];

// Call and site tables for context queries. The macOS project loads
// only the call tables from calls.cl.
buffer traceCalls[1057];
// One bit per possible name. The ordered call list also tells us exactly
// which rows to clear once the site has been consumed, even if filtered.
buffer traceBits[2048];
buffer traceSite[1];
buffer tracePrinted[1];

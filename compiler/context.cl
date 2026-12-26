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

unverified proc traceEmit(k,at,list,parent,arm,subject,value,extra) uses [traceRoot,traceExpr,traceVar,lengthName,traceSiteId,traceSite,traceFilter,traceMatch,traceRows,traceRefs,tracePrinted,put,num,quote,showLocation,effectRecord,traceDictionary,traceCalls,traceBits] {
    [traceFilter] var raw = traceFilter[1]/2;
    [traceRoot,k,extra] var mode = traceRoot(k,extra);
    [mode,traceVar,extra] var defines = mode==-1 ? traceVar[extra] : mode==-2 ? extra : 0;
    // A dynamic length has no node. Both tree walks otherwise visit
    // the destination or update index before the value.
    [mode] if (mode>0) { [traceExpr,extra,raw,mode] traceExpr(extra,raw,mode,0); }
    [value] if (value) { [traceExpr,value,raw] traceExpr(value,raw,1,0); }
    [defines] if (defines) { [traceExpr,defines] traceExpr(0,defines,2,0); }
    [traceSiteId,traceSite,parent] var current = traceSiteId(traceSite,parent);
    [traceFilter] var selector = traceFilter[0];
    [subject,traceMatch,traceRows,selector] var hit = subject ? traceMatch(selector,"--locals",traceRows[subject]) : selector=="--locals";
    [traceRefs] var j = traceRefs[0];
    [j,hit] while (j && !hit) {
        [traceMatch,selector,traceRows,traceRefs,j] hit = traceMatch(selector,"--locals",traceRows[traceRefs[j]]);
        [j] j = j-1;
    }
    [hit] if (hit) {
        [tracePrinted,put] put(tracePrinted[0] ? ",{\"id\":" : "{\"id\":");
        [tracePrinted] tracePrinted[0] = 1;
        [num,current] num(current);
        [put] put(",\"kind\":"); [quote,k] quote(k);
        [put] put(",\"location\":"); [showLocation,at] showLocation(at);
        [put] put(",\"parent\":"); [num,parent] num(parent);
        [put] put(",\"arm\":"); [quote,arm] quote(arm);
        [put] put(",\"depends\":"); [effectRecord,list] effectRecord(list,1);
        [put] put(",\"reads\":["); [traceDictionary] traceDictionary(0,0);
        [put] put("],\"writes\":["); [traceDictionary] traceDictionary(0,1);
        [put] put("],\"targets\":["); [subject] if (subject) { [num,subject] num(subject); }
        [put] put("],\"calls\":[");
    } else {
        [traceDictionary] traceDictionary(0,2);
    }
    [] j = 1;
    [j,traceCalls] while (j<=traceCalls[0]) {
        [hit] if (hit) {
            [j] if (j>1) { [put] put(","); }
            [quote,traceCalls,j] quote(traceCalls[j]);
        }
        [traceBits,traceCalls,j] traceBits[(traceCalls[j]-1)/32] = 0;
        [j] j = j+1;
    }
    [hit] if (hit) {
        [put] put("]");
        [traceFilter] if (traceFilter[1]%2) {
            // A dynamic length is the first reference of a declaration,
            // before its initializer and the write to the new binding.
            [mode,lengthName,extra,traceRefs] var length = mode==-1 && lengthName[extra] ? traceRefs[1] : 0;
            [put] put(",\"links\":{\"value\":"); [num,value] num(value);
            [put] put(",\"destination\":"); [num,mode,extra] num(mode==2 ? extra : 0);
            [put] put(",\"index\":"); [num,mode,extra] num(mode==1 ? extra : 0);
            [put] put(",\"length\":"); [num,length] num(length);
            [put] put(",\"defines\":"); [num,defines] num(defines);
            [put] put(",\"nodes\":[");
            [mode] if (mode>0) { [traceExpr,extra,raw,mode] traceExpr(extra,raw,mode,1); }
            [value] if (value) { [traceExpr,value,raw,mode] traceExpr(value,raw,1,mode>0 ? 2 : 1); }
            [put] put("]}");
        }
        [put] put("}");
    }
    [traceRefs] traceRefs[0] = 0;
    [traceCalls] traceCalls[0] = 0;
    [current] return current;
}

// The lexical walk mirrors bindFlow/checkBlock. Enter a declaration only
// after its initializer. Children may replace slots at or above n.
unverified proc traceBlock(f,i,n,raw,parent,arm) uses [action,lhs,traceExpr,lengthName,traceRows,traceSlots,lengthSlot,rhs,slot,traceVar,arity,traceSlot,variable,varLine,traceEmit,stLine,deps,invExpr,invLine,rankLine,invDeps,rankExpr,rankDeps,yes,no,traceBlock,after,split,splitSlot,issue,splitLine] {
    [i] while (i) {
        [action,i] var k = action[i];
        [lengthName,i] if (lengthName[i]) {
            [traceExpr,traceSlots,lengthSlot,i] traceExpr(0,traceSlots[lengthSlot[i]],1,0);
        }
        [k,traceSlots,slot,rhs,i] var subject = k=="seal" || k=="release" ? traceSlots[slot[rhs[i]]] : 0;
        [k,i,raw,arity,f,lhs] var extra = k=="var" ? i : k=="return" && !raw ? arity[f]+1 : lhs[i];
        [traceEmit,k,stLine,i,deps,parent,arm,subject,rhs,extra] var site = traceEmit(k,stLine[i],deps[i],parent,arm,subject,subject ? 0 : rhs[i],extra);
        [k] if (k=="var") {
            [traceSlot,traceSlots,n,traceVar,i,traceRows,variable,varLine] traceSlot(
                traceSlots,n,traceVar[i],traceRows[0],traceRows[traceVar[i]],variable[i],varLine[i]);
            [n] n = n+1;
        }
        [invExpr,i] if (invExpr[i]) {
            [traceEmit,invLine,i,invDeps,site,invExpr] traceEmit("invariant",invLine[i],invDeps[i],site,"proof",0,invExpr[i],0);
            [traceEmit,rankLine,i,rankDeps,site,rankExpr] traceEmit("decreases",rankLine[i],rankDeps[i],site,"proof",0,rankExpr[i],0);
        }
        [yes,i] if (yes[i]) { [traceBlock,f,yes,i,n,raw,site,k] traceBlock(f,yes[i],n,raw,site,k=="while" ? "body" : "then"); }
        [no,i] if (no[i]) { [traceBlock,f,no,i,n,raw,site] traceBlock(f,no[i],n,raw,site,"else"); }
        [after,i] i = after[i];
    }
    // A split follows either form of body and belongs to the root only.
    [parent,split,f] if (!parent && split[f]) {
        [splitSlot,f] var idx = splitSlot[f];
        [idx] if (idx<0) { [issue,splitLine,f,split] issue(splitLine[f],"unknown-value",split[f]); }
        [traceExpr,traceSlots,idx] traceExpr(0,traceSlots[idx],1,0);
        [traceEmit,splitLine,f] traceEmit("split",splitLine[f],0,0,"proof",0,0,0);
    }
    [] return 0;
}
unverified proc traceNodes(f,s) uses [pre,traceEmit,preLine,updateSize,updateLine,updateParam,updateValue,updateIndex,multiResult,postLine,post,body,nodeCount,order,nodeName,nodeLine,nodeDeps,nodeExpr,arity,traceParameter,dataSlot] {
    [pre,s] if (pre[s]) {
        [traceEmit,preLine,s,pre] traceEmit("requires",preLine[s],0,0,"contract",0,pre[s],0);
    }
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [traceEmit,updateLine,u,traceParameter,updateParam,s,arity,f,updateValue,updateIndex] traceEmit(
            "updates",updateLine[u],0,0,"contract",traceParameter(updateParam[u]-s*8,arity[f]),updateValue[u],updateIndex[u]);
        [k] k = k+1;
    }
    [traceEmit,multiResult,s,postLine,post] traceEmit(multiResult[s] ? "allows" : "ensures",postLine[s],0,0,"contract",0,post[s],0);
    // bindUpdate rejects updates on dataflow functions, so their first
    // node always starts at k == 0. Procedures use traceBlock instead.
    [body,f,k,nodeCount] while (!body[f] && k<nodeCount[f]) {
        [order,f,k] var d = order[f*32+k];
        [traceEmit,nodeName,d,nodeLine,nodeDeps,nodeExpr,dataSlot,arity,f,nodeCount] traceEmit(
            nodeName[d]=="result" ? "return" : "let",nodeLine[d],nodeDeps[d],0,"body",0,nodeExpr[d],dataSlot(0,arity[f],f,d,nodeCount[f])+1);
        [k] k = k+1;
    }
    [] return 0;
}
// Entries stream to stdout. Only the active function's dictionary is live.
// Each slot and buffer must be installed by traceBindings or traceBlock
// before it is read, just as in the original scope check.
unverified proc localGraph(f,name,links) uses [startTrace,traceRows,traceSite,tracePrinted,traceRefs,traceCalls,pureCount,spec,traceBindings,body,traceDictionary,traceFilter,traceNodes,traceBlock,arity,put] {
    [startTrace,traceRows,traceSite,tracePrinted,traceRefs,traceCalls] startTrace(traceRows[0,1],traceSite,tracePrinted,traceRefs[0],traceCalls[0]);
    [f,pureCount,spec] var s = f<=pureCount[0] ? spec[f] : 0;
    [traceBindings,f,s,body] traceBindings(f,s,body[f]);
    [traceDictionary,f,name] traceDictionary(f,name);
    [traceFilter,links,s] traceFilter[1] = 2*!s+links;
    [s] if (s) { [traceNodes,f,s] traceNodes(f,s); }
    [traceBlock,f,body,arity,s] traceBlock(f,body[f],arity[f],!s,0,"body");
    [put] return put("]}");
}

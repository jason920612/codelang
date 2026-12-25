// Each graph is local to one function. IDs are assigned in declaration order,
// not by token, source line or a reusable storage slot. Build the dictionary
// before printing anything so an unknown name never emits a partial graph.
// At most 8 parameters, 16383 statements, 512 buffers and one implicit result.
buffer traceName[16905];
buffer traceKind[16905];
buffer traceLine[16905];
buffer traceSlots[64];
buffer traceGlobal[513];
buffer traceVar[16384];
// Selector and output mode (0 summary, 1 contracted, 2 raw).
buffer traceFilter[2];

unverified proc traceDeclare(name,k,at) uses [traceName,nextIndex,issue,publishBinding,traceKind,traceLine] {
    [traceName,nextIndex] var id = nextIndex(traceName[0],16905);
    [id] if (!id) { [issue,at,name] issue(at,"limit",name); }
    [publishBinding,traceName,traceKind,traceLine,id,name,k,at] return publishBinding(traceName[0,1],traceName[id,1],traceKind[id,1],traceLine[id,1],id,name,k,at);
}
unverified proc traceLocals(i) uses [action,traceVar,traceDeclare,variable,varLine,yes,no,traceLocals,after] {
    [i] while (i) {
        [action,i] if (action[i]=="var") {
            [traceVar,i,traceDeclare,variable,varLine] traceVar[i] = traceDeclare(variable[i],"local",varLine[i]);
        }
        [yes,i] if (yes[i]) { [traceLocals,yes,i] traceLocals(yes[i]); }
        [no,i] if (no[i]) { [traceLocals,no,i] traceLocals(no[i]); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc traceBindings(f,s) uses [arity,traceSlots,traceSlot,traceParameter,traceParameterCell,traceDeclare,local,argLine,body,intentLine,nodeCount,nodeName,nodeIdLine,uses,edge,bufIndex,traceGlobal,bufLine,traceLocals] {
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [traceParameterCell,f,j,arity] var pos = traceParameterCell(f,j,arity[f]);
        [traceDeclare,local,pos,argLine,s,f,j] var id = traceDeclare(local[pos],"parameter",argLine[(s ? s : f)*8+j]);
        [traceSlot,traceSlots,j,id,traceParameter,arity,f] traceSlot(traceSlots,j,id,traceParameter(j,arity[f]));
        [j] j = j+1;
    }
    [s] if (s) {
        [body,f] if (body[f]) {
            // The result slot belongs to the postcondition only. Body locals
            // can subsequently use that slot, but never the same binding ID.
            [traceSlot,traceSlots,j,traceDeclare,intentLine,s] traceSlot(traceSlots,j,traceDeclare("result","result",intentLine[s]),0);
        } else {
            // Install all lets before looking at any forward references.
            [] var t = 0;
            [t,nodeCount,f] while (t<nodeCount[f]) {
                [f,t] var d = f*32+t;
                [traceSlot,traceSlots,j,t,traceDeclare,nodeName,d,nodeIdLine] traceSlot(traceSlots,j+t,traceDeclare(nodeName[d],nodeName[d]=="result" ? "result" : "let",nodeIdLine[d]),0);
                [t] t = t+1;
            }
        }
    } else {
        [uses,f] var list = uses[f];
        [edge,list] while (edge[list]) {
            [bufIndex,edge,list] var b = bufIndex[edge[list]];
            [b] if (b) { [traceGlobal,b,traceDeclare,edge,list,bufLine] traceGlobal[b] = traceDeclare(edge[list],"buffer",bufLine[b]); }
            [list] list = list+1;
        }
    }
    [traceLocals,body,f] return traceLocals(body[f]);
}
unverified proc traceDictionary(f,name) uses [isExempt,traceFilter,traceName,traceMatch,issue,fnLine,put,quote,fnName,pureCount,exempt,num,traceKind,showLocation,traceLine] {
    [traceFilter,name] traceFilter[0] = name;
    [] var j = 1;
    [j,traceName,traceMatch,name] while (j<=traceName[0] && !traceMatch(name,"--locals",traceName[j])) { [j] j = j+1; }
    [name,j,traceName] if (name!="--locals" && j>traceName[0]) { [issue,fnLine,f,name] issue(fnLine[f],"unknown-variable",name); }
    [put] put("{\"function\":"); [quote,fnName,f] quote(fnName[f]);
    [put] put(",\"variable\":");
    [name] if (name=="--locals") { [put] put("null"); } else { [quote,name] quote(name); }
    [put] put(",\"unverified\":"); [put,isExempt,f,pureCount,exempt] put(isExempt(1,f,pureCount[0],exempt[f]) ? "true" : "false");
    [put] put(",\"bindings\":[");
    [] j = 1;
    [j,traceName] while (j<=traceName[0]) {
        [j] if (j>1) { [put] put(","); }
        [put] put("{\"id\":"); [num,j] num(j);
        [put] put(",\"name\":"); [quote,traceName,j] quote(traceName[j]);
        [put] put(",\"kind\":"); [quote,traceKind,j] quote(traceKind[j]);
        [put] put(",\"location\":"); [showLocation,traceLine,j] showLocation(traceLine[j]);
        [put] put("}");
        [j] j = j+1;
    }
    [put] put("],\"matches\":[");
    [] j = 1;
    [] var printed = 0;
    [j,traceName] while (j<=traceName[0]) {
        [traceMatch,j,name,traceName] if (traceMatch(name,"--locals",traceName[j])) {
            [printed] if (printed) { [put] put(","); }
            [num,j] num(j);
            [] printed = 1;
        }
        [j] j = j+1;
    }
    [put] return put("],\"sites\":[");
}

// Count, 576 distinct binding IDs and one spare row. A repeat at
// full capacity borrows the spare without changing it. Only the
// touched modes need clearing before moving on to another site.
buffer traceRefs[578];
buffer traceMode[16905];
buffer traceCalls[1057];
// One bit per possible name. The ordered call list also tells us exactly
// which rows to clear once the site has been consumed, even if filtered.
buffer traceBits[2048];
buffer traceSite[1];
buffer tracePrinted[1];

// Pass zero collects the summary. Only selected sites get a second,
// postorder walk. Pass one starts a list, pass two appends to a list.
// Both passes use the same binding, operand order and borrowing mode.
unverified proc traceExpr(e,raw,mode,pass) uses [op,target,traceRef,traceRefs,traceMode,traceName,traceGlobal,traceSlots,slot,traceCall,callMask,traceBits,traceCalls,nextIndex,issue,val,pureCount,spec,updateCount,count,child,traceExpr,traceOperand,traceInputMode,put,num,quote,loc,sourceLine,showNumber,traceParameter,arity,local,traceParameterCell] {
    [op,e] var k = op[e];
    [target,e] var g = target[e];
    [] var binding = 0;
    [k] if (k=="id" || k=="at" || k=="slice" || k=="span") {
        [raw,g,traceGlobal,traceSlots,slot,e] binding = raw && g ? traceGlobal[g] : traceSlots[slot[e]];
        [pass] if (!pass) {
            [traceRef,traceRefs,traceMode,traceName,binding,mode] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[binding,1],binding,mode,traceName[0]);
        }
    }
    [] var calleeSpec = 0;
    [k] if (k=="call") {
        [pass] if (!pass) {
            [val,e] var key = val[e];
            [nextIndex,traceCalls] var rowId = nextIndex(traceCalls[0],1057);
            [rowId] if (!rowId) { [issue] issue(1,"limit","callees"); }
            [traceCall,traceBits,key,callMask,traceCalls,rowId] traceCall(
                traceBits[(key-1)/32,1],callMask((key-1)%32),traceCalls[0,1],traceCalls[rowId,1],key,rowId);
        }
        [g,pureCount] if (g && g<=pureCount[0]) { [spec,g] calleeSpec = spec[g]; }
    }
    [] var j = 0;
    [j,count,e] while (j<count[e]) {
        [traceOperand,child,e,j,count] var a = traceOperand(child[e*8,8],e,j,count[e]);
        [traceInputMode,calleeSpec,updateCount,j] var useMode = traceInputMode(calleeSpec,updateCount[calleeSpec*8+j]);
        [traceExpr,a,raw,useMode,pass] traceExpr(a,raw,useMode,pass);
        [pass] if (pass) { [] pass = 2; }
        [j] j = j+1;
    }
    [pass] if (!pass) { [] return 0; }
    [pass] if (pass==2) { [put] put(","); }
    [put] put("{\"id\":"); [num,e] num(e);
    [put] put(",\"op\":"); [quote,k] quote(k);
    [put] put(",\"line\":"); [num,sourceLine,loc,e] num(sourceLine(loc[e]));
    [put] put(",\"inputs\":[");
    [] j = 0;
    [j,count,e] while (j<count[e]) {
        [j] if (j) { [put] put(","); }
        [num,traceOperand,child,e,j,count] num(traceOperand(child[e*8,8],e,j,count[e]));
        [j] j = j+1;
    }
    [put] put("]");
    [binding] if (binding) {
        [put] put(",\"binding\":"); [num,binding] num(binding);
        [put] put(",\"access\":"); [quote,mode] quote(mode==1 ? "read" : mode==2 ? "write" : "readwrite");
    }
    [k] if (k=="num") { [put] put(",\"value\":"); [showNumber,val,e] showNumber(val[e],1); }
    [k] if (k=="text") { [put] put(",\"value\":"); [quote,val,e] quote(val[e]); }
    [k] if (k=="call") {
        [put] put(",\"callee\":"); [quote,val,e] quote(val[e]);
        [put] put(",\"builtin\":"); [put,g] put(g ? "false" : "true");
        [put] put(",\"parameters\":[");
        [] j = 0;
        [g,j,count,e] while (g && j<count[e]) {
            [j] if (j) { [put] put(","); }
            [put] put("{\"binding\":"); [num,traceParameter,j,arity,g] num(traceParameter(j,arity[g]));
            [put] put(",\"name\":"); [quote,local,traceParameterCell,g,j,arity] quote(local[traceParameterCell(g,j,arity[g])]);
            [traceInputMode,calleeSpec,updateCount,j] var inputMode = traceInputMode(calleeSpec,updateCount[calleeSpec*8+j]);
            [put] put(",\"access\":"); [quote,inputMode] quote(inputMode==3 ? "readwrite" : "read");
            [put] put("}");
            [j] j = j+1;
        }
        [put] put("]");
    }
    [put] return put("}");
}
unverified proc traceAccess(mode) uses [traceRefs,traceMode,put,num] {
    [] var j = 1;
    [] var printed = 0;
    [j,traceRefs] while (j<=traceRefs[0]) {
        [traceRefs,j] var id = traceRefs[j];
        [traceMode,id,mode] if (traceMode[id]==mode || traceMode[id]==3) {
            [printed] if (printed) { [put] put(","); }
            [num,id] num(id);
            [] printed = 1;
        }
        [j] j = j+1;
    }
    [] return 0;
}
unverified proc traceEmit(k,at,list,parent,arm,subject,value,extra) uses [traceExpr,traceSlots,traceVar,lengthName,lengthSlot,traceSiteId,traceSite,traceFilter,traceMatch,traceName,traceRefs,tracePrinted,put,num,quote,showLocation,showEdges,traceAccess,traceCalls,traceMode,traceBits] {
    [traceSiteId,traceSite,parent] var current = traceSiteId(traceSite,parent);
    [traceFilter,subject,traceMatch,traceName] var hit = traceFilter[0]=="--locals" || (subject && traceMatch(traceFilter[0],"--locals",traceName[subject]));
    [traceRefs] var j = traceRefs[0];
    [j,hit] while (j && !hit) {
        [traceMatch,traceFilter,traceName,traceRefs,j] hit = traceMatch(traceFilter[0],"--locals",traceName[traceRefs[j]]);
        [j] j = j-1;
    }
    [hit] if (hit) {
        [tracePrinted] if (tracePrinted[0]) { [put] put(","); }
        [tracePrinted] tracePrinted[0] = 1;
        [put] put("{\"id\":"); [num,current] num(current);
        [put] put(",\"kind\":"); [quote,k] quote(k);
        [put] put(",\"location\":"); [showLocation,at] showLocation(at);
        [put] put(",\"parent\":"); [num,parent] num(parent);
        [put] put(",\"arm\":"); [quote,arm] quote(arm);
        [put] put(",\"depends\":"); [showEdges,list] showEdges(list,1);
        [put] put(",\"reads\":["); [traceAccess] traceAccess(1);
        [put] put("],\"writes\":["); [traceAccess] traceAccess(2);
        [put] put("],\"targets\":["); [subject] if (subject) { [num,subject] num(subject); }
        [put] put("],\"calls\":[");
        [] j = 1;
        [j,traceCalls] while (j<=traceCalls[0]) {
            [j] if (j>1) { [put] put(","); }
            [quote,traceCalls,j] quote(traceCalls[j]);
            [j] j = j+1;
        }
        [put] put("]");
        [traceFilter] if (traceFilter[1]) {
            [traceFilter] var raw = traceFilter[1]==2;
            [k,extra] var dest = k=="set" ? extra : 0;
            [k,extra] var index = k=="updates" ? extra : 0;
            [k,lengthName,extra,traceSlots,lengthSlot] var length =
                k=="var" && lengthName[extra] ? traceSlots[lengthSlot[extra]] : 0;
            [k,traceVar,extra] var defines = k=="var" ? traceVar[extra] : k=="let" || k=="return" ? extra : 0;
            [put] put(",\"links\":{\"value\":"); [num,value] num(value);
            [put] put(",\"destination\":"); [num,dest] num(dest);
            [put] put(",\"index\":"); [num,index] num(index);
            [put] put(",\"length\":"); [num,length] num(length);
            [put] put(",\"defines\":"); [num,defines] num(defines);
            [put] put(",\"nodes\":[");
            [dest] if (dest) { [traceExpr,dest,raw] traceExpr(dest,raw,2,1); }
            [index] if (index) { [traceExpr,index] traceExpr(index,0,1,1); }
            [value] if (value) { [traceExpr,value,raw,dest,index] traceExpr(value,raw,1,dest || index ? 2 : 1); }
            [put] put("]}");
        }
        [put] put("}");
    }
    [traceRefs] j = traceRefs[0];
    [j] while (j) {
        [traceMode,traceRefs,j] traceMode[traceRefs[j]] = 0;
        [j] j = j-1;
    }
    [traceRefs] traceRefs[0] = 0;
    [traceCalls] j = traceCalls[0];
    [j] while (j) {
        [traceBits,traceCalls,j] traceBits[(traceCalls[j]-1)/32] = 0;
        [j] j = j-1;
    }
    [traceCalls] traceCalls[0] = 0;
    [current] return current;
}

// The lexical walk mirrors bindFlow/checkBlock. Enter a declaration only
// after its initializer. Children may replace slots at or above n.
unverified proc traceBlock(f,i,n,raw,parent,arm) uses [action,lhs,traceExpr,lengthName,traceRef,traceRefs,traceMode,traceName,traceSlots,lengthSlot,rhs,slot,traceVar,arity,traceSlot,traceEmit,stLine,deps,invExpr,invLine,rankLine,invDeps,rankExpr,rankDeps,yes,no,traceBlock,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [lhs,i] if (lhs[i]) { [traceExpr,lhs,i,raw] traceExpr(lhs[i],raw,2,0); }
        [lengthName,i] if (lengthName[i]) {
            [traceRef,traceRefs,traceMode,traceName,traceSlots,lengthSlot,i] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[lengthSlot[i]],1],traceSlots[lengthSlot[i]],1,traceName[0]);
        }
        [] var subject = 0;
        [k] if (k=="seal" || k=="release") {
            [traceSlots,slot,rhs,i] subject = traceSlots[slot[rhs[i]]];
        } else { [traceExpr,rhs,i,raw] traceExpr(rhs[i],raw,1,0); }
        [k] if (k=="var") {
            [traceSlot,traceSlots,n,traceVar,i] traceSlot(traceSlots,n,traceVar[i],0);
            [traceRef,traceRefs,traceMode,traceName,traceVar,i] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceVar[i],1],traceVar[i],2,traceName[0]);
            [n] n = n+1;
        }
        [k,raw] if (k=="return" && !raw) {
            [traceRef,traceRefs,traceMode,traceName,arity,f] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[arity[f]+1,1],arity[f]+1,2,traceName[0]);
        }
        [k,i,raw,arity,f,lhs] var extra = k=="var" ? i : k=="return" && !raw ? arity[f]+1 : lhs[i];
        [traceEmit,k,stLine,i,deps,parent,arm,subject,rhs,extra] var site = traceEmit(k,stLine[i],deps[i],parent,arm,subject,subject ? 0 : rhs[i],extra);
        [invExpr,i] if (invExpr[i]) {
            [traceExpr,invExpr,i] traceExpr(invExpr[i],0,1,0);
            [traceEmit,invLine,i,invDeps,site,invExpr] traceEmit("invariant",invLine[i],invDeps[i],site,"proof",0,invExpr[i],0);
            [traceExpr,rankExpr,i] traceExpr(rankExpr[i],0,1,0);
            [traceEmit,rankLine,i,rankDeps,site,rankExpr] traceEmit("decreases",rankLine[i],rankDeps[i],site,"proof",0,rankExpr[i],0);
        }
        [yes,i] if (yes[i]) { [traceBlock,f,yes,i,n,raw,site,k] traceBlock(f,yes[i],n,raw,site,k=="while" ? "body" : "then"); }
        [no,i] if (no[i]) { [traceBlock,f,no,i,n,raw,site] traceBlock(f,no[i],n,raw,site,"else"); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc traceContract(s) uses [pre,traceExpr,traceEmit,preLine,updateLine,postLine,updateSize,updateParam,updateIndex,updateValue,traceSlots,post,multiResult] {
    [pre,s] if (pre[s]) {
        [traceExpr,pre,s] traceExpr(pre[s],0,1,0);
        [traceEmit,preLine,s,pre] traceEmit("requires",preLine[s],0,0,"contract",0,pre[s],0);
    }
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [traceExpr,updateIndex,u] traceExpr(updateIndex[u],0,1,0);
        [traceExpr,updateValue,u] traceExpr(updateValue[u],0,1,0);
        [traceEmit,updateLine,u,traceSlots,p,s,updateValue,updateIndex] traceEmit("updates",updateLine[u],0,0,"contract",traceSlots[p-s*8],updateValue[u],updateIndex[u]);
        [k] k = k+1;
    }
    [traceExpr,post,s] traceExpr(post[s],0,1,0);
    [traceEmit,multiResult,s,postLine,post] return traceEmit(multiResult[s] ? "allows" : "ensures",postLine[s],0,0,"contract",0,post[s],0);
}
unverified proc traceNodes(f) uses [body,splitSlot,issue,nodeCount,order,traceExpr,nodeExpr,traceRef,traceRefs,traceMode,traceName,traceSlots,arity,traceEmit,nodeName,nodeLine,nodeDeps,split,splitLine] {
    [body,f,nodeCount] var j = body[f] ? nodeCount[f] : 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
        [order,f,j] var d = order[f*32+j];
        [traceExpr,nodeExpr,d] traceExpr(nodeExpr[d],0,1,0);
        [traceRef,traceRefs,traceMode,traceName,traceSlots,arity,f,d] traceRef(
            traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[arity[f]+d-f*32],1],traceSlots[arity[f]+d-f*32],2,traceName[0]);
        [traceEmit,nodeName,d,nodeLine,nodeDeps,nodeExpr,traceSlots,arity,f] traceEmit(nodeName[d]=="result" ? "return" : "let",nodeLine[d],nodeDeps[d],0,"body",0,nodeExpr[d],traceSlots[arity[f]+d-f*32]);
        [j] j = j+1;
    }
    [split,f] if (split[f]) {
        [splitSlot,f] var idx = splitSlot[f];
        [idx] if (idx<0) { [issue,splitLine,f,split] issue(splitLine[f],"unknown-value",split[f]); }
        [traceRef,traceRefs,traceMode,traceName,traceSlots,idx] traceRef(
            traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[idx],1],traceSlots[idx],1,traceName[0]);
        [traceEmit,splitLine,f] traceEmit("split",splitLine[f],0,0,"proof",0,0,0);
    }
    [] return 0;
}
// Entries stream to stdout. Only the active function's dictionary is live.
// Each slot and buffer must be installed by traceBindings or traceBlock
// before it is read, just as in the original scope check.
unverified proc localGraph(f,name,links) uses [traceFilter,startTrace,traceName,traceSite,tracePrinted,traceRefs,traceCalls,pureCount,spec,traceBindings,traceDictionary,traceContract,body,traceBlock,arity,traceNodes,put] {
    [startTrace,traceName,traceSite,tracePrinted,traceRefs,traceCalls] startTrace(traceName[0,1],traceSite,tracePrinted,traceRefs[0],traceCalls[0]);
    [f,pureCount,spec] var s = f<=pureCount[0] ? spec[f] : 0;
    [traceBindings,f,s] traceBindings(f,s);
    [traceDictionary,f,name] traceDictionary(f,name);
    [traceFilter,links,s] traceFilter[1] = links ? (s ? 1 : 2) : 0;
    [s] if (s) { [traceContract,s] traceContract(s); }
    [body,f] if (body[f]) { [traceBlock,f,body,arity,s] traceBlock(f,body[f],arity[f],!s,0,"body"); }
    [s] if (s) { [traceNodes,f] traceNodes(f); }
    [put] return put("]}");
}
unverified proc variableContext(owner,name,batch,links) uses [fnIndex,issue,put,nf,localGraph] {
    [batch] if (batch) {
        [put,links] put(links ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[");
        [] var i = 1;
        [i,nf] while (i<=nf[0]) {
            [i] if (i>1) { [put] put(","); }
            [localGraph,i,links] localGraph(i,"--locals",links);
            [i] i = i+1;
        }
        [put] return put("]}\n");
    }
    [fnIndex,owner] var f = fnIndex[owner];
    [f] if (!f) { [issue,owner] issue(1,"unknown-symbol",owner); }
    [localGraph,f,name,links] localGraph(f,name,links);
    [put] return put("\n");
}


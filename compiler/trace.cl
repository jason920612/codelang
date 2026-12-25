// Each graph is local to one function. IDs are assigned in declaration order,
// not by token, source line or a reusable storage slot. Build the dictionary
// before printing anything so an unknown name never emits a partial graph.
// At most 8 parameters, 16383 statements, 512 buffers and one implicit result.
// Row zero stores the count. Positive rows store (location, kind, name).
buffer traceRows[16905];
buffer traceSlots[64];
buffer traceGlobal[513];
buffer traceVar[16384];
// Selector and output mode (0 summary, 1 contracted, 2 raw).
buffer traceFilter[2];

unverified proc traceLocals(i) uses [action,traceVar,traceRows,traceDeclare,variable,varLine,yes,no,traceLocals,after] {
    [i] while (i) {
        [action,i] if (action[i]=="var") {
            [traceVar,traceRows,i,traceDeclare,variable,varLine] traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceVar[i,1],variable[i],4,varLine[i],0);
        }
        [yes,i] if (yes[i]) { [traceLocals,yes,i] traceLocals(yes[i]); }
        [no,i] if (no[i]) { [traceLocals,no,i] traceLocals(no[i]); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc traceBindings(f,s) uses [arity,traceRows,traceSlots,traceParameter,traceParameterCell,traceDeclare,local,argLine,body,intentLine,nodeCount,nodeName,nodeIdLine,uses,edge,bufIndex,traceGlobal,bufLine,traceLocals] {
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [traceParameterCell,f,j,arity] var pos = traceParameterCell(f,j,arity[f]);
        [traceDeclare,traceRows,traceSlots,local,pos,argLine,s,f,j,traceParameter,arity] traceDeclare(
            traceRows[0,1],traceRows[traceRows[0]+1,1],traceSlots[j,1],
            local[pos],0,argLine[(s ? s : f)*8+j],traceParameter(j,arity[f]));
        [j] j = j+1;
    }
    [s] if (s) {
        [body,f] if (body[f]) {
            // The implicit result is visible in the postcondition only.
            [traceRows,traceSlots,j,traceDeclare,intentLine,s] traceDeclare(
                traceRows[0,1],traceRows[traceRows[0]+1,1],traceSlots[j,1],"result",1,intentLine[s],j+1);
        } else {
            // Forward references use declaration order, independent of scheduling.
            [] var t = 0;
            [t,nodeCount,f] while (t<nodeCount[f]) {
                [f,t] var d = f*32+t;
                [traceRows,traceSlots,j,t,traceDeclare,nodeName,d,nodeIdLine] traceDeclare(
                    traceRows[0,1],traceRows[traceRows[0]+1,1],traceSlots[j+t,1],
                    nodeName[d],nodeName[d]=="result" ? 1 : 2,nodeIdLine[d],j+t+1);
                [t] t = t+1;
            }
        }
    } else {
        [uses,f] var list = uses[f];
        [edge,list] while (edge[list]) {
            [bufIndex,edge,list] var b = bufIndex[edge[list]];
            [b] if (b) {
                [traceGlobal,b,traceDeclare,traceRows,edge,list,bufLine] traceDeclare(
                    traceRows[0,1],traceRows[traceRows[0]+1,1],traceGlobal[b,1],edge[list],3,bufLine[b],0);
            }
            [list] list = list+1;
        }
    }
    [traceLocals,body,f] return traceLocals(body[f]);
}
unverified proc traceDictionary(f,name) uses [isExempt,traceFilter,traceRows,traceMatch,issue,fnLine,put,quote,fnName,pureCount,exempt,num,traceKind,showLocation,tokenPosition,tokenKind,tokenText] {
    [traceFilter,name] traceFilter[0] = name;
    [] var j = 1;
    [j,traceRows,traceMatch,name] while (j<=traceRows[0] && !traceMatch(name,"--locals",traceRows[j])) { [j] j = j+1; }
    [name,j,traceRows] if (name!="--locals" && j>traceRows[0]) { [issue,fnLine,f,name] issue(fnLine[f],"unknown-variable",name); }
    [put] put("{\"function\":"); [quote,fnName,f] quote(fnName[f]);
    [put] put(",\"variable\":");
    [name] if (name=="--locals") { [put] put("null"); } else { [quote,name] quote(name); }
    [put] put(",\"unverified\":"); [put,isExempt,f,pureCount,exempt] put(isExempt(1,f,pureCount[0],exempt[f]) ? "true" : "false");
    [put] put(",\"bindings\":[");
    [] j = 1;
    [j,traceRows] while (j<=traceRows[0]) {
        [j] if (j>1) { [put] put(","); }
        [put] put("{\"id\":"); [num,j] num(j);
        [put] put(",\"name\":"); [quote,tokenText,traceRows,j] quote(tokenText(traceRows[j]));
        [put] put(",\"kind\":"); [quote,traceKind,tokenKind,traceRows,j] quote(traceKind(tokenKind(traceRows[j])));
        [put] put(",\"location\":"); [showLocation,tokenPosition,traceRows,j] showLocation(tokenPosition(traceRows[j]));
        [put] put("}");
        [j] j = j+1;
    }
    [put] put("],\"matches\":[");
    [] j = 1;
    [] var printed = 0;
    [j,traceRows] while (j<=traceRows[0]) {
        [traceMatch,j,name,traceRows] if (traceMatch(name,"--locals",traceRows[j])) {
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
unverified proc traceExpr(e,raw,mode,pass) uses [op,target,traceRef,traceRefs,traceMode,traceRows,traceGlobal,traceSlots,slot,traceCall,callMask,traceBits,traceCalls,nextIndex,issue,val,pureCount,spec,updateCount,count,child,traceExpr,traceOperand,traceInputMode,put,num,quote,loc,sourceLine,showNumber,traceParameter,arity,local,traceParameterCell] {
    [op,e] var k = op[e];
    [target,e] var g = target[e];
    [] var binding = 0;
    [k] if (k=="id" || k=="at" || k=="slice" || k=="span") {
        [raw,g,traceGlobal,traceSlots,slot,e] binding = raw && g ? traceGlobal[g] : traceSlots[slot[e]];
        [pass] if (!pass) {
            [traceRef,traceRefs,traceMode,traceRows,binding,mode] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[binding,1],binding,mode,traceRows[0]);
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
unverified proc traceEmit(k,at,list,parent,arm,subject,value,extra) uses [traceExpr,traceSlots,traceVar,lengthName,lengthSlot,traceSiteId,traceSite,traceFilter,traceMatch,traceRows,traceRefs,tracePrinted,put,num,quote,showLocation,showEdges,traceAccess,traceCalls,traceMode,traceBits] {
    [traceSiteId,traceSite,parent] var current = traceSiteId(traceSite,parent);
    [traceFilter,subject,traceMatch,traceRows] var hit = traceFilter[0]=="--locals" || (subject && traceMatch(traceFilter[0],"--locals",traceRows[subject]));
    [traceRefs] var j = traceRefs[0];
    [j,hit] while (j && !hit) {
        [traceMatch,traceFilter,traceRows,traceRefs,j] hit = traceMatch(traceFilter[0],"--locals",traceRows[traceRefs[j]]);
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
unverified proc traceBlock(f,i,n,raw,parent,arm) uses [action,lhs,traceExpr,lengthName,traceRef,traceRefs,traceMode,traceRows,traceSlots,lengthSlot,rhs,slot,traceVar,arity,traceSlot,variable,varLine,traceEmit,stLine,deps,invExpr,invLine,rankLine,invDeps,rankExpr,rankDeps,yes,no,traceBlock,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [lhs,i] if (lhs[i]) { [traceExpr,lhs,i,raw] traceExpr(lhs[i],raw,2,0); }
        [lengthName,i] if (lengthName[i]) {
            [traceRef,traceRefs,traceMode,traceRows,traceSlots,lengthSlot,i] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[lengthSlot[i]],1],traceSlots[lengthSlot[i]],1,traceRows[0]);
        }
        [] var subject = 0;
        [k] if (k=="seal" || k=="release") {
            [traceSlots,slot,rhs,i] subject = traceSlots[slot[rhs[i]]];
        } else { [traceExpr,rhs,i,raw] traceExpr(rhs[i],raw,1,0); }
        [k] if (k=="var") {
            [traceSlot,traceSlots,n,traceVar,i,traceRows,variable,varLine] traceSlot(
                traceSlots,n,traceVar[i],traceRows[0],traceRows[traceVar[i]],variable[i],varLine[i]);
            [traceRef,traceRefs,traceMode,traceRows,traceVar,i] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceVar[i],1],traceVar[i],2,traceRows[0]);
            [n] n = n+1;
        }
        [k,raw] if (k=="return" && !raw) {
            [traceRef,traceRefs,traceMode,traceRows,arity,f] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[arity[f]+1,1],arity[f]+1,2,traceRows[0]);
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
unverified proc traceNodes(f) uses [body,splitSlot,issue,nodeCount,order,traceExpr,nodeExpr,traceRef,traceRefs,traceMode,traceRows,traceSlots,arity,traceEmit,nodeName,nodeLine,nodeDeps,split,splitLine] {
    [body,f,nodeCount] var j = body[f] ? nodeCount[f] : 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
        [order,f,j] var d = order[f*32+j];
        [traceExpr,nodeExpr,d] traceExpr(nodeExpr[d],0,1,0);
        [traceRef,traceRefs,traceMode,traceRows,traceSlots,arity,f,d] traceRef(
            traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[arity[f]+d-f*32],1],traceSlots[arity[f]+d-f*32],2,traceRows[0]);
        [traceEmit,nodeName,d,nodeLine,nodeDeps,nodeExpr,traceSlots,arity,f] traceEmit(nodeName[d]=="result" ? "return" : "let",nodeLine[d],nodeDeps[d],0,"body",0,nodeExpr[d],traceSlots[arity[f]+d-f*32]);
        [j] j = j+1;
    }
    [split,f] if (split[f]) {
        [splitSlot,f] var idx = splitSlot[f];
        [idx] if (idx<0) { [issue,splitLine,f,split] issue(splitLine[f],"unknown-value",split[f]); }
        [traceRef,traceRefs,traceMode,traceRows,traceSlots,idx] traceRef(
            traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[traceSlots[idx],1],traceSlots[idx],1,traceRows[0]);
        [traceEmit,splitLine,f] traceEmit("split",splitLine[f],0,0,"proof",0,0,0);
    }
    [] return 0;
}
// Entries stream to stdout. Only the active function's dictionary is live.
// Each slot and buffer must be installed by traceBindings or traceBlock
// before it is read, just as in the original scope check.
unverified proc localGraph(f,name,links) uses [traceFilter,startTrace,traceRows,traceSite,tracePrinted,traceRefs,traceCalls,pureCount,spec,traceBindings,traceDictionary,traceContract,body,traceBlock,arity,traceNodes,put] {
    [startTrace,traceRows,traceSite,tracePrinted,traceRefs,traceCalls] startTrace(traceRows[0,1],traceSite,tracePrinted,traceRefs[0],traceCalls[0]);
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


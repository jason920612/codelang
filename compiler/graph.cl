// Source and graph blocks publish one linked sequence. At the outer
// checked source block the caller owns the optional proof and closing brace.
unverified proc graphBlock(depth,safe) uses [error,wire,need,readWord,peek,currentToken,procBlock,after,action,invLine,row,invDeps,edges,invExpr,graphExpr,rankLine,rankDeps,rankExpr,yes,graphBlock,no] {
    [depth] if (depth>48) { [error] error("limit"); }
    [wire] var json = wire[0]!=0;
    [need,json] need(json ? "[" : "{");
    [] var first = 0;
    [] var tail = 0;
    [json,readWord] var more = !json || !readWord("]");
    [json,more,safe,depth,peek,currentToken,readWord] while (json ? more : safe && !depth ? peek(currentToken,"$string")=="[" : !readWord("}")) {
        [procBlock,safe,json] var i = procBlock(safe,json);
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [i] tail = i;
        [action,i] var k = action[i];
        [k] if (k=="if" || k=="while") {
            [safe,k] if (safe && k=="while") {
                [invLine,i,row,currentToken] invLine[i] = row(currentToken);
                [json] if (json) { [need] need("["); }
                else { [readWord] if (!readWord("invariant")) { [error] error("loop-invariant"); } }
                [invDeps,i,edges] invDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [invExpr,i,json,graphExpr] invExpr[i] = graphExpr(json);
                [need,json] need(json ? "," : ";");
                [rankLine,i,row,currentToken] rankLine[i] = row(currentToken);
                [json,readWord] if (!json && !readWord("decreases")) { [error] error("loop-decreases"); }
                [rankDeps,i,edges] rankDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [rankExpr,i,json,graphExpr] rankExpr[i] = graphExpr(json);
                [json] if (json) { [need] need("]"); }
                [need,json] need(json ? "," : ";");
            }
            [yes,i,graphBlock,depth,safe] yes[i] = graphBlock(depth+1,safe);
            [k,json,readWord] if (k=="if" && (json || readWord("else"))) {
                [json] if (json) { [need] need(","); }
                [no,i,graphBlock,depth,safe] no[i] = graphBlock(depth+1,safe);
            }
        }
        [json] if (json) { [need] need("]"); [readWord] more = readWord(","); }
    }
    [json,first] if (json && first) { [need] need("]"); }
    [first] return first;
}
// Source permits buffers between procedures. A version 2 graph puts
// buffers first, then requires at least one explicit unverified procedure.
// Each path enters readProcs just before the procedure name.
unverified proc graphProcs(json) uses [nb,nextIndex,error,bufLine,row,readWord,builtin,len,builtinNames,registerSymbol,bufIndex,bufName,issue,need,size,integer,currentToken,readProcs,peek,field] {
    [json] if (json) { [field] field("buffers",0); [need] need("["); }
    [json,readWord] var more = json && !readWord("]");
    [more,json,peek,currentToken] while (json ? more : peek(currentToken,"$string")) {
        [json,readWord] if (json || readWord("buffer")) {
            [json] if (json) { [need] need("["); }
            [nb,nextIndex] var b = nextIndex(nb[0],513);
            [b] if (!b) { [error] error("limit"); }
            [row,currentToken] var at = row(currentToken);
            [readWord] var name = readWord(-2);
            [] var inserted = 0;
            [builtin,len,builtinNames,name] if (builtin(name,len(name),builtinNames)<0) {
                [registerSymbol,bufIndex,name,bufName,b,nb,bufLine,at] inserted =
                    registerSymbol(bufIndex[name,1],bufName[b,1],nb,bufLine[b,1],name,b,at);
            }
            [inserted] if (!inserted) { [issue,at,name] issue(at,"duplicate",name); }
            [need,json] need(json ? "," : "[");
            [size,b,integer] size[b] = integer(0);
            [size,b] if (size[b]<1 || size[b]>1048576) { [error] error("buffer-size"); }
            [need] need("]");
            [json] if (json) {
                [readWord] more = readWord(",");
                [more] if (!more) { [need] need("]"); }
            } else { [need] need(";"); }
        } else {
            [need] need("unverified"); [need] need("proc"); [readProcs] readProcs(0);
        }
    }
    [json] if (json) {
        [field] field("procedures",","); [need] need("[");
        [] more = 1;
        [more] while (more) {
            [field] field("unverified","{"); [need] need("true"); [field] field("proc",",");
            [readProcs] readProcs(1);
            [need] need("}");
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [] return 0;
}
unverified proc showBlock(i,json,d) uses [groupHead,val,executable,statementAfter,extent,num,showRange,statementHead,proofHead,invExpr,invDeps,rankExpr,rankDeps,put,part,indent,effectRecord,deps,action,variable,showExpr,lhs,rhs,showBlock,yes,no,after] {
    // One space per column, including the deepest statement at level 49.
    [json,part,indent,d] var lead = json ? "[" : part("                                                                         ",0,indent(d+1));
    [put,json] put(json ? "[" : "{\n");
    [json] if (json==2) { [executable,statementAfter,i] i = executable(i,statementAfter[i]); }
    [i] while (i) {
        [put,lead] put(lead);
        [json] if (json!=2) { [effectRecord,deps,i,json] effectRecord(deps[i],json); }
        [action,i] var k = action[i];
        [k] var branch = k=="if" || k=="while";
        // Only assignments have a left operand. Calls group the callee instead.
        [groupHead,val,k,rhs,i,lhs] var grouped = groupHead(val[k=="do" ? rhs[i] : lhs[i]]);
        [put,statementHead,k,variable,i,json,grouped] stream put(statementHead(k,variable[i],json,grouped));
        [k] if (k=="var") {
            [json] if (json==2) { [num,extent,i] num(extent[i]); [put] put(","); }
            else {
                [showRange,i,json] showRange(i,json);
                [json] if (!json) { [put] put(" = "); }
            }
        }
        [lhs,i] if (lhs[i]) {
            [showExpr,lhs,i,json] showExpr(lhs[i],json!=0);
            [put,json,grouped] put(json ? "," : grouped ? ") = " : " = ");
        }
        [showExpr,rhs,i,json] showExpr(rhs[i],json!=0);
        [branch] if (branch) {
            [put,json] put(json ? "," : ") ");
            [json,invExpr,i] if (json!=2 && invExpr[i]) {
                [] var j = 0;
                [j] while (j<2) {
                    [put,proofHead,json,j] stream put(proofHead(json,j));
                    [effectRecord,j,rankDeps,i,invDeps,json] effectRecord(j ? rankDeps[i] : invDeps[i],json);
                    [put,json] put(json ? "," : " ");
                    [showExpr,j,rankExpr,i,invExpr,json] showExpr(j ? rankExpr[i] : invExpr[i],json);
                    [j] j = j+1;
                }
                [put,json] put(json ? "]," : "; ");
            }
            [showBlock,yes,i,json,d] showBlock(yes[i],json,d+1);
            [json,k,no,i] if (json ? k=="if" : no[i]) {
                [put,json] put(json ? "," : " else ");
                [showBlock,no,i,json,d] showBlock(no[i],json,d+1);
            }
        }
        [put,json,branch,k,grouped] put(json ? "]" : branch ? "\n" : k=="do" && grouped ? ");\n" : ";\n");
        [json,executable,statementAfter,after,i] i = json==2 ? executable(after[i],statementAfter[after[i]]) : after[i];
        [json,i] if (json && i) { [put] put(","); }
    }
    // Outer source blocks are closed by their owner after any proof.
    [json] if (json) { [put] return put("]"); }
    [d] if (!d) { [] return 0; }
    [put,part,lead,indent,d] put(part(lead,0,indent(d)));
    [put] return put("}");
}
// Modes 0..3 print source, graph, checks and effects. Effects list
// buffers first. Source and graph list them before the raw procedures.
// Checks visit the scheduled prefix only and summarize the raw suffix.
unverified proc reportProcs(mode) uses [put,showSource,num,nf,pureCount,nb,schedule,spec,bufName,size,reportHead,reportPaths,fnName,contract,exempt,multiResult,rawSummary,paths,split,bufferLabel,effectRecord,reportOpening,reportSeparator,reportIndex] {
    [pureCount] var n = pureCount[0];
    [nf,n] var raw = nf[0]-n;
    [put,reportOpening,mode,raw] stream put(reportOpening(mode,raw));
    [] var i = 0;
    [i,mode,n,nf] while (i<(mode==2 ? n : nf[0])) {
        [i,mode,n] if (i==(mode==3 ? 0 : n)) {
            [mode] if (mode==1) { [put] put("],\"buffers\":["); }
            [] var b = 1;
            [b,nb] while (b<=nb[0]) {
                [put,bufferLabel,bufName,b,mode] stream put(bufferLabel(bufName[b],b,mode%2));
                [num,size,b] num(size[b]);
                [put,mode] put(mode ? "]" : "];\n");
                [b] b = b+1;
            }
        }
        [reportIndex,i,n,schedule] var f = reportIndex(i,n,schedule[i]);
        [mode] if (mode==2) {
            [put,reportHead,fnName,f,contract,exempt,multiResult,spec]
                stream put(reportHead(fnName[f],contract[f],exempt[f],multiResult[spec[f]]));
            [put,reportPaths,paths,f,split] stream put(reportPaths("0123456789",paths[f],split[f]));
        } else {
            [put,reportSeparator,mode,i,n,raw] stream put(reportSeparator(mode,i,n,raw));
            [mode] if (mode==3) { [effectRecord,f] effectRecord(f,2); }
            else { [showSource,f,mode] showSource(f,mode); }
        }
        [i] i = i+1;
    }
    [put,rawSummary,mode,raw,nb] stream put(rawSummary("0123456789",raw,nb[0],mode));
    [] return 0;
}

// A one-hop view for an editor. Never expand the bodies of other functions.
unverified proc showLocation(at) uses [put,files,quote,num,sourceFile,sourceLine] {
    [put] put("{\"file\":"); [quote,files,sourceFile,at] quote(files[sourceFile(at)]);
    [put] put(",\"line\":"); [num,sourceLine,at] num(sourceLine(at));
    [put] return put("}");
}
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

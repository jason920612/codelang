// Graph v2 represents an ordered block as an array of statements. The
// 'unverified' tag is mandatory on each exported procedure.
unverified proc graphBlock(depth,safe) uses [varLine,storeRow,readProof,readRange,error,need,readWord,stTop,after,stLine,row,deps,edges,action,variable,graphExpr,op,lhs,rhs,yes,graphBlock,no,currentToken] {
    [depth] if (depth>48) { [error] error("limit"); }
    [need] need("[");
    [] var first = 0;
    [] var tail = 0;
    [readWord] if (readWord("]")) { [] return 0; }
    [] var more = 1;
    [more] while (more) {
        [need] need("[");
        [storeRow,stTop] var i = storeRow(stTop,16383);
        [i] if (!i) { [error] error("limit"); }
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [i] tail = i;
        [stLine,i,row,currentToken] stLine[i] = row(currentToken);
        [deps,i,edges] deps[i] = edges();
        [need] need(",");
        [readWord] var k = readWord(-1);
        [action,i,k] action[i] = k;
        [need] need(",");
        [k] if (k=="var") { [varLine,i,row,currentToken] varLine[i] = row(currentToken); [variable,i,readWord] variable[i] = readWord(-2); [need] need(","); [safe] if (safe) { [readRange,i] readRange(i); } }
        [k] if (k=="set") {
            [graphExpr] var l = graphExpr(1);
            [op,l] if (op[l]!="id" && op[l]!="at") { [error] error("assignment"); }
            [lhs,i,l] lhs[i] = l;
            [need] need(",");
        }
        [rhs,i,graphExpr] rhs[i] = graphExpr(1);
        [k] if (k=="if" || k=="while") {
            [need] need(",");
            [safe,k] if (safe && k=="while") { [readProof,i] readProof(i); }
            [yes,i,graphBlock,depth,safe] yes[i] = graphBlock(depth+1,safe);
            [k] if (k=="if") { [need] need(","); [no,i,graphBlock,depth,safe] no[i] = graphBlock(depth+1,safe); }
        } else {
            [k,safe] if (k=="do" || !safe && k=="stream") {
                [op,rhs,i] if (op[rhs[i]]!="call") { [error] error("statement"); }
            } else {
                [k,safe] if (k!="var" && k!="set" && k!="return" && !(safe && (k=="seal" || k=="release" || k=="assert"))) { [error] error("action"); }
            }
        }
        [need] need("]");
        [readWord] more = readWord(",");
    }
    [need] need("]");
    [first] return first;
}
unverified proc graphProcs() uses [issue,local,nameSlots,readBuffer,field,need,readWord,builtin,len,builtinNames,error,row,readDeclaration,fnName,arity,argLine,addLocal,uses,edges,body,graphBlock,peek,currentToken] {
    [field] field("buffers",0); [need] need("[");
    [readWord] if (!readWord("]")) {
        [] var more = 1;
        [more] while (more) {
            [need] need("[");
            [readBuffer] readBuffer();
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [field] field("procedures",","); [need] need("[");
    [] var again = 1;
    [again] while (again) {
        [field] field("unverified","{"); [need] need("true"); [field] field("proc",",");
        [readDeclaration] var f = readDeclaration(0);
        [builtin,len,builtinNames,fnName,f] if (builtin(fnName[f],len(fnName[f]),builtinNames)>=0) { [error] error("reserved"); }
        [field] field("args",","); [need] need("[");
        [readWord] if (!readWord("]")) {
            [] var argsLeft = 1;
            [argsLeft] while (argsLeft) {
                [arity,f] if (arity[f]>=8) { [error] error("arity"); }
                [row,currentToken] var at = row(currentToken);
                [argLine,f,arity,at] argLine[f*8+arity[f]] = at;
                [readWord] var key = readWord(-2);
                [arity,f,addLocal,local,key,nameSlots] var added = addLocal(local[f*64,64],arity[f],key,nameSlots[key/2,1]);
                [arity,f,added] arity[f] = added;
                [arity,f] if (!arity[f]) { [issue,at,key] issue(at,"duplicate",key); }
                [readWord] argsLeft = readWord(",");
            }
            [need] need("]");
        }
        [field] field("uses",","); [uses,f,edges] uses[f] = edges();
        [field] field("body",","); [body,f,graphBlock] body[f] = graphBlock(0,0);
        [need] need("}");
        [readWord] again = readWord(",");
    }
    [need] need("]"); [need] need("}");
    [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
    [] return 0;
}
unverified proc showBlock(i,json,d) uses [groupHead,val,executable,statementAfter,extent,num,showRange,statementHead,proofHead,invExpr,invDeps,rankExpr,rankDeps,put,part,indent,showEdges,deps,action,variable,showExpr,lhs,rhs,showBlock,yes,no,after] {
    // One space per column, including the deepest statement at level 49.
    [json,part,indent,d] var lead = json ? "[" : part("                                                                         ",0,indent(d+1));
    [put,json] put(json ? "[" : "{\n");
    [json] if (json==2) { [executable,statementAfter,i] i = executable(i,statementAfter[i]); }
    [i] while (i) {
        [put,lead] put(lead);
        [json] if (json!=2) { [showEdges,deps,i,json] showEdges(deps[i],json); }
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
                    [showEdges,j,rankDeps,i,invDeps,json] showEdges(j ? rankDeps[i] : invDeps[i],json);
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
// Walk the verified schedule once. Only a version 2 program has
// a buffer table and a trailing sequence of raw procedures.
unverified proc reportProcs(json,seq,check) uses [put,showSource,num,nf,pureCount,nb,schedule,spec,bufName,size,reportHead,reportPaths,fnName,contract,exempt,multiResult,rawSummary,paths,split,bufferLabel] {
    [json] if (json) { [put,seq] put(seq ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[\n"); }
    [] var i = 0;
    [i,pureCount] while (i<pureCount[0]) {
        [schedule,i] var f = schedule[i];
        [check] if (check) {
            [put,reportHead,fnName,f,contract,exempt,multiResult,spec]
                stream put(reportHead(fnName[f],contract[f],exempt[f],multiResult[spec[f]]));
            [put,reportPaths,paths,f,split] stream put(reportPaths("0123456789",paths[f],split[f]));
        } else {
            [json,i] if (json && i) { [put,seq] put(seq ? "," : ",\n"); }
            [showSource,f,json] showSource(f,json);
        }
        [i] i = i+1;
    }
    [seq] if (seq) {
        [check] if (check) {
            [put,rawSummary,nf,i,nb] stream put(rawSummary("0123456789",nf[0]-i,nb[0]));
        } else {
            [json] if (json) { [put] put("],\"buffers\":["); }
            [] var b = 1;
            [b,nb] while (b<=nb[0]) {
                [put,bufferLabel,bufName,b,json] stream put(bufferLabel(bufName[b],b,json));
                [num,size,b] num(size[b]);
                [put,json] put(json ? "]" : "];\n");
                [b] b = b+1;
            }
            [json] if (json) { [put] put("],\"procedures\":[\n"); }
            [i,nf] while (i<nf[0]) {
                [json,i,pureCount] if (json && i>pureCount[0]) { [put] put(",\n"); }
                [i] i = i+1;
                [showSource,i,json] showSource(i,json);
            }
        }
    }
    [put,json] return put(json ? "\n]}\n" : "");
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
    [f] if (f) { [effectRecord,f] effectRecord(f,1); }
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

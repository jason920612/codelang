// Graph v2 represents an ordered block as an array of statements. The
// 'unverified' tag is mandatory on each exported procedure.
unverified proc graphBlock(depth,safe) uses [varLine,nextIndex,readProof,readRange,error,need,take,stTop,after,stLine,row,deps,edges,readWord,action,variable,graphExpr,op,lhs,rhs,yes,graphBlock,no,currentToken] {
    [depth] if (depth>48) { [error] error("limit"); }
    [need] need("[");
    [] var first = 0;
    [] var tail = 0;
    [take] if (take("]")) { [] return 0; }
    [] var more = 1;
    [more] while (more) {
        [need] need("[");
        [nextIndex,stTop] var i = nextIndex(stTop[0],8192);
        [i] if (!i) { [error] error("limit"); }
        [stTop,i] stTop[0] = i;
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [i] tail = i;
        [stLine,i,row,currentToken] stLine[i] = row(currentToken);
        [deps,i,edges] deps[i] = edges();
        [need] need(",");
        [readWord] var k = readWord(0);
        [action,i,k] action[i] = k;
        [need] need(",");
        [k] if (k=="var") { [varLine,i,row,currentToken] varLine[i] = row(currentToken); [variable,i,readWord] variable[i] = readWord(1); [need] need(","); [safe] if (safe) { [readRange,i] readRange(i); } }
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
        [take] more = take(",");
    }
    [need] need("]");
    [first] return first;
}
unverified proc graphProcs() uses [issue,local,nameSlots,readBuffer,field,need,take,readWord,builtin,len,builtinNames,error,row,comma,readDeclaration,fnName,arity,argLine,addLocal,uses,edges,body,graphBlock,peek,currentToken] {
    [field] field("buffers"); [need] need("[");
    [take] if (!take("]")) {
        [] var more = 1;
        [more] while (more) {
            [need] need("[");
            [readBuffer] readBuffer();
            [take] more = take(",");
        }
        [need] need("]");
    }
    [comma] comma("procedures"); [need] need("[");
    [] var again = 1;
    [again] while (again) {
        [need] need("{"); [field] field("unverified"); [need] need("true"); [comma] comma("proc");
        [readDeclaration] var f = readDeclaration(0);
        [builtin,len,builtinNames,fnName,f] if (builtin(fnName[f],len(fnName[f]),builtinNames)>=0) { [error] error("reserved"); }
        [comma] comma("args"); [need] need("[");
        [take] if (!take("]")) {
            [] var argsLeft = 1;
            [argsLeft] while (argsLeft) {
                [arity,f] if (arity[f]>=8) { [error] error("arity"); }
                [row,currentToken] var at = row(currentToken);
                [argLine,f,arity,at] argLine[f*8+arity[f]] = at;
                [readWord] var key = readWord(1);
                [arity,f,addLocal,local,key,nameSlots] var added = addLocal(local[f*64,64],arity[f],key,nameSlots[key/2,1]);
                [arity,f,added] arity[f] = added;
                [arity,f] if (!arity[f]) { [issue,at,key] issue(at,"duplicate",key); }
                [take] argsLeft = take(",");
            }
            [need] need("]");
        }
        [comma] comma("uses"); [uses,f,edges] uses[f] = edges();
        [comma] comma("body"); [body,f,graphBlock] body[f] = graphBlock(0,0);
        [need] need("}");
        [take] again = take(",");
    }
    [need] need("]"); [need] need("}");
    [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
    [] return 0;
}
unverified proc showBlock(i,json,d) uses [val,executable,statementAfter,extent,num,showRange,showProof,put,part,indent,showEdges,deps,action,quote,variable,showExpr,lhs,rhs,showBlock,yes,no,after] {
    // One space per column, including the deepest statement at level 49.
    [json,part,indent,d] var lead = json ? "[" : part("                                                                         ",0,indent(d+1));
    [put,json] put(json ? "[" : "{\n");
    [json] if (json==2) { [executable,statementAfter,i] i = executable(i,statementAfter[i]); }
    [i] while (i) {
        [put,lead] put(lead);
        [json] if (json!=2) { [showEdges,deps,i,json] showEdges(deps[i],json); }
        [action,i] var k = action[i];
        [json] if (json) {
            [put] put(","); [quote,k] quote(k); [put] put(",");
            [k] if (k=="var") { [quote,variable,i] quote(variable[i]); [put] put(","); [json] if (json==2) { [num,extent,i] num(extent[i]); [put] put(","); } else { [showRange,i] showRange(i,1); } }
            [k] if (k=="set") { [showExpr,lhs,i] showExpr(lhs[i],1); [put] put(","); }
            [showExpr,rhs,i] showExpr(rhs[i],1);
            [k] if (k=="if" || k=="while") { [put] put(","); [json] if (json==1) { [showProof,i] showProof(i,1); } [showBlock,yes,i,d,json] showBlock(yes[i],json,d+1); }
            [k] if (k=="if") { [put] put(","); [showBlock,no,i,d,json] showBlock(no[i],json,d+1); }
            [put] put("]");
            [json,after,i,executable,statementAfter] if (json==2 ? executable(after[i],statementAfter[after[i]]) : after[i]) { [put] put(","); }
        } else {
            [put] put(" ");
            [k] if (k=="if" || k=="while") {
                [put,k] put(k); [put] put(" ("); [showExpr,rhs,i] showExpr(rhs[i],0); [put] put(") "); [showProof,i] showProof(i,0);
                [showBlock,yes,i,d] showBlock(yes[i],0,d+1);
                [no,i] if (no[i]) { [put] put(" else "); [showBlock,no,i,d] showBlock(no[i],0,d+1); }
            } else {
                [k] if (k=="var") { [put] put("var "); [put,variable,i] put(variable[i]); [showRange,i] showRange(i,0); [put] put(" = "); }
                [k] if (k=="return" || k=="stream" || k=="seal" || k=="release" || k=="assert") { [put,k] put(k); [put] put(" "); }
                // A statement may start with a legal identifier that is
                // also a keyword. Keep calls and lvalues unambiguous.
                [k,val,lhs,i,rhs] var head = k=="set" ? val[lhs[i]] : k=="do" ? val[rhs[i]] : 0;
                [head] var grouped = head=="if" || head=="while" || head=="var" || head=="return";
                [grouped] if (grouped) { [put] put("("); }
                [k] if (k=="set") {
                    [showExpr,lhs,i] showExpr(lhs[i],0);
                    [grouped] if (grouped) { [put] put(")"); }
                    [put] put(" = ");
                }
                [showExpr,rhs,i] showExpr(rhs[i],0);
                [k,grouped] if (k=="do" && grouped) { [put] put(")"); }
                [put] put(";");
            }
            [put] put("\n");
        }
        [json,executable,statementAfter,after,i] i = json==2 ? executable(after[i],statementAfter[after[i]]) : after[i];
    }
    // Outer source blocks are closed by their owner after any proof.
    [json] if (json) { [put] return put("]"); }
    [d] if (!d) { [] return 0; }
    [put,part,lead,indent,d] put(part(lead,0,indent(d)));
    [put] return put("}");
}
unverified proc showProc(f,json) uses [put,quote,fnName,arity,local,showEdges,uses,showBlock,body] {
    [json] if (json) {
        [put] put("{\"unverified\":true,\"proc\":"); [quote,fnName,f] quote(fnName[f]); [put] put(",\"args\":[");
    } else {
        [put] put("\nunverified proc "); [put,fnName,f] put(fnName[f]); [put] put("(");
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [j] if (j) { [put] put(","); }
        [json] if (json) { [quote,local,f,j] quote(local[f*64+j]); } else { [put,local,f,j] put(local[f*64+j]); }
        [j] j = j+1;
    }
    [put,json] put(json ? "],\"uses\":" : ") uses "); [showEdges,uses,f,json] showEdges(uses[f],json);
    [put,json] put(json ? ",\"body\":" : " ");
    [showBlock,body,f,json] showBlock(body[f],json,0);
    [put,json] put(json ? "}" : "}\n");
    [] return 0;
}
unverified proc reportProcs(command) uses [report,put,num,nf,pureCount,nb,showGraph,schedule,spec,quote,bufName,size,showProc] {
    [command] if (command=="check") {
        [report,command] report(command);
        [put] put("EXEMPT "); [num,nf,pureCount] num(nf[0]-pureCount[0]); [put] put(" procedures, "); [num,nb] num(nb[0]); [put] return put(" buffers; dependencies checked\n");
    }
    [command] var json = command=="graph";
    [json] if (json) {
        [put] put("{\"version\":2,\"functions\":[");
        [] var j = 0;
        [j,pureCount] while (j<pureCount[0]) {
            [j] if (j) { [put] put(","); }
            [showGraph,schedule,j,spec] showGraph(schedule[j],spec[schedule[j]]);
            [j] j = j+1;
        }
        [put] put("],\"buffers\":[");
    } else { [report,command] report(command); }
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [json] if (json) {
            [b] if (b>1) { [put] put(","); }
            [put] put("["); [quote,bufName,b] quote(bufName[b]); [put] put(","); [num,size,b] num(size[b]); [put] put("]");
        } else {
            [put] put("buffer "); [put,bufName,b] put(bufName[b]); [put] put("["); [num,size,b] num(size[b]); [put] put("];\n");
        }
        [b] b = b+1;
    }
    [json] if (json) { [put] put("],\"procedures\":[\n"); }
    [pureCount] var f = pureCount[0]+1;
    [f,nf] while (f<=nf[0]) {
        [json,f,pureCount] if (json && f>pureCount[0]+1) { [put] put(",\n"); }
        [showProc,f,json] showProc(f,json);
        [f] f = f+1;
    }
    [json] if (json) { [put] put("\n]}\n"); }
    [] return 0;
}



// A one-hop view for an editor. Never expand the bodies of other functions.
unverified proc showLocation(at) uses [put,files,quote,num,sourceFile,sourceLine] {
    [put] put("{\"file\":"); [quote,files,sourceFile,at] quote(files[sourceFile(at)]);
    [put] put(",\"line\":"); [num,sourceLine,at] num(sourceLine(at));
    [put] return put("}");
}
unverified proc describe(name,f,b) uses [body,put,quote,pureCount,showLocation,fnLine,spec,intentLine,showContract,bufLine,num,size] {
    [put] put("{\"name\":"); [quote,name] quote(name);
    [put] put(",\"kind\":"); [quote,f,pureCount,b,body] quote(f ? (f<=pureCount[0] && !body[f] ? "fn" : "proc") : (b ? "buffer" : "builtin"));
    [f] if (f) {
        [put] put(",\"location\":"); [showLocation,fnLine,f] showLocation(fnLine[f]);
        [f,pureCount] if (f<=pureCount[0]) {
            [put] put(",\"intentLocation\":"); [showLocation,intentLine,spec,f] showLocation(intentLine[spec[f]]);
            [put] put(",\"contract\":"); [showContract,f,spec] showContract(f,spec[f],0); [put] put("}");
        } else { [put] put(",\"unverified\":true"); }
    }
    [b] if (b) {
        [put] put(",\"location\":"); [showLocation,bufLine,b] showLocation(bufLine[b]);
        [put] put(",\"size\":"); [num,size,b] num(size[b]);
    }
    [put] return put("}");
}
unverified proc context(name) uses [showWaves,body,showEffects,fnIndex,bufIndex,issue,put,describe,pureCount,showGraph,spec,showProc,uses,edge,impl,seen,fnName,nf,has,contract] {
    [fnIndex,name] var f = fnIndex[name];
    [bufIndex,name] var b = bufIndex[name];
    [f,b] if (!f && !b) { [issue,name] issue(1,"unknown-symbol",name); }
    [put] put("{\"symbol\":"); [describe,name,f,b] describe(name,f,b);
    [f] if (f) { [showEffects,f] showEffects(f); }
    [f,pureCount] var pure = f && f<=pureCount[0];
    [pure,body,f] if (pure && !body[f]) { [showWaves,f] showWaves(f); }
    [put] put(",\"definition\":");
    [pure] if (pure) { [showGraph,f,spec] showGraph(f,spec[f]); }
    else {
        [f] if (f) { [showProc,f] showProc(f,1); } else { [put] put("null"); }
    }
    [put] put(",\"dependencies\":[");
    [uses,pure,spec,f] var list = uses[pure ? spec[f] : f];
    [list] var d = list;
    [edge,d] while (edge[d]) {
        [d,list] if (d!=list) { [put] put(","); }
        [pure,impl,seen,d,fnIndex,edge] var g = pure ? impl[seen[d]] : fnIndex[edge[d]];
        [describe,g,fnName,edge,d,bufIndex] describe(g ? fnName[g] : edge[d],g,g ? 0 : bufIndex[edge[d]]);
        [d] d = d+1;
    }
    [put] put("],\"dependents\":[");
    [] var i = 1;
    [] var found = 0;
    [i,nf] while (i<=nf[0]) {
        [i,pureCount,pure,has,uses,spec,contract,f,name] var direct = i<=pureCount[0] ? (pure && has(uses[spec[i]],contract[f],1)) : has(uses[i],name,1);
        [direct] if (direct) {
            [found] if (found) { [put] put(","); }
            [describe,fnName,i] describe(fnName[i],i,0);
            [] found = 1;
        }
        [i] i = i+1;
    }
    [put] return put("]}\n");
}

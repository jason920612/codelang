// Shared source and graph readers. Keep the backing tables in each
// front end so the bootstrap buffer layout stays unchanged.
unverified proc need(s) uses [readWord,issue,row,currentToken] {
    [readWord,s,issue,row,currentToken] return readWord(s) ? 0 : issue(row(currentToken),"expected",s);
}
// A positive spelling probes a delimiter. Zero consumes any token,
// -1 reads quoted text, -2 reads a source or graph identifier.
// Only a quoted identifier requires scanning before advancing.
unverified proc readWord(request) uses [wordMode,wire,tokenKind,currentToken,nameStep,byte,tokenText,pop,cursor,tokens,nextToken,error,wordError] {
    [wordMode,request,wire,tokenKind,currentToken] var used = wordMode(request,wire[0],tokenKind(currentToken[0]));
    [used] while (used>=0) {
        [nameStep,used,byte,tokenText,currentToken] used = nameStep(used,byte(tokenText(currentToken[0]),used),1);
    }
    [pop,cursor,currentToken,tokens,nextToken,request,used] var value =
        pop(cursor,currentToken,tokens[nextToken(cursor,currentToken)],request,used);
    [value,error,wordError] return value<0 ? error(wordError(value)) : value;
}

// The caller supplies an opening brace, a comma or zero when the
// separator has already been consumed to inspect an optional key.
unverified proc field(key,lead) uses [readWord,issue,row,need,currentToken] {
    [lead] if (lead) { [need,lead] need(lead); }
    [readWord,key,need,issue,row,currentToken] return readWord(-1)==key ?
        need(":") : issue(row(currentToken),"expected-field",key);
}

// A positive reference binds a name. Zero checks the entire list for
// unused declarations. Only a context query may pass -1 to read a name.
unverified proc has(list,name,at,reference,owner) uses [edgeWindow,edge,seen,scanEdge,edgeStart,indexEdge,edgeIndex,indexedEdge,recordDependency,edgeFault,issue] {
    [list] var d = list;
    [d] while (d>0) {
        [scanEdge,list,d,edge,name,seen,edgeWindow,owner] d = scanEdge(list,d,edge[d],name,seen[d],edgeWindow[owner]);
    }
    // Slot zero is empty. Only a failed short scan builds the index.
    [edgeStart,d,list] var stop = edgeStart(d,list);
    [edge,stop] while (edge[stop]) {
        [indexEdge,edgeIndex,edge,stop,owner] stop = indexEdge(edgeIndex[edge[stop],1],owner,stop);
    }
    [indexedEdge,edgeIndex,name,owner,list,edgeWindow,d,stop] var k = indexedEdge(edgeIndex[name],owner,list,edgeWindow,d,stop);
    [recordDependency,seen,k,edge,name,reference,list] var hit =
        recordDependency(seen[k,1],edge[k],name,reference,k,list);
    [hit,issue,at,edgeFault,name,edge,k] return hit<0 ?
        issue(at,edgeFault(hit),name?name:edge[k]) : hit;
}
unverified proc edges() uses [nextIndex,error,need,edgeTop,readWord,declareEdge,edgeIndex,edgeWindow,issue,row,edge,currentToken,finishEdges,seen] {
    [need] need("[");
    [edgeTop,nextIndex] var base = nextIndex(edgeTop[0],65536);
    [base] if (!base) { [error] error("limit"); }
    [base] var i = base;
    [readWord] if (!readWord("]")) {
        // Parsing can resume after the contracted functions were bound.
        // Only the statement half of each name is reused by the parser.
        [edgeWindow] edgeWindow[0] = 0;
        [] var more = 1;
        [more] while (more) {
            [readWord] var name = readWord(-2);
            [declareEdge,edgeIndex,name,edge,i,base] i = declareEdge(edgeIndex[name,1],edge[i,1],base,i,name);
            [i] if (i<0) { [issue,row,name,currentToken] issue(row(currentToken),"duplicate",name); }
            [i] if (!i) { [error] error("limit"); }
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [finishEdges,edgeTop,base,i,edge,seen] return finishEdges(edgeTop,base,i,edge[i],seen[i]);
}

unverified proc readParams(s) uses [parameterRow,paramUnit,extent,argLine,row,readRange,beginParameter,wire,need,readWord,inputs,error,parameter,bounds,currentToken] {
    [wire] var json = wire[0];
    [json] var end = json ? "]" : ")";
    [need,json] need(json ? "[" : "(");
    [readWord,end] if (readWord(end)) { [] return 0; }
    [inputs,s,readWord] while (!inputs[s] || readWord(",")) {
        [beginParameter,s,inputs] var p = beginParameter(s,inputs[s,1]);
        [p] if (!p) { [error] error("arity"); }
        [parameterRow,p] var d = parameterRow(p);
        [json] if (json) { [need] need("["); }
        [argLine,p,row,currentToken] argLine[p] = row(currentToken);
        [parameter,p,readWord] parameter[p] = readWord(-2);
        [json] if (!json) { [readRange,d] readRange(d); }
        [need,json] need(json ? "," : ":");
        [bounds,s,p] bounds(s,p);
        [json] if (json) { [readRange,d] readRange(d); [need] need("]"); }
        [paramUnit,p,extent,d] if (paramUnit[p]=="$string" && extent[d]) { [error] error("string-array"); }
    }
    [need,end] return need(end);
}
// Inputs and output precede uses in source, and follow it in a graph.
// Both readers finish at the first update or postcondition.
unverified proc readIntent(s,json) uses [field,need,uses,edges,readParams,bounds,preLine,row,currentToken,readWord,pre,graphExpr] {
    [json] if (json) {
        [field] field("uses",","); [uses,s,edges] uses[s] = edges();
        [field] field("inputs",",");
    }
    [readParams,s] readParams(s);
    [json] if (json) { [field] field("output",","); } else { [need] need("->"); }
    [bounds,s] bounds(s,0);
    [json] if (json) { [need] need(","); }
    else {
        [need] need("{"); [need] need("uses");
        [uses,s,edges] uses[s] = edges();
        [need] need(";");
    }
    [preLine,s,row,currentToken] preLine[s] = row(currentToken);
    [json] if (json) { [field] field("requires",0); }
    [json,readWord] if (json ? !readWord("null") : readWord("requires")) {
        [pre,s,graphExpr,json] pre[s] = graphExpr(json);
        [need,json] return need(json ? "," : ";");
    }
    [json] if (json) { [need] need(","); }
    [] return 0;
}
// Source return has an implicit name at the keyword. A graph node
// always carries its own name, even when it is the final result.
unverified proc readFn(f,json) uses [need,node,nodeCount,nodeLine,row,currentToken,error,field,nodeIdLine,nodeName,readWord,tokenText,declaredUnit,dimension,nodeDeps,edges,nodeExpr,graphExpr] {
    [need,json] need(json ? "[" : "{");
    [] var more = 1;
    [] var i = 0;
    [more] while (more) {
        [node,f,nodeCount,nodeLine,row,currentToken] i = node(f,nodeCount[f,1],nodeLine[f*32,32],row(currentToken));
        [i] if (!i) { [error] error("limit"); }
        [json] if (json) { [field] field("id","{"); }
        else { [readWord] more = !readWord("return"); [more] if (more) { [need] need("let"); } }
        [nodeIdLine,i,more,row,currentToken,nodeLine] nodeIdLine[i] = more ? row(currentToken) : nodeLine[i];
        [nodeName,i,more,readWord] nodeName[i] = more ? readWord(-2) : "result";
        [json] if (json) {
            [need] need(",");
            [tokenText,currentToken] if (tokenText(currentToken[0])=="unit") {
                [nodeName,i] if (nodeName[i]=="result") { [error] error("unit-on-result"); }
                [field] field("unit",0); [declaredUnit,i,dimension] declaredUnit[i] = dimension(0); [need] need(",");
            }
            [field] field("depends",0);
        } else { [more] if (more) { [declaredUnit,i,dimension] declaredUnit[i] = dimension(1); } }
        [nodeDeps,i,edges] nodeDeps[i] = edges();
        [json] if (json) { [field] field("expr",","); } else { [need] need("="); }
        [nodeExpr,i,graphExpr,json] nodeExpr[i] = graphExpr(json);
        [need,json] need(json ? "}" : ";");
        [json] if (json) { [readWord] more = readWord(","); }
    }
    [json] if (json) {
        [nodeName,i] if (nodeName[i]!="result") { [error] error("missing-return"); }
        [need] need("]");
    }
    [] return 0;
}
// Graphs pair an intent with its implementation. A source definition
// names its intent separately. Both forms share the body and proof.
unverified proc graphFn(json) uses [readWord,field,readDeclaration,contract,intentName,need,typeToken,currentToken,error,wide,exempt,readIntent,row,graphExpr,readClause,updateSize,postLine,multiResult,post,readFn,nodeCount,body,graphBlock,splitLine,split,cut,integer] {
    [] var f = 0;
    [] var dataflow = 1;
    [json,readWord] if (json || readWord("intent")) {
        [json] if (json) {
            [field] field("fn","{");
            [readDeclaration] f = readDeclaration(0);
            [field] field("intent",",");
        }
        [readDeclaration] var s = readDeclaration(1);
        [json] if (json) {
            [contract,f,intentName,s] contract[f] = intentName[s];
            [need] need(",");
            [typeToken,currentToken] if (typeToken(currentToken,1,"arithmetic")) {
                [field] field("arithmetic",0);
                [wide,s,readWord,error] wide[s] = readWord(-1)=="i64" ? 1 : error("arithmetic");
                [need] need(",");
            }
            [field] field("unverified",0);
            [exempt,f,readWord,need] exempt[f] = readWord("true") ? 1 : need("false");
        } else {
            [readWord] if (readWord("<")) {
                [wide,s,readWord,need] wide[s] = readWord("i64") ? 1 : need("i32");
                [need] need(">");
            }
        }
        [readIntent,s,json] readIntent(s,json);
        [json] if (!json) { [readClause,s] while (readClause(s)) {} }
        else {
            [typeToken,currentToken] if (typeToken(currentToken,1,"updates")) {
                [field] field("updates",0); [need] need("[");
                [readWord] var list = readWord("[");
                [readClause,s] readClause(s);
                [list] if (list) {
                    [need] need(",");
                    [updateSize,s,readWord] while (updateSize[s]==1 || readWord(",")) {
                        [need] need("[");
                        [readClause,s] readClause(s);
                    }
                    [need] need("]");
                }
                [need] need(",");
            }
        }
        [postLine,s,row,currentToken] postLine[s] = row(currentToken);
        [multiResult,s,typeToken,currentToken,json] multiResult[s] = typeToken(currentToken,json,"allows");
        [json] if (json) { [field,multiResult,s] field(multiResult[s] ? "allows" : "ensures",0); }
        else { [need,multiResult,s] need(multiResult[s] ? "allows" : "ensures"); }
        [post,s,graphExpr,json] post[s] = graphExpr(json);
        [need,json] need(json ? "," : ";");
        [json] if (!json) { [need] return need("}"); }
        [readWord] var form = readWord(-1); [need] need(":");
        [form,error] dataflow = form=="nodes" ? 1 : form=="body" ? 0 : error("expected-field");
    } else {
        [readWord] var skip = readWord("unverified");
        [skip,readWord] dataflow = skip || !readWord("proc");
        [dataflow] if (dataflow) { [need] need("fn"); }
        [readDeclaration] f = readDeclaration(0);
        [exempt,f,skip] exempt[f] = skip;
        [need] need("implements");
        [contract,f,readWord] contract[f] = readWord(-2);
    }
    [dataflow] if (dataflow) { [readFn,f,json] readFn(f,json); }
    else {
        [exempt,f] if (exempt[f]) { [error] error("contract"); }
        [nodeCount,f] nodeCount[f] = 1;
        [body,f,graphBlock] body[f] = graphBlock(0,1);
        [body,f] if (!body[f]) { [error] error("missing-return"); }
    }
    [json,readWord] if (readWord(json ? "," : "proof")) {
        [json] if (json) { [field] field("split",0); [need] need("["); }
        else { [need] need("{"); [need] need("split"); }
        [splitLine,f,row,currentToken] splitLine[f] = row(currentToken);
        [split,f,readWord] split[f] = readWord(-2);
        [need,json] need(json ? "," : "at");
        [cut,f,integer] cut[f] = integer(2);
        [need,json] need(json ? "]" : ";");
        [json] if (!json) { [need] need("}"); }
    }
    [need] return need("}");
}
unverified proc readPure() uses [wire,field,need,readWord,graphFn,peek,error,sourceSection,tokens,nextToken,cursor,currentToken] {
    [wire] if (wire[0]) {
        [field] field("functions",0); [need] need("[");
        [readWord] if (!readWord("]")) {
            [graphFn] graphFn(1);
            [readWord] while (readWord(",")) { [graphFn] graphFn(1); }
            [need] need("]");
        }
        [wire] if (wire[0]==1) {
            [need] need("}");
            [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
        } else { [need] need(","); }
    } else {
        [sourceSection,currentToken,tokens,nextToken,cursor] while (sourceSection(
            currentToken,tokens[nextToken(cursor,currentToken)],"buffer","unverified","proc")) {
            [graphFn] graphFn(0);
        }
    }
    [] return 0;
}


// Bind values and calls without expanding a callee. Local and global
// topological orders are independent.
buffer order[45088];
buffer wave[45088];
buffer state[1409];
buffer visitParent[1409];
buffer schedule[1409];
buffer scheduled[1];

unverified proc link() uses [parameterRow,nameSlots,varLo,varHi,lower,upper,varUnit,paramUnit,argLine,nodeIdLine,linkView,nf,ns,intentName,intentIndex,contract,issue,fnLine,linkDefinition,impl,spec,arity,inputs,nodeCount,parameter,nodeName,fnIndex,addLocal,local,intentLine] {
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [intentIndex,contract,f] var s = intentIndex[contract[f]];
        [s] if (!s) { [issue,fnLine,f,contract] issue(fnLine[f],"unknown-intent",contract[f]); }
        [linkDefinition,impl,s,spec,f,contract,intentName] var linked = linkDefinition(impl[s,1],spec[f,1],f,s,contract[f],intentName[s]);
        [linked] if (!linked) { [issue,fnLine,f,contract] issue(fnLine[f],"duplicate",contract[f]); }
        [arity,f,inputs,s] arity[f] = inputs[s];
        [] var n = 0;
        [n,arity,f,nodeCount] while (n<arity[f]+nodeCount[f]-1) {
            [n,arity,f,parameter,s,nodeName] var name = n<arity[f] ? parameter[s*8+n] : nodeName[f*32+n-arity[f]];
            [n,arity,f,argLine,s,nodeIdLine] var at = n<arity[f] ? argLine[s*8+n] : nodeIdLine[f*32+n-arity[f]];
            [name,fnIndex] if (name=="result" || fnIndex[name]) { [issue,at,name] issue(at,"reserved",name); }
            [n,arity,f] if (n<arity[f]) {
                [s,n] var p = s*8+n;
                [parameterRow,p] var d = parameterRow(p);
                // Give scalar and array parameters the same declaration rows as locals.
                [linkView,varLo,d,varHi,varUnit,lower,p,upper,paramUnit] linkView(varLo[d,1],varHi[d,1],varUnit[d,1],lower[p],upper[p],paramUnit[p]);
            }
            [addLocal,local,f,n,name,nameSlots] n = addLocal(local[f*64,64],n,name,nameSlots[name/2,1]);
            [n] if (!n) { [issue,at,name] issue(at,"duplicate",name); }
        }
        [local,f,n] local[f*64+n] = "result";
        [f] f = f+1;
    }
    [] var j = 1;
    [j,ns] while (j<=ns[0]) {
        [impl,j] if (!impl[j]) { [issue,intentLine,j,intentName] issue(intentLine[j],"missing-implementation",intentName[j]); }
        [j] j = j+1;
    }
    [] return 0;
}

// Context -1 is ensures, 0 is requires, positive values index body nodes.
// In a checked block, -(edge list + 1) identifies the current statement.
// A comparison may need its signed difference elsewhere in this body
// or contract. Compute eligibility once during binding, before replay.
buffer orderedUse[1409];

// Bind once, then follow the recorded slots in declared dependency order.
// A shared predecessor has already published its wave and order position.
unverified proc visit(f,i,placed) uses [beginNode,edge,seen,visit,nodeCount,arity,wave,issue,nodeLine,nodeName,bindName,nodeExpr,has,nodeDeps,order,dataParent,nextWave,finishNode,error] {
    [beginNode,wave,i] var stateId = beginNode(wave[i,1]);
    [stateId] if (stateId>0) { [placed] return placed; }
    [stateId] if (stateId<0) { [issue,nodeLine,i,nodeName] issue(nodeLine[i],"cycle",nodeName[i]); }
    [bindName,nodeExpr,i,f] if (bindName(nodeExpr[i],f,i,0)) { [issue,nodeLine,i,nodeName] issue(nodeLine[i],"type",nodeName[i]); }
    [nodeDeps,i] var d = nodeDeps[i];
    [has,d,i,nodeLine] has(d,0,nodeLine[i],0,0);
    [] var level = 1;
    [edge,d] while (edge[d]) {
        [dataParent,f,arity,nodeCount,seen,d] var parent = dataParent(f,arity[f],nodeCount[f],seen[d]);
        [parent,nodeName,edge,d] if (parent<0 || (parent && nodeName[parent]!=edge[d])) { [error] error("internal-edge"); }
        [parent] if (parent) {
            [visit,f,parent,placed] placed = visit(f,parent,placed);
            [nextWave,level,wave,parent] level = nextWave(level,wave[parent]);
        }
        [d] d = d+1;
    }
    [finishNode,wave,i,order,f,placed,nodeCount,level] return finishNode(wave[i,1],order[f*32+placed,1],f,i,placed,nodeCount[f],level);
}
// Advance the caller before descending. Finishing a callee resumes at
// its next sibling, preserving declaration order without C recursion.
unverified proc sortFn(root) uses [peakCells,cellsUsed,includePeak,error,intentIndex,intentName,state,visitParent,startVisit,advanceVisit,finishVisit,issue,fnLine,fnName,uses,spec,edge,seen,impl,schedule,scheduled] {
    [state,root] if (state[root]<0) { [] return 0; }
    [startVisit,state,root,visitParent,uses,spec] var f = startVisit(state[root,1],visitParent[root,1],0,root,uses[spec[root]]);
    [f] while (f) {
        [state,f] var d = state[f];
        [edge,d] if (edge[d]) {
            [advanceVisit,state,f,edge,d,seen,intentIndex,intentName,impl] var g = advanceVisit(
                state[f,1],edge[d],seen[d],intentIndex[edge[d]],intentName[seen[d]],impl[seen[d]]);
            [g] if (!g) { [error] error("internal-edge"); }
            [state,g] if (state[g]>0) { [issue,fnLine,g,fnName] issue(fnLine[g],"cycle",fnName[g]); }
            [state,g] if (!state[g]) {
                [startVisit,state,g,visitParent,f,uses,spec] f = startVisit(state[g,1],visitParent[g,1],f,g,uses[spec[g]]);
            } else {
                [peakCells,f,includePeak,g] peakCells[f] = includePeak(f,peakCells[f],peakCells[g]);
            }
        } else {
            [finishVisit,state,f,visitParent,schedule,scheduled,peakCells,cellsUsed] f =
                finishVisit(state[f,1],visitParent[f,1],schedule[scheduled[0],1],scheduled,f,
                    peakCells[f,1],peakCells[visitParent[f],1],cellsUsed[f]);
        }
    }
    [] return 0;
}

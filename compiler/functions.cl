// Intent contracts and pure dataflow nodes. Intent and implementation
// names resolve after parsing, so either order is legal.
buffer ns[1];
buffer wide[1025];
buffer intentName[1025];
buffer intentLine[1025];
buffer impl[1025];
buffer spec[1025];
buffer contract[1025];
buffer exempt[1025];
buffer inputs[1025];
buffer parameter[8200];
buffer lower[8200];
buffer upper[8200];
buffer outLo[1025];
buffer outHi[1025];
buffer pre[1025];
buffer post[1025];
buffer multiResult[1025];
buffer nodeCount[1025];
buffer nodeName[32800];
buffer nodeLine[32800];
buffer nodeExpr[32800];
buffer nodeDeps[32800];
buffer split[1025];
buffer splitSlot[1025];
buffer cut[1025];
buffer splitLine[1025];
buffer preLine[1025];
buffer postLine[1025];
buffer nodeIdLine[32800];

unverified proc field(key) uses [readWord,issue,row,need,currentToken] {
    [readWord,key] if (readWord(0)!=key) { [issue,row,key,currentToken] issue(row(currentToken),"expected-field",key); }
    [need] need(":");
    [] return 0;
}
unverified proc comma(key) uses [need,field] { [need] need(","); [field,key] return field(key); }
unverified proc graphExpr(depth) uses [readOperands,error,issue,row,tokenKind,make,readWord,take,integer,tokenText,alpha,need,len,byte,currentToken] {
    [row,currentToken] var at = row(currentToken);
    [depth] if (depth>64) { [issue,at] issue(at,"limit","expression height"); }
    [tokenKind,alpha,byte,tokenText,currentToken] if (tokenKind(currentToken[0])==3 && alpha(byte(tokenText(currentToken[0]),0))) { [make,readWord,at] return make("id",readWord(1),at); }
    [take] if (!take("[")) { [make,integer,at] return make("num",integer(2),at); }
    [readWord] var k = readWord(0);
    [] var name = 0;
    [k] if (k=="text") {
        [need] need(",");
        [readWord] var value = readWord(0);
        [need] need("]");
        [make,value,at] return make("text",value,at);
    }
    [k] if (k=="call" || k=="at" || k=="slice" || k=="span") {
        [need] need(",");
        [readWord] name = readWord(1);
    } else {
        [len,k] if (len(k)>2) { [error] error("operator"); }
    }
    [readOperands,k,name,at,depth] return readOperands(k,name,at,depth,depth-1,1);
}
buffer intentIndex[65536];
unverified proc bounds(s,p) uses [strings,tokenKind,tokenText,currentToken,take,wide,paramUnit,outUnit,readUnit,wire,need,integer,error,lower,upper,outLo,outHi] {
    // The graph spells the scalar type ["string"]. A quoted number
    // still follows the ordinary integer path, including i64 bounds.
    [wire] if (wire[0]) { [need] need("["); }
    [wire,tokenKind,currentToken,tokenText,take] var textType = wire[0] ?
        tokenKind(currentToken[0])==3 && tokenText(currentToken[0])=="string" : take("string");
    [textType] if (textType) {
        [wire] if (wire[0]) { [take] take(0); [need] need("]"); }
        [strings] strings[0] = 1;
        [p] if (p) {
            [paramUnit,p] paramUnit[p] = "$string";
            [lower,p] lower[p] = 0;
            [upper,p] upper[p] = 536870912;
        } else {
            [outUnit,s] outUnit[s] = "$string";
            [outLo,s] outLo[s] = 0;
            [outHi,s] outHi[s] = 536870912;
        }
        [] return 0;
    }
    [integer] var lowBound = integer(2);
    [need,wire] need(wire[0] ? "," : "..");
    [integer] var highBound = integer(2);
    [p] if (p) { [paramUnit,p,readUnit] paramUnit[p] = readUnit(); }
    else { [outUnit,s,readUnit] outUnit[s] = readUnit(); }
    [wire] if (wire[0]) { [need] need("]"); }
    [lowBound,highBound,wide,s] if (lowBound>highBound || (!wide[s] && (lowBound < -2147483648 || highBound>2147483647))) { [error] error("range"); }
    [p] if (p) {
        [lower,p,lowBound] lower[p] = lowBound;
        [upper,p,highBound] upper[p] = highBound;
    } else {
        [outLo,s,lowBound] outLo[s] = lowBound;
        [outHi,s,highBound] outHi[s] = highBound;
    }
    [] return 0;
}
unverified proc readParams(s) uses [parameterRow,paramUnit,extent,argLine,row,readView,wire,need,take,inputs,error,parameter,readWord,bounds,currentToken] {
    [wire] var json = wire[0];
    [json] var end = json ? "]" : ")";
    [need,json] need(json ? "[" : "(");
    [take,end] if (!take(end)) {
        [] var more = 1;
        [more] while (more) {
            [inputs,s] if (inputs[s]>=8) { [error] error("arity"); }
            [s,inputs] var p = s*8+inputs[s];
            [inputs,s] inputs[s] = inputs[s]+1;
            [json] if (json) { [need] need("["); }
            [argLine,p,row,currentToken] argLine[p] = row(currentToken);
            [parameter,p,readWord] parameter[p] = readWord(1);
            [json] if (!json) { [readView,s,p] readView(s,p); }
            [need,json] need(json ? "," : ":");
            [bounds,s,p] bounds(s,p);
            [json] if (json) { [readView,s,p] readView(s,p); [need] need("]"); }
            [parameterRow,paramUnit,p,extent] if (paramUnit[p]=="$string" && extent[parameterRow(p)]) { [error] error("string-array"); }
            [take] more = take(",");
        }
        [need,end] need(end);
    }
    [] return 0;
}
unverified proc readIntent() uses [preLine,postLine,row,readUpdate,wide,readDeclaration,readParams,need,bounds,uses,edges,take,pre,expr,post,multiResult,currentToken] {
    [readDeclaration] var s = readDeclaration(1);
    [take] if (take("<")) {
        [wide,s,take] wide[s] = take("i64");
        [wide,s] if (!wide[s]) { [need] need("i32"); }
        [need] need(">");
    }
    [readParams,s] readParams(s);
    [need] need("->");
    [bounds,s] bounds(s,0);
    [need] need("{");
    [need] need("uses");
    [uses,s,edges] uses[s] = edges();
    [need] need(";");
    [preLine,s,row,currentToken] preLine[s] = row(currentToken);
    [take] if (take("requires")) { [pre,s,expr] pre[s] = expr(); [need] need(";"); }
    [readUpdate,s] readUpdate(s);
    [postLine,s,row,currentToken] postLine[s] = row(currentToken);
    [multiResult,s,take] multiResult[s] = take("allows");
    [multiResult,s] if (!multiResult[s]) { [need] need("ensures"); }
    [post,s,expr] post[s] = expr();
    [need] need(";");
    [need] return need("}");
}
unverified proc readFn() uses [nodeIdLine,declaredUnit,readUnit,body,procBlock,nodeCount,take,need,readDeclaration,error,exempt,contract,readWord,node,nodeLine,nodeName,nodeDeps,edges,nodeExpr,expr,split,splitLine,row,cut,integer,currentToken] {
    [take] var skip = take("unverified");
    [skip,take] var seqForm = !skip && take("proc");
    [seqForm] if (!seqForm) { [need] need("fn"); }
    [readDeclaration] var f = readDeclaration(0);
    [exempt,f,skip] exempt[f] = skip;
    [need] need("implements");
    [contract,f,readWord] contract[f] = readWord(1);
    [seqForm] if (seqForm) {
        [nodeCount,f] nodeCount[f] = 1;
        [body,f,procBlock] body[f] = procBlock(0,1);
        [body,f] if (!body[f]) { [error] error("missing-return"); }
    } else {
        [need] need("{");
        [] var last = 0;
        [last] while (!last) {
            [node,f,nodeCount,nodeLine,row,currentToken] var i = node(f,nodeCount[f,1],nodeLine[f*32,32],row(currentToken));
            [i] if (!i) { [error] error("limit"); }
            [nodeIdLine,i,row,currentToken] nodeIdLine[i] = row(currentToken);
            [take] last = take("return");
            [last] if (last) { [nodeName,i] nodeName[i] = "result"; }
            else { [need] need("let"); [nodeIdLine,i,row,currentToken] nodeIdLine[i] = row(currentToken); [nodeName,i,readWord] nodeName[i] = readWord(1); [declaredUnit,i,readUnit] declaredUnit[i] = readUnit(); }
            [nodeDeps,i,edges] nodeDeps[i] = edges();
            [need] need("=");
            [nodeExpr,i,expr] nodeExpr[i] = expr();
            [need] need(";");
        }
    }
    [take] if (take("proof")) {
        [need] need("{"); [need] need("split"); [splitLine,f,row,currentToken] splitLine[f] = row(currentToken); [split,f,readWord] split[f] = readWord(1);
        [need] need("at"); [cut,f,integer] cut[f] = integer(2); [need] need(";"); [need] need("}");
    }
    [need] return need("}");
}
unverified proc graphFn() uses [preLine,postLine,nodeIdLine,readUpdate,wide,multiResult,dimension,tokenText,declaredUnit,body,readWord,graphBlock,need,field,readDeclaration,error,comma,contract,intentName,exempt,take,uses,edges,readParams,bounds,pre,graphExpr,post,node,nodeLine,nodeName,nodeDeps,nodeExpr,nodeCount,split,splitLine,row,cut,integer,currentToken] {
    [need] need("{"); [field] field("fn");
    [readDeclaration] var f = readDeclaration(0);
    [comma] comma("intent");
    [readDeclaration] var s = readDeclaration(1);
    [contract,f,intentName,s] contract[f] = intentName[s];
    [need] need(",");
    [tokenText,currentToken] if (tokenText(currentToken[0])=="arithmetic") {
        [field] field("arithmetic");
        [readWord] if (readWord(0)!="i64") { [error] error("arithmetic"); }
        [wide,s] wide[s] = 1;
        [need] need(",");
    }
    [field] field("unverified");
    [exempt,f,take] exempt[f] = take("true");
    [exempt,f] if (!exempt[f]) { [need] need("false"); }
    [comma] comma("uses"); [uses,s,edges] uses[s] = edges();
    [comma] comma("inputs"); [readParams,s] readParams(s);
    [comma] comma("output"); [bounds,s] bounds(s,0);
    [need] need(","); [preLine,s,row,currentToken] preLine[s] = row(currentToken); [field] field("requires");
    [take] if (!take("null")) { [pre,s,graphExpr] pre[s] = graphExpr(1); }
    [need] need(",");
    [tokenText,currentToken] if (tokenText(currentToken[0])=="updates") { [readUpdate,s] readUpdate(s); [need] need(","); }
    [postLine,s,row,currentToken] postLine[s] = row(currentToken);
    [multiResult,s,tokenText,currentToken] multiResult[s] = tokenText(currentToken[0])=="allows";
    [field,multiResult,s] field(multiResult[s] ? "allows" : "ensures");
    [post,s,graphExpr] post[s] = graphExpr(1);
    [need] need(","); [readWord] var form = readWord(0); [need] need(":");
    [form] if (form=="body") {
        [exempt,f] if (exempt[f]) { [error] error("contract"); }
        [nodeCount,f] nodeCount[f] = 1;
        [body,f,graphBlock] body[f] = graphBlock(0,1);
        [body,f] if (!body[f]) { [error] error("missing-return"); }
    } else {
        [form] if (form!="nodes") { [error] error("expected-field"); }
        [need] need("[");
        [] var more = 1;
        [more] while (more) {
            [node,f,nodeCount,nodeLine,row,currentToken] var i = node(f,nodeCount[f,1],nodeLine[f*32,32],row(currentToken));
            [i] if (!i) { [error] error("limit"); }
            [need] need("{"); [field] field("id"); [nodeIdLine,i,row,currentToken] nodeIdLine[i] = row(currentToken); [nodeName,i,readWord] nodeName[i] = readWord(1);
            [need] need(",");
            [tokenText,currentToken] if (tokenText(currentToken[0])=="unit") {
                [nodeName,i] if (nodeName[i]=="result") { [error] error("unit-on-result"); }
                [field] field("unit"); [declaredUnit,i,dimension] declaredUnit[i] = dimension(); [need] need(",");
            }
            [field] field("depends"); [nodeDeps,i,edges] nodeDeps[i] = edges();
            [comma] comma("expr"); [nodeExpr,i,graphExpr] nodeExpr[i] = graphExpr(1);
            [need] need("}");
            [take] more = take(",");
        }
        [nodeName,f,nodeCount] if (nodeName[f*32+nodeCount[f]-1]!="result") { [error] error("missing-return"); }
        [need] need("]");
    }
    [take] if (take(",")) {
        [field] field("split"); [need] need("["); [splitLine,f,row,currentToken] splitLine[f] = row(currentToken); [split,f,readWord] split[f] = readWord(1); [need] need(",");
        [cut,f,integer] cut[f] = integer(2); [need] need("]");
    }
    [need] return need("}");
}
unverified proc readPure() uses [wire,field,need,take,graphFn,peek,error,tokenText,tokens,nextToken,cursor,readIntent,readFn,currentToken] {
    [wire] if (wire[0]) {
        [field] field("functions"); [need] need("[");
        [take] if (!take("]")) {
            [graphFn] graphFn();
            [take] while (take(",")) { [graphFn] graphFn(); }
            [need] need("]");
        }
        [wire] if (wire[0]==1) {
            [need] need("}");
            [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
        } else { [need] need(","); }
    } else {
        [peek,tokenText,tokens,nextToken,cursor,currentToken] while (peek(currentToken,"$string") && peek(currentToken,"$string")!="buffer" && !(peek(currentToken,"$string")=="unverified" && tokenText(tokens[nextToken(cursor,currentToken)])=="proc")) {
            [take] if (take("intent")) { [readIntent] readIntent(); } else { [readFn] readFn(); }
        }
    }
    [] return 0;
}


// Bind values and calls without expanding a callee. Local and global
// topological orders are independent.
buffer order[32800];
buffer wave[32800];
buffer state[1025];
buffer visitParent[1025];
buffer schedule[1025];
buffer scheduled[1];

unverified proc link() uses [parameterRow,nameSlots,extent,varLo,varHi,lower,upper,varUnit,paramUnit,argLine,nodeIdLine,linkView,nf,ns,intentName,intentIndex,contract,issue,fnLine,linkDefinition,impl,spec,arity,inputs,nodeCount,parameter,nodeName,fnIndex,addLocal,local,intentLine] {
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
                [extent,d] if (extent[d]) {
                    [linkView,varLo,d,varHi,varUnit,lower,p,upper,paramUnit] linkView(varLo[d,1],varHi[d,1],varUnit[d,1],lower[p],upper[p],paramUnit[p]);
                }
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
buffer orderedUse[1025];
unverified proc bind(e,f,ctx) uses [max,strings,orderedUse,wide,spec,bindName,op,val,loc,issue,count,bind,child,operatorClass,operatorType,byte] {
    [op,e] var k = op[e];
    [val,e] var v = val[e];
    [loc,e] var at = loc[e];
    [k] if (k=="num") {
        [wide,spec,f,v] if (!wide[spec[f]] && (v < -2147483648 || v>2147483647)) { [issue,at] issue(at,"range","i32"); }
        [] return 0;
    }
    [k] if (k!="id" && k!="at" && k!="==" && k!="!=" && k!="?:" && k!="!" && k!="&&" && k!="||") {
        [orderedUse,f] orderedUse[f] = 1;
    }
    [k] if (k=="slice") { [issue,at,v] issue(at,"slice-context",v); }
    [k] if (k=="id" || k=="at" || k=="span" || k=="call") { [bindName,e,f,ctx] return bindName(e,f,ctx,0); }
    [k] if (k=="text") {
        [strings] strings[0] = 1;
        [strings,max,v] strings[1] = max(strings[1],v);
        [] return 0;
    }
    [] var j = 0;
    [] var bits = 0;
    [j,count,e] while (j<count[e]) {
        [bits,bind,child,e,j,f,ctx] bits = bits*2+bind(child[e*8+j],f,ctx);
        [j] j = j+1;
    }
    [k] if (k=="#") {
        [j,bits] if (j!=1 || bits) { [issue,at,k] issue(at,"type",k); }
        [] return 0;
    }
    [k,operatorClass,byte] var family = k=="neg" ? 6 : operatorClass(byte(k,0),byte(k,1));
    [operatorType,family,j,bits] var category = operatorType(family,j,bits);
    [category] if (category<0) { [issue,at,k] issue(at,"type",k); }
    [category] return category;
}
// Bind once, then follow the recorded slots in declared dependency order.
// A shared predecessor has already published its wave and order position.
unverified proc visit(f,i,placed) uses [beginNode,edge,seen,visit,nodeCount,arity,wave,issue,nodeLine,nodeName,bind,nodeExpr,exact,nodeDeps,order,dataParent,nextWave,finishNode,error] {
    [beginNode,wave,i] var stateId = beginNode(wave[i,1]);
    [stateId] if (stateId>0) { [placed] return placed; }
    [stateId] if (stateId<0) { [issue,nodeLine,i,nodeName] issue(nodeLine[i],"cycle",nodeName[i]); }
    [bind,nodeExpr,i,f] if (bind(nodeExpr[i],f,i)) { [issue,nodeLine,i,nodeName] issue(nodeLine[i],"type",nodeName[i]); }
    [exact,nodeDeps,i,nodeLine] exact(nodeDeps[i],nodeLine[i]);
    [nodeDeps,i] var d = nodeDeps[i];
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
        [edge,state,f] if (edge[state[f]]) {
            [advanceVisit,state,f] var d = advanceVisit(state[f,1]);
            // Check each recorded binding against both maps once before
            // the verifier, effects and cache consume it.
            [seen,d,intentIndex,edge,intentName] if (!seen[d] || seen[d]!=intentIndex[edge[d]] || intentName[seen[d]]!=edge[d]) { [error] error("internal-edge"); }
            [impl,seen,d] var g = impl[seen[d]];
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
unverified proc resolve() uses [parameterRow,ownedText,stTop,statementAfter,markStatement,after,action,splitSlot,split,localIndex,local,nameSlots,indexLocal,declSlot,viewSlot,extent,bindUpdate,currentFn,checkUnits,body,bindFlow,arity,fnLine,fnName,link,nf,spec,pre,bind,issue,intentLine,mentions,height,post,visit,nodeCount,wave,nodeLine,nodeName,exact,uses,sortFn] {
    [link] link();
    // Later statements already know the first live sibling in their block.
    [stTop] var point = stTop[0];
    [point] while (point) {
        [markStatement,statementAfter,point,after,action] markStatement(
            statementAfter[point,1],point,after[point],statementAfter[after[point]],action[point],"assert","seal","release");
        [point] point = point-1;
    }
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        // Install every let before binding forward references. No prior
        // function's array descriptor may survive a scalar parameter.
        [] var j = 0;
        [j,arity,f,nodeCount] while (j<arity[f]+nodeCount[f]-1) {
            [local,f,j] var key = local[f*64+j];
            [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
            [j,arity,f] if (j<arity[f]) {
                [parameterRow,declSlot,j,viewSlot,s,extent] declSlot[j] = viewSlot(s,j,extent[parameterRow(s*8+j)]);
            }
            [j] j = j+1;
        }
        // The proof and its dependency report refer to the same parameter.
        [split,f] if (split[f]) {
            [splitSlot,f,localIndex,local,arity,split,nameSlots] splitSlot[f] = localIndex(local[f*64,64],arity[f],split[f],nameSlots[split[f]/2]);
        }
        [pre,s,bind,f] if (pre[s] && !bind(pre[s],f,0)) { [issue,intentLine,s] issue(intentLine[s],"type","requires"); }
        [bindUpdate,f,s] bindUpdate(f,s);
        [bind,post,s,f,mentions,height] if (!bind(post[s],f,-1) || !mentions(height[post[s]])) { [issue,intentLine,s] issue(intentLine[s],"contract","ensures"); }
        [body,f] if (body[f]) {
            [bindFlow,f,body,arity] if (!bindFlow(f,body[f],arity[f],0,0,0)) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        } else { [visit,f,nodeCount] visit(f,f*32+nodeCount[f]-1,0); }
        [body,f,nodeCount] var i = body[f] ? nodeCount[f] : 0;
        [i,nodeCount,f] while (i<nodeCount[f]) {
            [f,i] var n = f*32+i;
            [wave,n] if (!wave[n]) { [issue,nodeLine,n,nodeName] issue(nodeLine[n],"dead-node",nodeName[n]); }
            [i] i = i+1;
        }
        [exact,uses,s,intentLine] exact(uses[s],intentLine[s]);
        [checkUnits,f,s] checkUnits(f,s);
        [ownedText,f] if (ownedText[f]) { [ownedText] ownedText[0] = 1; }
        [f] f = f+1;
    }
    [currentFn] currentFn[0] = 0;
    [] f = 1;
    [f,nf] while (f<=nf[0]) { [sortFn,f] sortFn(f); [f] f = f+1; }
    [] return 0;
}

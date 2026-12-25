// Contracted procedures have only local mutable state. Each local array
// belongs to its declaration, cannot escape and has no aliases.
buffer varLo[24584];
buffer varHi[24584];
// extent is the static allocation bound. A named length is an immutable
// parameter whose actual value is the access bound at every read/write.
buffer extent[24584];
buffer lengthName[24584];
buffer lengthSlot[24584];
buffer typed[16384];
buffer varSlot[16384];
// Temporary descriptors for the current lexical scope only.
buffer declSlot[64];
buffer memOffset[16384];
buffer cellsUsed[1025];
buffer invDeps[16384];
buffer invExpr[16384];
buffer rankDeps[16384];
buffer rankExpr[16384];
buffer scopeAt[16384];
buffer flowScope[1];

unverified proc readRange(i) uses [strings,tokenText,tokenKind,lengthName,dimension,indexUnit,varUnit,readWord,typed,wire,take,need,extent,error,varLo,varHi,integer,currentToken] {
    [wire] var json = wire[0];
    [json,take] if (json || take("[")) {
        [json] if (json) { [need] need("["); }
        [tokenKind,json,currentToken] if (tokenKind(currentToken[0])==(json ? 3 : 1)) { [lengthName,i,readWord] lengthName[i] = readWord(1); }
        else {
            [extent,i,integer] extent[i] = integer(0);
            [extent,i,json] if (extent[i]>1024 || (!json && !extent[i])) { [error] error("array-size"); }
        }
        [json] if (!json) { [indexUnit,i,dimension] indexUnit[i] = dimension(1); }
        [need,json] need(json ? "," : "]");
    }
    [json,take] if (json || take(":")) {
        [typed,i] typed[i] = 1;
        [json,tokenKind,currentToken,tokenText,take] var textType = json ?
            tokenKind(currentToken[0])==3 && tokenText(currentToken[0])=="string" : take("string");
        [textType] if (textType) {
            [extent,i,lengthName,indexUnit] if (extent[i] || lengthName[i] || indexUnit[i]) { [error] error("string-array"); }
            [json] if (json) { [take] take(0); [need] need("]"); [need] need(","); }
            [strings] strings[0] = 1;
            [varUnit,i] varUnit[i] = "$string";
            [varLo,i] varLo[i] = 0;
            [varHi,i] varHi[i] = 536870912;
            [] return 0;
        }
        [varLo,i,integer] varLo[i] = integer(2);
        [need,json] need(json ? "," : "..");
        [varHi,i,integer] varHi[i] = integer(2);
        [varLo,i,varHi] if (varLo[i]>varHi[i]) { [error] error("range"); }
        [json] if (json) {
            [take] if (take(",")) {
                [take] if (!take("null")) { [varUnit,i,dimension] varUnit[i] = dimension(0); }
                [indexUnit,i,dimension] indexUnit[i] = dimension(1);
                [indexUnit,i,extent,lengthName] if (indexUnit[i] && !extent[i] && !lengthName[i]) { [error] error("index-unit"); }
            }
            [need] need("]"); [need] need(",");
        } else { [varUnit,i,dimension] varUnit[i] = dimension(1); }
    }
    [] return 0;
}
buffer invLine[16384];
buffer rankLine[16384];
unverified proc readProof(i) uses [invLine,rankLine,row,wire,need,take,error,invDeps,edges,invExpr,graphExpr,expr,rankDeps,rankExpr,currentToken] {
    [wire] var json = wire[0];
    [invLine,i,row,currentToken] invLine[i] = row(currentToken);
    [json] if (json) { [need] need("["); }
    else { [take] if (!take("invariant")) { [error] error("loop-invariant"); } }
    [invDeps,i,edges] invDeps[i] = edges();
    [json] if (json) { [need] need(","); }
    [invExpr,i,json,graphExpr,expr] invExpr[i] = json ? graphExpr(1) : expr();
    [need,json] need(json ? "," : ";");
    [rankLine,i,row,currentToken] rankLine[i] = row(currentToken);
    [json,take] if (!json && !take("decreases")) { [error] error("loop-decreases"); }
    [rankDeps,i,edges] rankDeps[i] = edges();
    [json] if (json) { [need] need(","); }
    [rankExpr,i,json,graphExpr,expr] rankExpr[i] = json ? graphExpr(1) : expr();
    [json] if (json) { [need] need("]"); }
    [need,json] return need(json ? "," : ";");
}
unverified proc showRange(i,json) uses [lengthName,quote,varUnit,indexUnit,showUnit,typed,extent,put,num,showNumber,varLo,varHi] {
    [typed,i] if (!typed[i]) { [] return 0; }
    [varUnit,i] if (varUnit[i]=="$string") { [put,json] return put(json ? "[0,\"string\"]," : ": string"); }
    [json,extent,i] if (json || extent[i]) {
        [put] put("[");
        [lengthName,i] if (lengthName[i]) {
            [json] if (json) { [quote,lengthName,i] quote(lengthName[i]); }
            else { [put,lengthName,i] put(lengthName[i]); }
        } else { [num,extent,i] num(extent[i]); }
        [json] if (!json) { [put,showUnit,indexUnit,i] stream put(showUnit(indexUnit[i],0)); }
        [put,json] put(json ? "," : "]");
    }
    [json] if (!json) { [put] put(": "); }
    [showNumber,varLo,i,json] showNumber(varLo[i],json); [put,json] put(json ? "," : ".."); [showNumber,varHi,i,json] showNumber(varHi[i],json);
    [put,showUnit,varUnit,i,json] stream put(showUnit(varUnit[i],json));
    [json] if (json) {
        [indexUnit,i,varUnit] if (indexUnit[i] && !varUnit[i]) { [put] put(",null"); }
        [put,showUnit,indexUnit,i] stream put(showUnit(indexUnit[i],1));
        [put] put("],");
    }
    [] return 0;
}
unverified proc showProof(i,json) uses [invExpr,put,showEdges,invDeps,showExpr,rankDeps,rankExpr] {
    [invExpr,i] if (!invExpr[i]) { [] return 0; }
    [put,json] put(json ? "[" : "invariant ");
    [showEdges,invDeps,i,json] showEdges(invDeps[i],json);
    [put,json] put(json ? "," : " "); [showExpr,invExpr,i,json] showExpr(invExpr[i],json);
    [put,json] put(json ? "," : "; decreases ");
    [showEdges,rankDeps,i,json] showEdges(rankDeps[i],json);
    [put,json] put(json ? "," : " "); [showExpr,rankExpr,i,json] showExpr(rankExpr[i],json);
    [put,json] return put(json ? "]," : "; ");
}

unverified proc checkFlowNames(i) uses [variable,globalName,len,builtinNames,bufIndex,fnIndex,issue,varLine,yes,no,checkFlowNames,after] {
    [i] while (i) {
        [variable,i,globalName,len,builtinNames,bufIndex,fnIndex] if (variable[i] && globalName(variable[i],len(variable[i]),builtinNames,bufIndex[variable[i],1],fnIndex[variable[i],1])) { [issue,varLine,i,variable] issue(varLine[i],"reserved",variable[i]); }
        [yes,i] if (yes[i]) { [checkFlowNames,yes,i] checkFlowNames(yes[i]); }
        [no,i] if (no[i]) { [checkFlowNames,no,i] checkFlowNames(no[i]); }
        [after,i] i = after[i];
    }
    [] return 0;
}
// Negative links skip proof annotations. A live statement's link is its
// fall-through continuation, including exits from nested blocks.
buffer statementAfter[16384];
unverified proc bindFlow(f,i,n,depth,used,tail) uses [orderedUse,planFlow,statementAfter,executable,local,nameSlots,varLine,requireWrite,loanCount,updateCount,loc,writeRoot,wide,spec,typed,varLo,varHi,lengthName,bindLength,reserveCells,accessState,transition,bindBranches,max,issue,stLine,fnName,action,flowScope,lhs,op,slot,localIndex,val,target,declSlot,extent,bind,deps,rhs,requireEdge,variable,fnIndex,addLocal,varSlot,memOffset,cellsUsed,scopeAt,invExpr,invDeps,rankExpr,rankDeps,after] {
    [] var exits = 0;
    [i] while (i) {
        [stLine,i] var at = stLine[i];
        [exits] if (exits) { [issue,at,fnName,f] issue(at,"dead-node",fnName[f]); }
        [action,i] var k = action[i];
        [k] if (k=="set" || k=="while") { [orderedUse,f] orderedUse[f] = 1; }
        [k] if (k=="do") { [issue,at] issue(at,"unused-result","call"); }
        [flowScope,n] flowScope[0] = n;
        [lhs,i] var l = lhs[i];
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [slot,l,localIndex,local,f,n,val,nameSlots] slot[l] = localIndex(local[f*64,64],n,val[l],nameSlots[val[l]/2]);
                [slot,l] if (slot[l]<0) { [issue,at,val,l] issue(at,"unknown-value",val[l]); }
                [target,l,declSlot,slot] target[l] = declSlot[slot[l]];
                [target,l,extent] if (!target[l] || extent[target[l]]) { [issue,at,val,l] issue(at,"immutable",val[l]); }
            } else {
                [bind,l,f,deps,i] bind(l,f,-1-deps[i]);
                [target,l] var d = target[l];
                [extent,d] if (!extent[d]) { [issue,at,val,l] issue(at,"immutable",val[l]); }
                [requireWrite,loanCount,d,updateCount,accessState,slot,l] var allowed = requireWrite(
                    loanCount,d,d>=16384 ? updateCount[d-16384] : 0,d>=16384 ? 0 : accessState[slot[l]]);
                [allowed] if (!allowed) {
                    [issue,loc,l,val] issue(loc[l],"read-only",val[l]);
                }
            }
        }
        [lengthName,i] if (lengthName[i]) { [bindLength,f,i] bindLength(f,i); }
        [k] var branch = k=="if" || k=="while";
        [k] if (k=="seal" || k=="release") { [transition,f,i,n] transition(f,i,n); }
        else {
            [k,extent,i,l,op] if (k=="return" || (k=="var" && !extent[i]) || (k=="set" && op[l]=="id")) { [writeRoot,i] writeRoot[0] = i; }
            [bind,rhs,i,f,deps,branch,k] if (bind(rhs[i],f,-1-deps[i])!=(branch || k=="assert")) { [issue,at,k] issue(at,"type",k); }
            [writeRoot] writeRoot[0] = 0;
        }
        [requireEdge,deps,i,at] requireEdge(deps[i],0,at,0,0);
        [k] if (k=="var") {
            [wide,spec,f] var big = wide[spec[f]];
            [typed,i] if (!typed[i]) {
                [typed,i] typed[i] = 1;
                [varLo,i,big] varLo[i] = big ? -9223372036854775808 : -2147483648;
                [varHi,i,big] varHi[i] = big ? 9223372036854775807 : 2147483647;
            }
            [big,varLo,i,varHi] if (!big && (varLo[i] < -2147483648 || varHi[i]>2147483647)) { [issue,at] issue(at,"range","i32"); }
            [variable,i] var name = variable[i];
            [name,fnIndex] if (name=="result" || fnIndex[name]) { [issue,varLine,i,name] issue(varLine[i],"reserved",name); }
            [varSlot,i,n] varSlot[i] = n;
            [n] if (n>=64) { [issue,varLine,i,name] issue(varLine[i],"limit",name); }
            [addLocal,local,f,n,name,nameSlots] n = addLocal(local[f*64,64],n,name,nameSlots[name/2,1]);
            [n] if (!n) { [issue,varLine,i,name] issue(varLine[i],"duplicate",name); }
            [declSlot,n,i] declSlot[n-1] = i;
            [accessState,n,extent,i] accessState[n-1] = extent[i] ? 1 : 0;
            [extent,i] if (extent[i]) {
                [op,rhs,i,val] if (op[rhs[i]]!="num" || val[rhs[i]]!=0) { [issue,at,name] issue(at,"zero-initializer",name); }
                [memOffset,i,used] memOffset[i] = used;
                [reserveCells,used,extent,i] used = reserveCells(used,extent[i]);
                [used] if (used<0) { [issue,at,name] issue(at,"array-size",name); }
                [cellsUsed,f,max,used] cellsUsed[f] = max(cellsUsed[f],used);
            }
        }
        [k] if (k=="while") {
            [scopeAt,i,n] scopeAt[i] = n;
            [bind,invExpr,i,f,invDeps] if (!bind(invExpr[i],f,-1-invDeps[i])) { [issue,at] issue(at,"type","invariant"); }
            [requireEdge,invDeps,i,at] requireEdge(invDeps[i],0,at,0,0);
            [bind,rankExpr,i,f,rankDeps] if (bind(rankExpr[i],f,-1-rankDeps[i])) { [issue,at] issue(at,"type","decreases"); }
            [requireEdge,rankDeps,i,at] requireEdge(rankDeps[i],0,at,0,0);
        }
        [planFlow,statementAfter,i,executable,after,tail,k] var resume = planFlow(statementAfter[i,1],i,
            executable(after[i],statementAfter[after[i]]),tail,k=="while");
        [branch] if (branch) {
            [bindBranches,f,i,n,depth,used,resume] exits = bindBranches(f,i,n,depth,used,resume);
        }
        [k] if (k=="return") { [] exits = 1; }
        [after,i] i = after[i];
    }
    [exits] return exits;
}

// A path appends one immutable record per dynamic write, linked to
// earlier writes to the same declaration. Skip disjoint writes,
// stop at a possible alias, and never assume an initial value after havoc.
buffer lastStore[24584];
buffer stores[32768];
buffer axes[1];
buffer havocTag[16384];
buffer epoch[1];

unverified proc bindLength(f,i) uses [parameterRow,local,nameSlots,lengthName,stLine,requireEdge,deps,localIndex,arity,lengthSlot,spec,lower,upper,issue,extent,paramUnit,indexUnit] {
    [lengthName,i] var name = lengthName[i];
    [stLine,i] var at = stLine[i];
    [requireEdge,deps,i,name,at] requireEdge(deps[i],name,at,1,0);
    [lengthSlot,i,localIndex,local,f,arity,name,nameSlots] lengthSlot[i] = localIndex(local[f*64,64],arity[f],name,nameSlots[name/2]);
    [lengthSlot,i] if (lengthSlot[i]<0) { [issue,at,name] issue(at,"unknown-value",name); }
    [spec,f,lengthSlot,i] var p = spec[f]*8+lengthSlot[i];
    [parameterRow,extent,p] if (extent[parameterRow(p)]) { [issue,at,name] issue(at,"array-length",name); }
    [lower,p,upper] if (lower[p]<0 || upper[p]<1 || upper[p]>1024) { [issue,at,name] issue(at,"array-size",name); }
    [paramUnit,p,indexUnit,i] if (paramUnit[p] && paramUnit[p]!=indexUnit[i]) { [issue,at,name] issue(at,"index-unit",name); }
    [extent,i,upper,p] extent[i] = upper[p];
    [] return 0;
}
unverified proc readCell(e,frame,first,last) uses [op,spanText,max,textRank,textEndpoint,narrow,joinSize,joinedPart,joinedSide,spanOrdered,relativeSpan,acrossJoin,identity,rejoinParts,add,chargeSteps,steps,error,sameTermOperand,child,extent,symbolic,checked,refine,copyVal,textBytes,interval,arithmeticTerm,inRange,compareValues,formRow,formKind,knownOrder,formA,formB,issue,val,strings,len,byte,resolveRead,shiftIndex,slot,collecting,axes,entryAxis,axisRow,axisSource,axisKey,readCount,lo,hi,proveWindow,target,env,viewOwner,viewOffset,storedCell,lastStore,loc] {
    // A pair of adjacent span forms supplies the already checked outer
    // endpoints. Reuse the ordinary span checks and its canonical result.
    [first,extent,target,e] if (first || !extent[target[e]]) {
        [loc,e] var at = loc[e];
        [first,formA,formB,symbolic,child,e,frame] var pos =
            first ? formA[formB[first]] : symbolic(child[e*8],frame,0);
        [first,formA,env,frame,slot,e] var owner = first ? formA[first] : env[frame+slot[e]];
        [checked,refine,copyVal,owner,at] var text = checked(refine(copyVal(owner,0),at),at);
        [interval,textBytes,lo,text,hi] var width = interval(textBytes(lo[text]),textBytes(hi[text]),0);
        [checked,arithmeticTerm,width,text,at] width = checked(arithmeticTerm(width,"#",text,text),at);
        [last,op,e] if (last || op[e]=="span") {
            [last,formB,symbolic,child,e,frame] var end =
                last ? formB[formB[last]] : symbolic(child[e*8+1],frame,0);
            [] var joinCut = 0;
            // Keep the absolute bounds of one checked part of the join.
            // A hint can only guide descent. Return an operand only after
            // matching both of its endpoints, including in nested joins.
            [formRow,text] var source = formRow[text];
            [] var baseRow = 0;
            [width] var limitRow = width;
            [source,formKind] while (source && formKind[source]=="join") {
                [chargeSteps,steps] var charged = chargeSteps(steps,1);
                [charged] if (!charged) { [error] error("proof-budget"); }
                [formA,source] var front = formA[source];
                [checked,arithmeticTerm,interval,textBytes,lo,front,hi,at] var cutRow =
                    checked(arithmeticTerm(interval(textBytes(lo[front]),textBytes(hi[front]),0),"#",front,front),at);
                [joinCut] if (!joinCut) { [cutRow] joinCut = cutRow; }
                [baseRow] if (baseRow) {
                    [checked,arithmeticTerm,add,baseRow,cutRow,at] cutRow =
                        checked(arithmeticTerm(add(baseRow,cutRow,1,at),"+",baseRow,cutRow),at);
                }
                [joinedPart,baseRow,sameTermOperand,pos,lo,hi,end,cutRow,limitRow,joinedSide,knownOrder] var route =
                    joinedPart(baseRow ? sameTermOperand(pos,baseRow,0) : !lo[pos] && !hi[pos],sameTermOperand(end,cutRow,0),
                        sameTermOperand(pos,cutRow,0),sameTermOperand(end,limitRow,0),joinedSide(knownOrder(pos,cutRow,0)));
                [route,front,formB,source] var partRow = route<0 ? front : formB[source];
                [route] if (route== -1 || route==1) {
                    [checked,refine,copyVal,partRow,at] return checked(refine(copyVal(partRow,0),at),at);
                }
                [route] if (route<0) { [cutRow] limitRow = cutRow; }
                else { [cutRow] baseRow = cutRow; }
                [route,formRow,partRow] source = route ? formRow[partRow] : 0;
            }
            // A direct child also gives a second coordinate system for
            // partial ranges. Only cancel the actual length of the left
            // operand. Both translated endpoints must belong to the right.
            [text] var whole = text;
            [pos] var outerPos = pos;
            [end] var outerEnd = end;
            [joinCut] if (joinCut) {
                [spanOrdered,hi,end,lo,joinCut,knownOrder] if (spanOrdered(hi[end],lo[joinCut],knownOrder(end,joinCut,0))) {
                    [formA,formRow,whole] text = formA[formRow[whole]];
                    [joinCut] width = joinCut;
                } else {
                    [sameTermOperand,pos,joinCut,interval,rejoinParts,at] var beginAt =
                        sameTermOperand(pos,joinCut,0) ? interval(0,0,2) : rejoinParts("-",pos,joinCut,at,0);
                    [beginAt] if (beginAt) {
                        [formB,formRow,whole] var tailRow = formB[formRow[whole]];
                        [checked,arithmeticTerm,interval,textBytes,lo,tailRow,hi,at] var tailSize =
                            checked(arithmeticTerm(interval(textBytes(lo[tailRow]),textBytes(hi[tailRow]),0),"#",tailRow,tailRow),at);
                        [sameTermOperand,end,width,tailSize,rejoinParts,joinCut,at] var endAt =
                            sameTermOperand(end,width,0) ? tailSize : rejoinParts("-",end,joinCut,at,0);
                        [endAt,relativeSpan,lo,beginAt,hi,spanOrdered,knownOrder,tailSize] if (endAt &&
                            relativeSpan(lo[beginAt],hi[endAt],
                                spanOrdered(hi[beginAt],lo[endAt],knownOrder(beginAt,endAt,0)),
                                spanOrdered(hi[endAt],lo[tailSize],knownOrder(endAt,tailSize,0)))) {
                            [tailRow] text = tailRow;
                            [tailSize] width = tailSize;
                            [beginAt] pos = beginAt;
                            [endAt] end = endAt;
                        }
                    }
                }
            }
            [inRange,pos,end] if (!inRange(pos,0,4096) || !inRange(end,0,4096)) {
                [issue,at,val,e] issue(at,"slice-range",val[e]);
            }
            [knownOrder,pos,end] var sequence = knownOrder(pos,end,0);
            [sequence,joinCut,text,whole] if (sequence==3 && joinCut && text==whole) {
                [acrossJoin,sequence,knownOrder,pos,joinCut,end,sameTermOperand,width] sequence =
                    acrossJoin(sequence,knownOrder(pos,joinCut,0),knownOrder(end,joinCut,0),sameTermOperand(end,width,0));
            }
            [checked,arithmeticTerm,add,end,pos,at] var sizeInBytes =
                checked(arithmeticTerm(add(end,pos,-1,at),"-",end,pos),at);
            [sequence,lo,sizeInBytes,knownOrder,end,width,hi,add,at] if (
                sequence>0 && lo[sizeInBytes]<0 ||
                knownOrder(end,width,0)>0 && hi[add(end,width,-1,at)]>0) {
                [issue,at,val,e] issue(at,"slice-range",val[e]);
            }
            [narrow,lo,sizeInBytes,hi,width,sequence] narrow(lo[sizeInBytes,1],hi[sizeInBytes,1],sequence== -1,hi[width]);
            [checked,sizeInBytes,at] checked(sizeInBytes,at);
            // Bounds are proved before empty and full spans simplify.
            [hi,sizeInBytes,sequence] if (sequence==0 || !hi[sizeInBytes]) { [interval] return interval(0,0,2); }
            [hi,pos,knownOrder,end,width] if (!hi[pos] && knownOrder(end,width,0)==0) { [text] return text; }
            [lo,text,hi,pos,end] if (lo[text]>0 && lo[text]==hi[text] && lo[pos]==hi[pos] && lo[end]==hi[end]) {
                [lo,text] var sourceId = (lo[text]-1)%131072+1;
                [sourceId,strings,len,textBytes,lo,text] if (sourceId<=strings[1] && len(sourceId)==textBytes(lo[text])) {
                    [spanText,sourceId,lo,pos,end] var literal = spanText(sourceId,lo[pos],lo[end]);
                    [strings,max,literal] strings[1] = max(strings[1],literal);
                    [interval,textRank,len,literal] return interval(textRank(len(literal),literal),0,2);
                }
            }
            // Pair the ordered endpoints independently of their difference.
            // There are 4097 possible positions, including one-past-end.
            [arithmeticTerm,interval,pos,end] var ends = arithmeticTerm(interval(0,16785408,0),"ends",pos,end);
            [interval,textEndpoint,lo,sizeInBytes,hi] var resultRow =
                interval(textEndpoint(lo[sizeInBytes],0),textEndpoint(hi[sizeInBytes],1),0);
            [joinSize,resultRow,sizeInBytes] joinSize[resultRow] = sizeInBytes;
            [checked,arithmeticTerm,resultRow,text,ends,at] var piece = checked(arithmeticTerm(resultRow,"span",text,ends),at);
            [whole,text] if (whole!=text) {
                // Preserve the identity of the local slice and the original
                // span form, so adjacent ranges can still reassemble.
                [arithmeticTerm,interval,outerPos,outerEnd] var outerPair =
                    arithmeticTerm(interval(0,16785408,0),"ends",outerPos,outerEnd);
                [copyVal,piece] var outerRow = copyVal(piece,0);
                [joinSize,outerRow,sizeInBytes] joinSize[outerRow] = sizeInBytes;
                [checked,arithmeticTerm,outerRow,whole,outerPair,at] return checked(arithmeticTerm(outerRow,"span",whole,outerPair),at);
            }
            [piece] return piece;
        }
        // A length used as an index may still have upper bound 4096.
        // The strict comparison below excludes the one-past endpoint.
        [inRange,pos] var safe = inRange(pos,0,4096);
        [safe] if (safe) {
            [hi,pos,lo,width,compareValues,at] safe = hi[pos]<lo[width] || compareValues(pos,width,1,at,0,0);
            [formRow,pos] var root = formRow[pos];
            [safe,formKind,root,lo,formB] if (!safe && formKind[root]=="-" && lo[formB[root]]>0) {
                [knownOrder,formA,root,width] safe = knownOrder(formA[root],width,0)<=0;
            }
            [safe] if (!safe) { [sameTermOperand,pos,width] safe = sameTermOperand(pos,width,1); }
        }
        [safe] if (!safe) { [issue,at,val,e] issue(at,"index-range",val[e]); }
        // A projected span retains its absolute form for reconstruction.
        // Resolve bytes using its equivalent, component-relative identity.
        [formKind,formRow,text,identity] if (formKind[formRow[text]]=="span" && formKind[identity[text]]=="span") {
            [identity,text] text = identity[text];
        }
        // Walk a single proved path to a component. A position with
        // unknown side still denotes a valid byte of the entire string.
        [formKind,formRow,text] while (formKind[formRow[text]]=="join" || formKind[formRow[text]]=="span") {
            [chargeSteps,steps] var charged = chargeSteps(steps,1);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [formKind,formRow,text] if (formKind[formRow[text]]=="span") {
                [formA,formB,formRow,text] var start = formA[formB[formRow[text]]];
                [checked,arithmeticTerm,add,start,pos,at] pos =
                    checked(arithmeticTerm(add(start,pos,1,at),"+",start,pos),at);
                [formA,formRow,text] text = formA[formRow[text]];
            } else {
                [formA,formRow,text] var left = formA[formRow[text]];
                [checked,arithmeticTerm,interval,textBytes,lo,left,hi,at] var splitAt =
                    checked(arithmeticTerm(interval(textBytes(lo[left]),textBytes(hi[left]),0),"#",left,left),at);
                [joinedSide,knownOrder,pos,splitAt] var way = joinedSide(knownOrder(pos,splitAt,0));
                [way] if (!way) {
                    [checked,arithmeticTerm,interval,text,pos,at] return checked(arithmeticTerm(interval(1,255,0),"byte",text,pos),at);
                }
                [way] if (way<0) { [left] text = left; }
                else {
                    [formB,formRow,text] text = formB[formRow[text]];
                    [checked,arithmeticTerm,add,pos,splitAt,at] pos =
                        checked(arithmeticTerm(add(pos,splitAt,-1,at),"-",pos,splitAt),at);
                }
            }
        }
        [lo,text,hi,pos] if (lo[text]>0 && lo[text]==hi[text] && lo[pos]==hi[pos]) {
            [lo,text] var handle = (lo[text]-1)%131072+1;
            [handle,strings,len,textBytes,lo,text,pos] if (handle<=strings[1] && len(handle)==textBytes(lo[text]) && lo[pos]>=0 && lo[pos]<len(handle)) {
                [interval,byte,handle,lo,pos] return interval(byte(handle,lo[pos]),0,2);
            }
        }
        [checked,arithmeticTerm,interval,text,pos,at] return checked(arithmeticTerm(interval(1,255,0),"byte",text,pos),at);
    }
    [proveWindow,e,frame] var x = proveWindow(e,frame);
    [target,e] var d = target[e];
    [frame] if (frame) {
        [env,frame,slot,e] var binding = env[frame+slot[e]];
        [viewOwner,binding] d = viewOwner(binding);
        [shiftIndex,viewOffset,binding,x,loc,e] x = shiftIndex(viewOffset(binding),x,loc[e]);
    }
    [axes] var axis = axes[0];
    [readCount] var prior = readCount[0];
    [storedCell,d,x,lastStore,loc,e] var v = storedCell(d,x,lastStore[d],loc[e],0);
    [collecting,axis,prior,readCount,lo,v,hi] if (collecting[0] && axis<16 && prior<readCount[0] && lo[v]!=hi[v]) {
        [entryAxis,axisRow,axisSource,axisKey,axis,v,e,x] var nextAxis = entryAxis(axisRow,axisSource,axisKey,axis,v,e,x);
        [axes,nextAxis] axes[0] = nextAxis;
    }
    [resolveRead,v,loc,e] return resolveRead(v,loc[e],1);
}
// Compare against the original store chain. Each subsequent backlink
// must predate the read we just replayed. Slot zero has no predecessor.
// Value reads keep proven bounds. Comparisons and uniqueness use the
// resolved source directly, including when no path facts are present.
unverified proc resolveRead(v,at,retain) uses [readCount,facts,readSlot,formA,identity,liveHistory,readHead,storedCell,readOwner,readIndex,copyRead,lo,hi,copyVal,narrow,checked] {
    [v] var source = v;
    [readCount,retain,facts,readSlot,formA,identity,v] var j = readCount[0] && (!retain || facts[0]) ?
        readSlot(formA[identity[v]],readCount[0]) : -1;
    [j,liveHistory,readHead] while (j>=0 && liveHistory(readHead[j])) {
        [storedCell,readOwner,j,readIndex,readHead,at,source] source =
            storedCell(readOwner[j],readIndex[j],readHead[j],at,source);
        [readSlot,formA,identity,source,j] j = readSlot(formA[identity[source]],j);
    }
    [retain,source,v,copyRead,identity,lo,hi] if (retain && source!=v &&
        copyRead(identity[v],identity[source],lo[v],hi[v],lo[source],hi[source])) {
        [copyVal,source] source = copyVal(source,0);
        [narrow,lo,source,hi,v] narrow(lo[source,1],hi[source,1],lo[v],hi[v]);
    }
    [retain,source,identity,v,checked,at] return !retain ? source :
        identity[source]==identity[v] ? v : checked(source,at);
}
// Each region records a possible loop write, independently of the
// actual store executed when proving a step. The table belongs to one
// proof path. An unbounded base or full table hides the entire array under
// a distinct version for this loop. Never recycle a live row.
// Cursors for region records, ordinary stores and whole-array masks.
buffer regionCount[3];
buffer regionHistory[8192];
buffer loopKind[16384];

unverified proc storedCell(d,x,i,at,fallback) uses [liveHistory,regionHistory,stores,historyFirst,historySecond,historyPrevious,outsideRegion,lo,hi,matchCell,snapshotCell,checked,refine,copyVal,interval,chargeSteps,steps,error] {
    // Never cross an unresolved write. Recheck an old index against
    // the saved version only, even if the array was later overwritten.
    [fallback] var revisit = fallback!=0;
    [liveHistory,i] while (liveHistory(i)) {
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
        [i,regionHistory,stores] var entry = i<0 ? regionHistory[-1-i] : stores[i];
        [historyFirst,entry] var first = historyFirst(entry);
        [historySecond,entry] var second = historySecond(entry);
        [] var match = -1;
        [i] if (i<0) {
            [revisit] if (revisit) {
                [checked,refine,copyVal,x,at] x = checked(refine(copyVal(x,0),at),at);
                [] revisit = 0;
            }
            [outsideRegion,lo,x,hi,first,second] if (outsideRegion(lo[x],hi[x],first,second)) { [] match = 0; }
        } else { [matchCell,x,first,at] match = matchCell(x,first,at); }
        [match] if (match==1) { [checked,refine,copyVal,second,at] return checked(refine(copyVal(second,0),at),at); }
        [match] if (match<0) { [fallback,snapshotCell,d,x,i,at] return fallback ? fallback : snapshotCell(d,x,i,at); }
        [historyPrevious,entry] i = historyPrevious(entry);
    }
    [i,d] if (!i && d<16384) { [interval] return interval(0,0,2); }
    [snapshotCell,d,x,i,at] return snapshotCell(d,x,i,at);
}

// A local declaration can survive several iterations. Its declared
// bounds, unlike the current value, apply on every visit. Parameters
// use their immutable input range (including the current split).
unverified proc havocBlock(i,n,site) uses [parameterRow,rhs,op,spec,target,updateSize,updateParam,varSlot,updateIndex,writeBound,lower,upper,val,maskWrite,traceOperand,count,child,extent,lhs,havocTag,epoch,interval,varLo,varHi,env,yes,no,havocBlock,after,slot,low,high,projectWrite,lastStore,regionHistory,regionCount] {
    [i] while (i) {
        [rhs,i] var e = rhs[i];
        [op,e,spec,target] var s = op[e]=="call" ? spec[target[e]] : 0;
        // -1 is the direct assignment. Nonnegative entries are the
        // callee's declared writes, in their own parameter coordinates.
        [] var k = -1;
        [k,updateSize,s] while (k<updateSize[s]) {
            // Update rows start at 16. Row zero denotes a direct write.
            [s,k] var u = k<0 ? 0 : s*16+k;
            [updateParam,u] var p = updateParam[u];
            [u,traceOperand,child,e,p,s,count,lhs,i] var ref = u ?
                traceOperand(child[e*8,8],e,p-s*8,count[e]) : lhs[i];
            [u,extent,parameterRow,p] var width = u ? extent[parameterRow(p)] : 1;
            [updateIndex,u] var idx = updateIndex[u];
            [ref,target] var d = ref ? target[ref] : 0;
            [d,varSlot,n] if (d && d<16384 && varSlot[d]<n) {
                [extent,d] if (extent[d]) {
                    // First project a forwarded index as a single cell,
                    // then translate that region by every possible base.
                    // Only a scalar parameter may use the current split.
                    [u] var offset = u!=0;
                    [] var span = 0;
                    [offset] while (offset>=0) {
                        // Only a plain index parameter has a declaration to intersect.
                        // Save its callee slot before looking up the caller expression.
                        [offset,op,idx,slot] var argIndex = offset && op[idx]=="id" ? slot[idx] : -1;
                        [argIndex,s] var formal = argIndex>=0 ? s*8+argIndex : 0;
                        [formal,traceOperand,child,e,argIndex,count,offset,idx,op,ref] var key = formal ?
                            traceOperand(child[e*8,8],e,argIndex,count[e]) : offset ? idx : op[ref]=="id" ? 0 : child[ref*8];
                        // A whole view starts at zero. Compound expressions have no direct range.
                        [op,key,target] var src = op[key]=="id" ? target[key] : -1;
                        [src,key,op] var known = src>=0 || !key || op[key]=="num";
                        [key,val] var value = !key ? 0 : val[key];
                        [projectWrite,writeBound,src,value,varLo,low,slot,key,lower,formal,known,varHi,high,upper,offset,width,span] span = projectWrite(
                            writeBound(src<0 ? value : src ? varLo[src] : low[slot[key]],lower[formal],known,formal!=0,0),
                            writeBound(src<0 ? value : src ? varHi[src] : high[slot[key]],upper[formal],known,formal!=0,1),
                            offset ? 1 : width,span/32768,span%32768);
                        [offset] offset = offset-1;
                    }
                    [maskWrite,lastStore,d,regionHistory,regionCount,site,span] maskWrite(
                        lastStore[d,1],regionHistory[regionCount[0],1],regionCount[0,1],site,span);
                } else {
                    [havocTag,d,epoch] if (havocTag[d]!=epoch[0]) {
                        [havocTag,d,epoch] havocTag[d] = epoch[0];
                        [env,varSlot,d,interval,varLo,varHi] env[varSlot[d]] = interval(varLo[d],varHi[d],1);
                    }
                }
            }
            [k] k = k+1;
        }
        [yes,i] if (yes[i]) { [havocBlock,yes,i,n,site] havocBlock(yes[i],n,site); }
        [no,i] if (no[i]) { [havocBlock,no,i,n,site] havocBlock(no[i],n,site); }
        [after,i] i = after[i];
    }
    [] return 0;
}
// A direct statement supplies i,v. A forwarded write also supplies the
// call, owner, translated index and binding from the caller's frame.
unverified proc checkStore(i,v,e,d,x,binding) uses [writeBorrow,issue,loc,lhs,target,inRange,varLo,varHi,stLine,parameter,variable,extent,env,varSlot,lastStore,proveWindow,recordWrite,remainingWrites,stores,nextIndex,regionCount,spec,currentFn,error] {
    [e] if (e) {
        [writeBorrow,i,d,x,binding] if (!writeBorrow(i,d,x,binding)) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
    } else {
        [lhs,i] var l = lhs[i];
        [l,target,i] d = l ? target[l] : i;
        [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) {
            [issue,stLine,i,d,parameter,variable] issue(stLine[i],d>=16384?"update-value":"local-range",d>=16384?parameter[d-16384]:variable[d]);
        }
        [extent,d] if (!extent[d]) { [env,varSlot,d,v] env[varSlot[d]] = v; }
        else {
            [l] if (!l) { [lastStore,d] lastStore[d] = 0; }
            else { [proveWindow,l] x = proveWindow(l,0); }
        }
    }
    [x] if (x) {
        // nextIndex selects the unused row zero when the table is full.
        [recordWrite,remainingWrites,lastStore,d,stores,nextIndex,regionCount,spec,currentFn,x,v] var ok = recordWrite(
            remainingWrites,lastStore[d,1],stores[nextIndex(regionCount[1],32768),1],regionCount[1,1],spec[currentFn[0]],d,x,v);
        [ok] if (ok<0) { [error] error("proof-budget"); }
        [ok] if (!ok) { [issue,stLine,i,parameter,d] issue(stLine[i],"update-multiple",parameter[d-16384]); }
    }
    [] return 0;
}
// A simple scalar comparison can rule out the first iteration without
// splitting the path. More complex guards use the ordinary induction
// proof. A body which always returns has no induction obligation.
unverified proc emptyLoop(e) uses [op,child,symbolic,comparisonCode,byte,orderSign,lo,hi,decideRelation,knownOrder,orderAnswer] {
    [op,e] var k = op[e];
    [k] if (k!=">" && k!="<" && k!="==" && k!="!=" && k!="<=" && k!=">=") { [] return 0; }
    [child,e] var left = child[e*8];
    [child,e] var right = child[e*8+1];
    [op,left,right] if ((op[left]!="num" && op[left]!="id") || (op[right]!="num" && op[right]!="id")) { [] return 0; }
    [symbolic,left] var a = symbolic(left,0,0);
    [symbolic,right] var b = symbolic(right,0,0);
    [comparisonCode,byte,k] var code = comparisonCode(byte(k,0),byte(k,1));
    [decideRelation,code,orderSign,lo,a,hi,b] var truth = decideRelation(code,orderSign(lo[a],hi[b]),orderSign(hi[a],lo[b]));
    [truth] if (truth!=2) { [truth] return !truth; }
    [knownOrder,a,b] var side = knownOrder(a,b,0);
    [side,orderAnswer,code] return orderAnswer(code,side)==0;
}
// A positive row is a function return. Zero falls through, -1 closes an
// induction obligation, with no path from that step directly to the tail.
unverified proc proveLoop(i) uses [loopTurn,storeRow,regionCount,error,emptyLoop,loopKind,lo,symbolic,invExpr,issue,stLine,epoch,havocBlock,yes,scopeAt,corner,rhs,rankExpr,proveBlock,compareValues] {
    [stLine,i] var at = stLine[i];
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","entry"); }
    [loopKind,i] var mode = loopKind[i];
    [mode] if (!mode) {
        [emptyLoop,rhs,i] if (emptyLoop(rhs[i])) { [] return 0; }
        // A nested induction can be reached again from a repeated outer
        // body. A whole-array mask must then have a different identity.
        [storeRow,regionCount] var stamp = storeRow(regionCount[2,1],8191);
        [stamp] if (!stamp) { [error] error("proof-budget"); }
        [epoch] epoch[0] = epoch[0]+1;
        [havocBlock,yes,i,scopeAt,stamp] havocBlock(yes[i],scopeAt[i],stamp);
        [corner] corner[0] = 0;
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [] return -1; }
    }
    [] var completed = 0;
    [completed] while (completed<=16) {
        [loopTurn,mode,completed,lo,symbolic,rhs,i] var turn = loopTurn(mode,completed,lo[symbolic(rhs[i],0,0)]);
        [turn] if (!turn) { [] return 0; }
        [turn] if (turn<0) { [issue,at] issue(at,"update-loop","more than 16 iterations"); }
        [symbolic,rankExpr,i] var before = symbolic(rankExpr[i],0,0);
        [lo,before] if (lo[before]<0) { [issue,at] issue(at,"loop-decreases","negative"); }
        [proveBlock,yes,i] var out = proveBlock(yes[i]);
        [out] if (out) { [out] return out; }
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","step"); }
        [symbolic,rankExpr,i] var next = symbolic(rankExpr[i],0,0);
        [compareValues,next,before,at] if (!compareValues(next,before,1,at,0,0)) { [issue,at] issue(at,"loop-decreases","step"); }
        [turn] if (turn==1) { [] return -1; }
        [completed] completed = completed+1;
    }
    [error] return error("proof-budget");
}
unverified proc proveBlock(i) uses [issue,stLine,action,proveLoop,symbolic,rhs,proveBlock,lo,yes,no,checkStore,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="while") {
            [proveLoop,i] var loopOut = proveLoop(i);
            [loopOut] if (loopOut) { [loopOut] return loopOut; }
        } else {
            [k] if (k!="seal" && k!="release") {
                [symbolic,rhs,i] var v = symbolic(rhs[i],0,0);
                [k] if (k=="return") { [v] return v; }
                [k,lo,v] if (k=="assert" && !lo[v]) { [issue,stLine,i] issue(stLine[i],"assertion","proof required"); }
                [k] if (k=="if") {
                    [proveBlock,lo,v,yes,i,no] var out = proveBlock(lo[v] ? yes[i] : no[i]);
                    [out] if (out) { [out] return out; }
                }
                [k] if (k=="var" || k=="set") { [checkStore,i,v] checkStore(i,v,0,0,0,0); }
            }
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

// State 1 permits reads and writes, 2 permits reads, 3 is released.
// Branches must agree on every outer resource on paths that rejoin.
// For loops the fall-through state also represents the zero-trip path.
buffer accessState[64];
buffer entryState[3136];
buffer leftState[3136];
unverified proc transition(f,i,n) uses [local,nameSlots,changeAccess,rhs,stLine,op,issue,val,slot,localIndex,target,declSlot,extent,requireEdge,deps,action,accessState] {
    [rhs,i] var e = rhs[i];
    [stLine,i] var at = stLine[i];
    [op,e] if (op[e]!="id") { [issue,at] issue(at,"resource","array name required"); }
    [val,e] var name = val[e];
    [localIndex,local,f,n,name,nameSlots] var j = localIndex(local[f*64,64],n,name,nameSlots[name/2]);
    [j] if (j<0) { [issue,at,name] issue(at,"unknown-value",name); }
    [slot,e,j] slot[e] = j;
    [target,e,declSlot,j] target[e] = declSlot[j];
    [extent,target,e] if (target[e]>=16384 || !extent[target[e]]) { [issue,at,name] issue(at,"resource",name); }
    [requireEdge,deps,i,name,at] requireEdge(deps[i],name,at,1,0);
    [action,i] var sealOnly = action[i]=="seal";
    [changeAccess,accessState,j,sealOnly] var next = changeAccess(accessState[j],sealOnly);
    [next] if (!next) { [issue,at,name,accessState,j] issue(at,accessState[j]==3 ? "released" : "read-only",name); }
    [accessState,j,next] accessState[j] = next;
    [] return 0;
}
unverified proc bindBranches(f,i,n,depth,used,resume) uses [loopKind,loanCount,loopPlan,mergeAccess,arity,entryState,accessState,bindFlow,yes,leftState,no,issue,stLine,local] {
    [depth] var base = depth*64;
    [arity,f] var j = arity[f];
    [j,n] while (j<n) {
        [entryState,base,j,accessState] entryState[base+j] = accessState[j];
        [j] j = j+1;
    }
    [loanCount] var prior = loanCount[0];
    [bindFlow,f,yes,i,n,depth,used,resume] var left = bindFlow(f,yes[i],n,depth+1,used,resume);
    [loopPlan,loopKind,i,prior,loanCount,left] loopKind[i] = loopPlan(prior,loanCount[0],left);
    [arity,f] j = arity[f];
    [j,n] while (j<n) {
        [leftState,base,j,accessState] leftState[base+j] = accessState[j];
        [accessState,j,entryState,base] accessState[j] = entryState[base+j];
        [j] j = j+1;
    }
    [bindFlow,f,no,i,n,depth,used,resume] var right = bindFlow(f,no[i],n,depth+1,used,resume);
    [arity,f] j = arity[f];
    [j,n] while (j<n) {
        [mergeAccess,leftState,base,j,accessState,left,right] var out = mergeAccess(leftState[base+j],accessState[j],left,right);
        [out] if (out<0) {
            [issue,stLine,i,local,f,j] issue(stLine[i],"state-merge",local[f*64+j]);
        }
        [accessState,j,out] accessState[j] = out;
        [j] j = j+1;
    }
    [left,right] return left && right;
}

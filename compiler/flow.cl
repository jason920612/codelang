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

buffer invLine[16384];
buffer rankLine[16384];
unverified proc showRange(i,json) uses [formalPosition,typed,varUnit,rangeHead,rangeTail,put,indexUnit,extent,lengthName,showNumber,varLo,varHi,showUnit] {
    [formalPosition,i] var p = formalPosition(i);
    [p,typed,i] if (!p && !typed[i]) { [] return 0; }
    [varUnit,i] var u = varUnit[i];
    [u] if (u=="$string") { [put,json,p] return put(json ? (p ? "\"string\"]]" : "[0,\"string\"],") : ": string"); }
    [put,rangeHead,extent,i,indexUnit,lengthName,json,p]
        stream put(rangeHead("0123456789",extent[i],indexUnit[i],lengthName[i],json,p!=0));
    [put,showNumber,varLo,i,json] stream put(showNumber(varLo[i],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
    [put,json] put(json ? "," : "..");
    [put,showNumber,varHi,i,json] stream put(showNumber(varHi[i],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
    [put,showUnit,u,json] stream put(showUnit(u,json));
    [json] if (json) {
        [put,rangeTail,extent,i,indexUnit,u,p] stream put(rangeTail("0123456789",extent[i],indexUnit[i],u==0,p!=0));
    }
    [] return 0;
}
// Negative links skip proof annotations. A live statement's link is its
// fall-through continuation, including exits from nested blocks.
buffer statementAfter[16384];
unverified proc bindFlow(f,i,n,depth,used,tail) uses [prepareLocal,orderedUse,planFlow,statementAfter,executable,local,nameSlots,varLine,requireWrite,loanCount,updateCount,loc,writeRoot,wide,spec,typed,varLo,varHi,lengthName,resolveExtent,lengthSlot,localIndex,arity,lower,upper,paramUnit,indexUnit,placeLocal,localInitializer,accessState,transition,bindingFault,bindBranches,beginBinding,localGate,issue,stLine,fnName,action,flowScope,lhs,op,slot,val,target,declSlot,extent,bindName,deps,rhs,has,variable,fnIndex,addLocal,varSlot,memOffset,cellsUsed,scopeAt,invExpr,invDeps,rankExpr,rankDeps,after] {
    [] var exits = 0;
    [f] var start = f*64;
    [i] while (i) {
        [stLine,i] var at = stLine[i];
        [deps,i] var list = deps[i];
        [exits] if (exits) { [issue,at,fnName,f] issue(at,"dead-node",fnName[f]); }
        [action,i] var k = action[i];
        [k] if (k=="do") { [issue,at] issue(at,"unused-result","call"); }
        [beginBinding,orderedUse,f,flowScope,n,k,scopeAt,i] var transfer = beginBinding(orderedUse[f,1],flowScope,n,k,scopeAt[i,1]);
        // A named extent is bound only in the immutable parameter prefix.
        // Resolve it before deciding whether an initializer is scalar.
        [lengthName,i] var key = lengthName[i];
        [key] if (key) {
            [has,list,key,at] has(list,key,at,1,0);
            [spec,f] var base = spec[f]*8;
            [resolveExtent,extent,i,lengthSlot,localIndex,local,start,arity,f,key,nameSlots,declSlot,lower,base,upper,paramUnit,indexUnit] var status =
                resolveExtent(extent[i,1],lengthSlot[i,1],localIndex(local[start,64],arity[f],key,nameSlots[key/2]),
                    declSlot[0,8],lower[base,8],upper[base,8],paramUnit[base,8],indexUnit[i]);
            [status] if (status!="") {
                [issue,at,status,key] issue(at,status,key);
            }
        }
        [extent,i] var width = extent[i];
        [rhs,i] var value = rhs[i];
        [lhs,i,transfer,value] var l = transfer ? value : lhs[i];
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [val,l] var subject = val[l];
                [transition,slot,l,target,accessState,declSlot,localIndex,local,start,n,subject,nameSlots,transfer,k] var fault =
                    transition(slot[l,1],target[l,1],accessState,declSlot,
                        localIndex(local[start,64],n,subject,nameSlots[subject/2]),transfer,k=="seal");
                // Missing dependencies precede released and read-only errors.
                [transfer,target,l] if (transfer && target[l]) { [has,list,subject,at] has(list,subject,at,1,0); }
                [fault] if (fault) { [issue,at,bindingFault,fault,subject] issue(at,bindingFault(fault),subject); }
            } else {
                [transfer] if (transfer) { [issue,at] issue(at,"resource","array name required"); }
                [bindName,l,f,list] bindName(l,f,-1-list,0);
                [extent,target,l] var d = extent[target[l]] ? target[l] : 0;
                [requireWrite,loanCount,d,updateCount,accessState,slot,l] var allowed = requireWrite(
                    loanCount,d,d>=16384 ? updateCount[d-16384] : 0,accessState[slot[l]]);
                [allowed] if (!allowed) {
                    [issue,loc,l,val,d,at] issue(d ? loc[l] : at,d ? "read-only" : "immutable",val[l]);
                }
            }
        }
        // Only a declaration has a name in this column. Materialize its
        // default element range before comparing a moved owner's type.
        // Publish the name only after all initializer edges were checked.
        [variable,i] var name = variable[i];
        [] var invalid = "";
        [name] if (name) {
            [prepareLocal,typed,i,varLo,varHi,wide,spec,f,name,fnIndex,varSlot,n] invalid = prepareLocal(
                typed[i,1],varLo[i,1],varHi[i,1],wide[spec[f]],name=="result" || fnIndex[name],varSlot[i,1],n);
        }
        [localGate,writeRoot,i,k,width,l,op] var branch = localGate(writeRoot,i,k,width,op[l]);
        [transfer] if (!transfer) {
            [bindName,value,i,f,list,branch,k,width] if (bindName(value,f,-1-list,width== -1048577 ? i : 0)!=(branch || k=="assert")) { [issue,at,k] issue(at,"type",k); }
            [writeRoot] writeRoot[0] = 0;
        }
        [has,list,at] has(list,0,at,0,0);
        [name] if (name) {
            [invalid] if (invalid!="") {
                [issue,invalid,at,varLine,i,name] issue(invalid=="range" ? at : varLine[i],invalid,invalid=="range" ? "i32" : name);
            }
            [addLocal,local,start,n,name,nameSlots] n = addLocal(local[start,64],n,name,nameSlots[name/2,1]);
            [n,width,op,value,val,localInitializer] if (!localInitializer(n,width,op[value],val[value])) {
                [issue,n,at,varLine,i,name] issue(n ? at : varLine[i],n ? "zero-initializer" : "duplicate",name);
            }
            // Only a move consumes an existing slot. Its allocation keeps the
            // original declaration for snapshots, length and write history.
            [placeLocal,declSlot,accessState,memOffset,i,cellsUsed,f,n,width,slot,value,used] used = placeLocal(
                declSlot,accessState,memOffset[i,1],cellsUsed[f,1],n,width,width== -1048577 ? slot[value] : i,used);
            [used] if (used<0) { [issue,at,name] issue(at,"array-size",name); }
        }
        [k] if (k=="while") {
            // Bind before checking the complete edge set. An invalid
            // type terminates at the loop header via issue().
            [has,bindName,invExpr,invDeps,i,f,at,issue] has(invDeps[i],0,
                bindName(invExpr[i],f,-1-invDeps[i],0) ? at : issue(at,"type","invariant"),0,0);
            [has,bindName,rankExpr,rankDeps,i,f,at,issue] has(rankDeps[i],0,
                bindName(rankExpr[i],f,-1-rankDeps[i],0) ? issue(at,"type","decreases") : at,0,0);
        }
        [planFlow,statementAfter,i,executable,after,tail,k] var resume = planFlow(statementAfter[i,1],i,
            executable(after[i],statementAfter[after[i]]),tail,k=="while");
        [branch,bindBranches,f,i,n,depth,used,resume,k] exits = branch ? bindBranches(f,i,n,depth,used,resume) : k=="return";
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

unverified proc readCell(e,frame,first,last) uses [op,spanText,max,literalId,textRank,textEndpoint,narrow,joinSize,joinedPart,joinedSide,spanOrdered,relativeSpan,acrossJoin,identity,rejoinParts,add,chargeSteps,steps,error,sameTermOperand,child,extent,symbolic,checked,refine,copyVal,textBytes,interval,arithmeticTerm,inRange,compareValues,formRow,formKind,knownOrder,formA,formB,issue,val,strings,len,byte,resolveRead,slot,collecting,axes,entryAxis,axisRow,axisSource,axisKey,readCount,lo,hi,proveWindow,target,env,viewOwner,viewOffset,storedCell,lastStore,loc] {
    // A pair of adjacent span forms supplies the already checked outer
    // endpoints. Reuse the ordinary span checks and its canonical result.
    [first,extent,target,e] if (first || !extent[target[e]]) {
        [loc,e] var at = loc[e];
        [first,formA,formB,symbolic,child,e,frame] var pos =
            first ? formA[formB[first]] : symbolic(child[e*8],frame,0);
        [first,formA,env,frame,slot,e] var owner = first ? formA[first] : env[frame+slot[e]];
        [checked,refine,copyVal,owner,at] var text = checked(refine(copyVal(owner,0),at),at);
        [checked,arithmeticTerm,text,at] var width = checked(arithmeticTerm(0,"#",text,text),at);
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
                [checked,arithmeticTerm,front,at] var cutRow = checked(arithmeticTerm(0,"#",front,front),at);
                [joinCut] if (!joinCut) { [cutRow] joinCut = cutRow; }
                [baseRow] if (baseRow) {
                    [checked,add,baseRow,cutRow,at] cutRow =
                        checked(add(baseRow,cutRow,0,at),at);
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
                        [checked,arithmeticTerm,tailRow,at] var tailSize = checked(arithmeticTerm(0,"#",tailRow,tailRow),at);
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
            [literalId,lo,text,hi,strings] var sourceId = literalId(lo[text],hi[text],strings[1]);
            [sourceId,lo,pos,hi,end,len,textBytes,text] if (sourceId && lo[pos]==hi[pos] && lo[end]==hi[end] &&
                len(sourceId)==textBytes(lo[text])) {
                [spanText,sourceId,lo,pos,end] var literal = spanText(sourceId,lo[pos],lo[end]);
                [strings,max,literal] strings[1] = max(strings[1],literal);
                [interval,textRank,len,literal] return interval(textRank(len(literal),literal),0,2);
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
                [checked,add,start,pos,at] pos =
                    checked(add(start,pos,0,at),at);
                [formA,formRow,text] text = formA[formRow[text]];
            } else {
                [formA,formRow,text] var left = formA[formRow[text]];
                [checked,arithmeticTerm,left,at] var splitAt = checked(arithmeticTerm(0,"#",left,left),at);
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
        [literalId,lo,text,hi,strings] var handle = literalId(lo[text],hi[text],strings[1]);
        [handle,lo,pos,hi,len,textBytes,text] if (handle && lo[pos]==hi[pos] &&
            len(handle)==textBytes(lo[text]) && lo[pos]>=0 && lo[pos]<len(handle)) {
            [interval,byte,handle,lo,pos] return interval(byte(handle,lo[pos]),0,2);
        }
        [checked,arithmeticTerm,interval,text,pos,at] return checked(arithmeticTerm(interval(1,255,0),"byte",text,pos),at);
    }
    [proveWindow,e,frame] var x = proveWindow(e,frame);
    [target,e] var d = target[e];
    [frame] if (frame) {
        [env,frame,slot,e] var binding = env[frame+slot[e]];
        [viewOwner,binding] d = viewOwner(binding);
        [add,viewOffset,binding,x,loc,e] x = add(viewOffset(binding),x,0,loc[e]);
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

unverified proc storedCell(d,x,i,at,fallback) uses [liveHistory,regionHistory,stores,historyFirst,historySecond,historyPrevious,regionParent,outsideWindow,lo,hi,matchCell,snapshotCell,checked,refine,copyVal,interval,chargeSteps,steps,error] {
    // Never cross an unresolved write. Recheck an old index against
    // the saved version only, even if the array was later overwritten.
    [fallback] var revisit = fallback;
    [liveHistory,i] while (liveHistory(i)) {
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
        [i] var masked = i<0;
        [masked,i,regionHistory,stores] var entry = masked ? regionHistory[-1-i] : stores[i];
        [] var match = 0;
        [masked] if (masked) {
            [revisit] if (revisit) {
                [checked,refine,copyVal,x,at] x = checked(refine(copyVal(x,0),at),at);
                [] revisit = 0;
            }
            [outsideWindow,lo,x,hi,entry] match = outsideWindow(lo[x],hi[x],entry)-1;
        } else {
            [matchCell,x,historyFirst,entry,at] match = matchCell(x,historyFirst(entry),at);
            [match] if (match==1) {
                [checked,refine,copyVal,historySecond,entry,at] return checked(refine(copyVal(historySecond(entry),0),at),at);
            }
        }
        [match] if (match<0) { [fallback,snapshotCell,d,x,i,at] return fallback ? fallback : snapshotCell(d,x,i,at); }
        [masked,regionParent,historyPrevious,entry] i = masked ? regionParent(entry) : historyPrevious(entry);
    }
    [i,d] if (!i && d<16384) { [interval] return interval(0,0,2); }
    [snapshotCell,d,x,i,at] return snapshotCell(d,x,i,at);
}

// A local declaration can survive several iterations. Its declared
// bounds, unlike the current value, apply on every visit. Parameters
// use their immutable input range (including the current split).
unverified proc havocBlock(i,n,site) uses [parameterRow,rhs,op,spec,target,updateSize,updateParam,varSlot,updateIndex,writeBound,lower,upper,val,maskRegion,traceOperand,count,child,extent,lhs,havocTag,epoch,interval,varLo,varHi,env,yes,no,havocBlock,after,slot,low,high,projectRegion,lastStore,regionHistory,regionCount] {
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
                        [key,val] var value = key ? val[key] : 0;
                        [projectRegion,writeBound,src,value,varLo,low,slot,key,lower,formal,known,varHi,high,upper,offset,width,span] span = projectRegion(
                            writeBound(src<0 ? value : src ? varLo[src] : low[slot[key]],lower[formal],known,formal!=0,0),
                            writeBound(src<0 ? value : src ? varHi[src] : high[slot[key]],upper[formal],known,formal!=0,1),
                            offset ? 1 : width,span/2097152,span%2097152,1048576);
                        [offset] offset = offset-1;
                    }
                    [maskRegion,lastStore,d,regionHistory,regionCount,site,span] maskRegion(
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
unverified proc checkStore(i,v,e,d,x,binding) uses [writeBorrow,issue,loc,lhs,target,inRange,varLo,varHi,stLine,parameter,variable,val,extent,env,varSlot,lastStore,proveWindow,recordWrite,remainingWrites,stores,nextIndex,regionCount,spec,currentFn,error] {
    [e] if (e) {
        [writeBorrow,i,d,x,binding] if (!writeBorrow(i,d,x,binding)) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
    } else {
        [lhs,i] var l = lhs[i];
        [l,target,i] d = l ? target[l] : i;
        [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) {
            // The allocation owns the bounds, but a write names its current owner.
            [issue,stLine,i,d,l,val,variable] issue(stLine[i],d>=16384?"update-value":"local-range",l ? val[l] : variable[i]);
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
        [ok,error,issue,stLine,i,parameter,d] return ok<0 ? error("proof-budget") : ok ? 0 : issue(stLine[i],"update-multiple",parameter[d-16384]);
    }
    [] return 0;
}
// A positive row is a function return. Zero falls through, -1 closes an
// induction obligation, with no path from that step directly to the tail.
unverified proc proveLoop(i) uses [loopTurn,storeRow,regionCount,error,loopKind,lo,symbolic,invExpr,issue,stLine,epoch,havocBlock,yes,scopeAt,corner,rhs,rankExpr,proveBlock,compareValues] {
    [stLine,i] var at = stLine[i];
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","entry"); }
    [loopKind,i] var mode = loopKind[i];
    [mode] if (!mode) {
        [symbolic,rhs,i] if (symbolic(rhs[i],0,2)) { [] return 0; }
        // A nested induction can be reached again from a repeated outer
        // body. A whole-array mask must then have a different identity.
        [storeRow,regionCount] var stamp = storeRow(regionCount[2,1],8191);
        [stamp] if (!stamp) { [error] error("proof-budget"); }
        [epoch] epoch[0] = epoch[0]+1;
        [havocBlock,yes,i,scopeAt,stamp] havocBlock(yes[i],scopeAt[i],stamp);
        [corner] corner[0] = 0;
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [] return -1; }
    }
    // Sixteen possible body entries plus the final guard at the limit.
    [] var remaining = 17;
    [remaining] while (remaining) {
        [loopTurn,mode,remaining,lo,symbolic,rhs,i] var turn = loopTurn(mode,remaining,lo[symbolic(rhs[i],0,0)]);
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
        [remaining] remaining = remaining-1;
    }
    [error] return error("proof-budget");
}
unverified proc proveBlock(i) uses [localProof,extent,issue,stLine,action,proveLoop,symbolic,rhs,proveBlock,lo,yes,no,checkStore,after] {
    [i] while (i) {
        [localProof,action,i,extent] var k = localProof(action[i],extent[i]);
        [] var out = 0;
        [k] if (k==1) { [proveLoop,i] out = proveLoop(i); }
        else {
            [k] if (k) {
                [symbolic,rhs,i] var v = symbolic(rhs[i],0,0);
                [k,lo,v] if (k==3 && !lo[v]) { [issue,stLine,i] issue(stLine[i],"assertion","proof required"); }
                [k,v,proveBlock,lo,yes,i,no] out = k==2 ? v : k==4 ? proveBlock(lo[v] ? yes[i] : no[i]) : 0;
                [k] if (k==5) { [checkStore,i,v] checkStore(i,v,0,0,0,0); }
            }
        }
        [out] if (out) { [out] return out; }
        [after,i] i = after[i];
    }
    [] return 0;
}

// State 1 permits reads and writes, 2 permits reads, 3 is released.
// Branches must agree on every outer resource on paths that rejoin.
// For loops the fall-through state also represents the zero-trip path.
buffer accessState[64];
// A branch at depth d owns one row across both recursive calls.
buffer entryState[3072];
unverified proc bindBranches(f,i,n,depth,used,resume) uses [loopKind,loanCount,loopPlan,mergeAccess,arity,entryState,accessState,bindFlow,yes,saveAccess,accessRow,no,issue,stLine,local] {
    [arity,f] var first = arity[f];
    [first] var j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],0,j,first,n);
    }
    [loanCount] var prior = loanCount[0];
    [bindFlow,f,yes,i,n,depth,used,resume] var left = bindFlow(f,yes[i],n,depth+1,used,resume);
    [loopPlan,loopKind,i,prior,loanCount,left] loopKind[i] = loopPlan(prior,loanCount[0],left);
    [first] j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],1,j,first,n);
    }
    [bindFlow,f,no,i,n,depth,used,resume] var right = bindFlow(f,no[i],n,depth+1,used,resume);
    [first] j = first;
    [j,n] while (j<n) {
        [mergeAccess,entryState,accessRow,depth,accessState,left,right,j,first,n,f] j =
            mergeAccess(entryState[accessRow(depth,j)],accessState[j,1],left,right,j,first,n,f);
        [j] if (j<0) {
            [issue,stLine,i,local,j] issue(stLine[i],"state-merge",local[-j]);
        }
    }
    [left,right] return left && right;
}

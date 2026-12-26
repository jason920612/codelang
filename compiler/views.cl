// A fixed-length view is read-only unless its intent declares an update.
// Parameter declarations use rows 16392..24583, disjoint from statement IDs.
buffer viewCells[1025];

// Every named expression checks its direct statement edge once. Calls
// additionally require the callee's intent. An array argument must name
// storage even if its contents happen to be scalar constants.
unverified proc bindName(e,f,ctx,expected) uses [op,val,loc,issue,beginExpression,wide,spec,orderedUse,strings,fnIndex,referenceScope,arity,nodeCount,flowScope,slot,retSlot,localIndex,local,nameSlots,has,nodeDeps,referenceMark,uses,intentName,count,target,referenceView,declSlot,viewFault,accessState,extent,child,lengthName,viewSlot,parameterRow,bindName,bindWriteCall,loanFault,varLo,varHi,indexUnit,operatorClass,byte,operatorType] {
    [op,e] var k = op[e];
    [val,e] var name = val[e];
    [loc,e] var at = loc[e];
    // A borrowed view is checked before entering its index. All other
    // operands are classified once, including operators and literals.
    [] var form = 1;
    [expected] if (expected) {
        [k] if (k!="id" && k!="slice") { [issue,at] issue(at,"array-argument","name required"); }
    } else {
        [k,beginExpression,name,wide,spec,f,orderedUse,strings] form = beginExpression(k,name,wide[spec[f]],orderedUse[f,1],strings[0,1],strings[1,1]);
    }
    [form] if (!form) { [] return 0; }
    [form] if (form<0) { [issue,at,form,name] issue(at,form==-1 ? "range" : "slice-context",form==-1 ? "i32" : name); }
    [] var g = 0;
    [] var d = 0;
    [form] if (form==1) {
        [k] if (k=="call") {
            [ctx,fnIndex,name,issue,at] g = ctx==0 || ctx==-1 ? issue(at,"contract",name) : fnIndex[name];
            [g] if (!g) { [issue,at,name] issue(at,"unknown-function",name); }
        } else {
            [referenceScope,ctx,arity,f,nodeCount,flowScope,expected] var n = referenceScope(ctx,arity[f],nodeCount[f],flowScope[0],!expected);
            [slot,e,ctx,name,retSlot,arity,f,nodeCount,localIndex,local,n,nameSlots] slot[e] =
                ctx==-1 && name=="result" ? retSlot(arity[f],nodeCount[f]) : localIndex(local[f*64,64],n,name,nameSlots[name/2]);
        }
        [ctx] if (ctx && ctx!=-1) {
            [has,ctx,nodeDeps,name,at,referenceMark,g,slot,e] has(ctx<0 ? -1-ctx : nodeDeps[ctx],name,at,referenceMark(ctx,g!=0,slot[e]),0);
        }
        [g] if (g) {
            [has,uses,spec,f,intentName,g,at] has(uses[spec[f]],intentName[spec[g]],at,spec[g],1);
            [count,e,arity,g] if (count[e]!=arity[g]) { [issue,at,name] issue(at,"arity",name); }
            [target,e,g] target[e] = g;
        } else {
            [slot,e] if (slot[e]<0) { [issue,at,name] issue(at,"unknown-value",name); }
            [referenceView,ctx,arity,f,slot,e,declSlot] d = referenceView(ctx,arity[f],slot[e],declSlot[slot[e]]);
            [target,e,d] target[e] = d;
            [viewFault,k,d,accessState,slot,e,extent,expected,val,child] var fault =
                viewFault(k,d,accessState[slot[e]],extent[d],extent[expected],
                          k=="slice" ? val[child[e*8+1]] : extent[d]);
            [fault] if (fault!="") { [issue,at,fault,name] issue(at,fault,name); }
            [k,op,child,e,lengthName,d] if (k=="at" && (op[child[e*8]]!="num" || lengthName[d])) { [orderedUse,f] orderedUse[f] = 1; }
        }
    }
    // All operand lists bind left to right. A slice's width was checked
    // by the parser and is not an executable operand. A call may publish
    // writes only after all of its arguments have been checked.
    [] var j = 0;
    [] var bits = 0;
    [j,count,e,k] while (j<count[e]-(k=="slice")) {
        [g,viewSlot,spec,j,extent,parameterRow] var param = g ? viewSlot(spec[g],j,extent[parameterRow(spec[g]*8+j)]) : 0;
        [bits,bindName,child,e,j,f,ctx,param] bits = bits*2+bindName(child[e*8+j],f,ctx,param);
        [bits,form] if (bits && form==1) { [issue,at,name] issue(at,"type",name); }
        [j] j = j+1;
    }
    [g] if (g) { [bindWriteCall,e,spec,g] return bindWriteCall(e,spec[g]); }
    [expected] if (expected) {
        [loanFault,varLo,varHi,indexUnit,d,expected] var invalid =
            loanFault(varLo[d],varHi[d],varLo[expected],varHi[expected],indexUnit[d],indexUnit[expected]);
        [invalid] if (invalid!="") { [issue,at,invalid,name] issue(at,invalid,name); }
    }
    [form] if (form==1) { [] return 0; }
    [k,operatorClass,byte] var family = k=="neg" ? 6 : operatorClass(byte(k,0),byte(k,1));
    [operatorType,family,j,bits] var category = operatorType(family,j,bits);
    [category,issue,at,k] return category<0 ? issue(at,"type",k) : category;
}
// A snapshot belongs to one array on one symbolic path. Head zero is
// the original input. Positive heads capture the first unresolved store.
// Negative heads name fresh, mutually independent loop-entry states.
// Count, fixed-index prefix and largest published positive version.
// Only the version bound can prove absence. Bucket 64 has no hint:
// reading slot zero is ignored and recording it leaves that slot intact.
buffer readCount[3];
buffer readHint[64];
buffer readOwner[1024];
buffer readIndex[1024];
buffer readValue[1024];
buffer readHead[1024];
// A cell is a window of width one. Whole dynamic locals must have
// exactly the promised width. In all other cases prove the relative
// start before exposing it to the caller or shifting a borrowed read.
unverified proc proveWindow(e,frame) uses [op,target,val,child,symbolic,inRange,refine,copyVal,fullWindow,sliceLimit,extent,issue,loc,lengthName,env,lengthSlot,add,interval,compareValues,orderCount,opaque,formRow,formKind,formA,formB,windowPrefix,lo,hi,windowNeed,windowRoom,arithmeticTerm,windowSource,narrow] {
    [target,e] var d = target[e];
    [op,e] if (op[e]=="id") {
        [lengthName,d] if (lengthName[d]) {
            [refine,copyVal,env,frame,lengthSlot,d,loc,e] var actual = refine(copyVal(env[frame+lengthSlot[d]],0),loc[e]);
            [fullWindow,lo,actual,hi,extent,d] if (!fullWindow(lo[actual],hi[actual],extent[d])) {
                [issue,loc,e,val] issue(loc[e],"array-length",val[e]);
            }
        }
        [] return 0;
    }
    [op,e] var slice = op[e]=="slice";
    [slice] var code = slice ? "slice-range" : "index-range";
    [slice,val,child,e] var width = slice ? val[child[e*8+1]] : 1;
    [symbolic,child,e,frame] var start = symbolic(child[e*8],frame,0);
    [sliceLimit,extent,d,width] var limit = sliceLimit(extent[d],width);
    [inRange,start,limit] var physical = inRange(start,0,limit);
    [lengthName,d] if (!lengthName[d]) {
        [physical] if (!physical) { [issue,loc,e,code,val] issue(loc[e],code,val[e]); }
        [start] return start;
    }
    [env,frame,lengthSlot,d] var n = env[frame+lengthSlot[d]];
    [physical] if (physical) {
        [width,start,add,interval,loc,e] var last = width==1 ? start : add(start,interval(width-1,0,2),1,loc[e]);
        [compareValues,last,n,loc,e] if (compareValues(last,n,1,loc[e],0,0)) { [start] return start; }
    }
    // For non-affine starts the path may instead bound n-base. Try the
    // original row, then each side of one saved sum. Never split a path.
    [orderCount,opaque,start,n,windowSource,lo,hi,extent,d,limit] if (orderCount[0] && (opaque[start] || opaque[n]) &&
        windowSource(lo[start],hi[start],lo[n],hi[n],extent[d],limit)) {
        [formRow,start] var root = formRow[start];
        [formKind,root] var tries = formKind[root]=="+" ? 3 : 1;
        [] var j = 0;
        [j,tries] while (j<tries) {
            [j,start,formA,root,formB] var base = !j ? start : j==1 ? formA[root] : formB[root];
            [j,formB,root,formA] var extra = j==1 ? formB[root] : formA[root];
            [j,windowPrefix,lo,extra,hi] var prefix = j ? windowPrefix(lo[extra],hi[extra]) : 0;
            [prefix,lo,base] if (prefix>=0 && lo[base]>=0) {
                [windowNeed,width,prefix] var needed = windowNeed(width,prefix);
                [add,n,base,loc,e] var room = add(n,base,-1,loc[e]);
                [lo,room,needed] if (lo[room]<needed) {
                    [arithmeticTerm,room,n,base] room = arithmeticTerm(room,"-",n,base);
                }
                [windowRoom,lo,room,hi,needed] if (windowRoom(lo[room],hi[room],needed)) {
                    // start + width <= n <= capacity. Record the consequence
                    // before any relative read can shift the original start.
                    [narrow,lo,start,hi,limit] narrow(lo[start,1],hi[start,1],0,limit);
                    [start] return start;
                }
            }
            [j] j = j+1;
        }
    }
    [issue,loc,e,code,val] issue(loc[e],code,val[e]);
    [] return 0;
}
// A pair excludes equality on this path. It can come directly from a
// comparison or from unequal values in one version of the same array.
buffer disjointCount[1];
buffer disjointLeft[32];
buffer disjointRight[32];

// A comparison such as i % 4 == j can establish aliasing without a
// linear difference. Consult the exact order before projecting offsets.
unverified proc matchCell(a,b,at) uses [opaque,sameTermOperand,inRange,knownOrder,identity,rootMatch,top,add,classifyOffset,lo,hi,facts,checked,refine,copyVal] {
    // Literal indices need no scan of the exclusions saved by a lookup.
    [lo,hi,a,b] if (lo[a]==hi[a] && lo[b]==hi[b]) { [lo,a,b] return lo[a]==lo[b]; }
    [sameTermOperand,a,b] if (sameTermOperand(a,b,-2)) { [] return 0; }
    [knownOrder,a,b] var side = knownOrder(a,b,0);
    // knownOrder ranges from -2 through 3. Only -1, 0 and 1 are exact.
    [side] if (side*side<=1) { [side] return side==0; }
    // Follow live value identities, never the current binding of a name.
    // The caller still selects the array owner and write version.
    [identity,a] var rootA = identity[a];
    [identity,b] var rootB = identity[b];
    [rootA,rootB,top] if (rootA>=33 && rootB>=33 && rootA<=top[0] && rootB<=top[0]) {
        [rootMatch,lo,rootA,hi,rootB] var resolved = rootMatch(rootA,rootB,lo[rootA],hi[rootA],lo[rootB],hi[rootB]);
        [resolved] if (resolved>=0) { [resolved] return resolved; }
    }
    // A concrete offset and the same offset from an equal, opaque base
    // can name the same cell even if neither row has an affine difference.
    [opaque,a,b,sameTermOperand] if ((opaque[a] || opaque[b]) && sameTermOperand(a,b,0)) { [] return 1; }
    // No allocated value escapes this comparison. A later guard can
    // constrain the two operands separately after their original read.
    [top] var savedTop = top[0];
    [add,a,b,at] var diff = add(a,b,-1,at);
    [classifyOffset,lo,diff,hi] var match = classifyOffset(lo[diff],hi[diff]);
    [match,facts] if (match<0 && facts[0]) {
        [checked,refine,copyVal,a,at] var x = checked(refine(copyVal(a,0),at),at);
        [checked,refine,copyVal,b,at] var y = checked(refine(copyVal(b,0),at),at);
        [rootMatch,identity,x,y,lo,hi] match = rootMatch(identity[x],identity[y],lo[x],hi[x],lo[y],hi[y]);
    }
    // As with a call's region proof, an intermediate name can separate
    // two cells even when neither endpoint alone is tightly bounded.
    [match,facts] if (match<0 && facts[0]>=2) {
        [inRange,diff] inRange(diff,0,0);
        [classifyOffset,lo,diff,hi] match = classifyOffset(lo[diff],hi[diff]);
    }
    [top,savedTop] top[0] = savedTop;
    [match] return match;
}
unverified proc snapshotCell(d,x,head,at) uses [readBucket,readCandidate,readStart,publishRead,readHint,lo,hi,recordRead,formA,sameSnapshot,readHead,matchCell,readCount,chargeSteps,steps,error,readOwner,readIndex,checked,refine,copyVal,readValue,varLo,varHi,interval] {
    [readBucket,d,lo,x,hi] var bucket = readBucket(d,lo[x],hi[x]);
    [readCandidate,readHint,bucket,head,readCount] var j = readCandidate(readHint[bucket%64],bucket,head,readCount);
    [j,readCount] if (j && j<readCount[0]) {
        [readStart,j,readOwner,readHead,d,head,lo,x,readIndex,hi] j = readStart(
            j,readOwner[j],readHead[j],d,head,lo[x],lo[readIndex[j]],hi[readIndex[j]]);
    }
    [j,readCount] while (j<readCount[0]) {
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
        [sameSnapshot,readOwner,j,d,readHead,head] if (sameSnapshot(readOwner[j],readHead[j],d,head)) {
            [matchCell,x,readIndex,j,at] if (matchCell(x,readIndex[j],at)==1) {
                [checked,refine,copyVal,readValue,j,at] return checked(refine(copyVal(readValue[j],0),at),at);
            }
        }
        [j] j = j+1;
    }
    [j] if (j>=1024) { [interval,varLo,d,varHi] return interval(varLo[d],varHi[d],0); }
    [interval,varLo,d,varHi,head] var v = interval(varLo[d],varHi[d],head<=0);
    [recordRead,readValue,j,formA,v,readCount,readHint,bucket] var active = recordRead(
        readValue[j,1],formA[v,1],j,v,readCount[1,1],readHint[bucket%64,1],bucket);
    [publishRead,readOwner,j,readIndex,readHead,readCount,d,x,head,active] publishRead(
        readOwner[j,1],readIndex[j,1],readHead[j,1],readCount,d,x,head,active);
    [v] return v;
}
// Read identities retain a direct link to the version at the original
// read. A copy remains usable even across a subsequent write.
unverified proc compareReads(a,b,k,at,e,demand) uses [recordDistinct,resetForm,formRow,choiceSite,activeCall,choiceInfo,choiceKind,choiceCount,groupRow,groupOffset,choiceRows,formB,formKind,facts,recordChoice,direction,addOrder,orderCount,orderLeft,orderRight,orderDir,choiceRow,knownOrder,orderAnswer,formA,comparisonCode,byte,sameSnapshot,resolveRead,compareValues,sameTermOperand,relation,readHead,readCount,identity,readSlot,readOwner,matchCell,readIndex,disjointCount,disjointLeft,disjointRight] {
    [resolveRead,a,at] a = resolveRead(a,at,0);
    [resolveRead,b,at] b = resolveRead(b,at,0);
    [k,sameTermOperand,a,b] if ((k=="==" || k=="!=") && sameTermOperand(a,b,-2)) { [k] return k=="!="; }
    [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
    [readCount,identity,a,b,readSlot,formA] var x = readCount[0]>=2 && identity[a]!=identity[b] ?
        readSlot(formA[identity[a]],readCount[0]) : -1;
    [x,readSlot,formA,identity,readCount,b] var y = x>=0 ? readSlot(formA[identity[b]],readCount[0]) : -1;
    // Only unknown aliasing can yield new information about the indices.
    [x,y,sameSnapshot,readOwner,readHead,matchCell,readIndex,at] var alignment =
        y>=0 && sameSnapshot(readOwner[x],readHead[x],readOwner[y],readHead[y]) ?
        matchCell(readIndex[x],readIndex[y],at) : 0;
    [alignment] if (alignment==1) { [relation,predicate] return relation(predicate,0); }
    // Split retained alternatives only for unresolved equality questions.
    // Satisfying the contract requires one of the alternatives.
    // A single equality edge records the choice for the entire path.
    [k,formKind,identity,a,b,orderAnswer,predicate,knownOrder] if ((k=="==" || k=="!=") &&
        (formKind[identity[a]]=="choice" || formKind[identity[b]]=="choice") &&
        orderAnswer(predicate,knownOrder(a,b,0))==2) {
        [] var pos = 0;
        [pos] while (pos<2) {
            [identity,pos,a,b] var current = identity[pos ? b : a];
            [formKind,current,facts] while (formKind[current]=="choice" && facts[0]<32) {
                [facts] var next = facts[0]+1;
                [formA,current] var tag = formA[current];
                [formB,current] var payload = formB[current];
                [choiceCount,tag,payload] var amount = choiceCount(tag,payload);
                [recordChoice,facts,choiceInfo,next,choiceKind,direction,choiceSite,activeCall,e,amount] recordChoice(
                    facts,choiceInfo[next*3,3],choiceKind[next,1],direction[next,1],choiceSite(activeCall[0],e),0,amount-1,3);
                [amount,choiceRow,current,tag,payload,direction,next,groupRow,choiceRows,groupOffset] var picked =
                    amount==2 ? choiceRow(current,tag,payload,direction[next]) :
                    groupRow(choiceRows[groupOffset(tag),8],current,amount,direction[next]);
                [addOrder,orderCount,orderLeft,orderRight,orderDir,current,picked]
                    addOrder(orderCount,orderLeft,orderRight,orderDir,current,picked,0,0);
                [resetForm,formRow,formKind,formA,formB,current] resetForm(
                    formRow[current,1],formKind[current,1],formA[current,1],formB[current,1],current);
                [identity,picked] current = identity[picked];
            }
            [pos] pos = pos+1;
        }
    }
    [compareValues,a,b,predicate,at,e,demand] var answer = compareValues(a,b,predicate,at,e,demand);
    [disjointCount] var j = disjointCount[0];
    [alignment,j,answer,relation,predicate] if (alignment<0 && j<32 && answer!=relation(predicate,0)) {
        [recordDistinct,disjointCount,disjointLeft,disjointRight,readIndex,x,y] recordDistinct(
            disjointCount,disjointLeft,disjointRight,readIndex[x],readIndex[y]);
    }
    [answer] return answer;
}

// A fixed-length view is read-only unless its intent declares an update.
// Parameter declarations use rows 8192..12295, disjoint from statement IDs.
buffer viewCells[513];
unverified proc readView(s,p) uses [wire,take,need,extent,natural,viewCells,error,indexUnit,readUnit] {
    [wire] var json = wire[0];
    [take,json] if (!take(json ? "," : "[")) { [] return 0; }
    [json] if (json) { [need] need("["); }
    [p] var d = 8192+p;
    [extent,d,natural] extent[d] = natural();
    [extent,d] if (extent[d]<1 || extent[d]>1024) { [error] error("array-size"); }
    [viewCells,s,extent,d] viewCells[s] = viewCells[s]+extent[d];
    [viewCells,s] if (viewCells[s]>1024) { [error] error("array-size"); }
    [indexUnit,d,readUnit] indexUnit[d] = readUnit();
    [need] return need("]");
}
unverified proc showView(p,json) uses [extent,put,num,showUnit,indexUnit] {
    [p] var d = 8192+p;
    [extent,d] if (extent[d]) {
        [put,json] put(json ? ",[" : "[");
        [num,extent,d] num(extent[d]);
        [showUnit,indexUnit,d,json] showUnit(indexUnit[d],json);
        [put] put("]");
    }
    [] return 0;
}
unverified proc linkView(f,s,j) uses [extent,declSlot,varLo,varHi,lower,upper,varUnit,paramUnit] {
    [s,j] var p = s*8+j;
    [p] var d = 8192+p;
    [extent,d] if (extent[d]) {
        [declSlot,f,j,d] declSlot[f*64+j] = d;
        [varLo,d,lower,p] varLo[d] = lower[p];
        [varHi,d,upper,p] varHi[d] = upper[p];
        [varUnit,d,paramUnit,p] varUnit[d] = paramUnit[p];
    }
    [] return 0;
}
unverified proc bindReference(e,f,ctx,expected) uses [op,val,loc,issue,requireEdge,nodeDeps,flowScope,arity,slot,localIndex,declSlot,target,accessState,extent,varLo,varHi,indexUnit,bind,child] {
    [op,e] var k = op[e];
    [val,e] var name = val[e];
    [loc,e] var at = loc[e];
    [expected,k] if (expected && k!="id" && k!="slice") { [issue,at] issue(at,"array-argument","name required"); }
    [ctx] if (ctx && ctx!=-1) { [requireEdge,ctx,nodeDeps,name,at] requireEdge(ctx<0 ? -1-ctx : nodeDeps[ctx],name,at,1,0); }
    [ctx,flowScope,arity,f] var n = ctx < -1 ? flowScope[0] : arity[f];
    [slot,e,localIndex,f,n,name,at] slot[e] = localIndex(f,n,name,at);
    [declSlot,f,slot,e] var d = declSlot[f*64+slot[e]];
    [target,e,d] target[e] = d;
    [d,accessState,slot,e] if (d && d<8192 && accessState[slot[e]]==3) { [issue,at,name] issue(at,"released",name); }
    [expected] if (expected) {
        [k,val,child,e,extent,d] var width = k=="slice" ? val[child[e*8+1]] : extent[d];
        [extent,d,expected,width] if (width>extent[d] || width!=extent[expected]) { [issue,at,name] issue(at,"array-length",name); }
        [k,bind,child,e,f,ctx] if (k=="slice" && bind(child[e*8],f,ctx)) { [issue,at,name] issue(at,"type",name); }
        [varLo,d,expected,varHi] if (varLo[d]<varLo[expected] || varHi[d]>varHi[expected]) { [issue,at,name] issue(at,"array-range",name); }
        [indexUnit,d,expected] if (indexUnit[d]!=indexUnit[expected]) { [issue,at,name] issue(at,"index-unit",name); }
    } else {
        [k,extent,d] if ((k=="at")!=(extent[d]!=0)) { [issue,at,name] issue(at,"type",name); }
        [k,bind,child,e,f,ctx] if (k=="at" && bind(child[e*8],f,ctx)) { [issue,at,name] issue(at,"type",name); }
    }
    [] return 0;
}
unverified proc bindCall(e,f,ctx) uses [bindWriteCall,val,loc,issue,fnIndex,requireEdge,nodeDeps,uses,spec,intentName,arity,count,target,child,extent,bindReference,bind] {
    [val,e] var name = val[e];
    [loc,e] var at = loc[e];
    [ctx] if (ctx==0 || ctx==-1) { [issue,at,name] issue(at,"contract",name); }
    [fnIndex,name] var g = fnIndex[name];
    [g] if (!g) { [issue,at,name] issue(at,"unknown-function",name); }
    [requireEdge,nodeDeps,ctx,name,at] requireEdge(ctx<0 ? -1-ctx : nodeDeps[ctx],name,at,1,0);
    [requireEdge,uses,spec,f,intentName,g,at] requireEdge(uses[spec[f]],intentName[spec[g]],at,spec[g],1);
    [count,e,arity,g] if (count[e]!=arity[g]) { [issue,at,name] issue(at,"arity",name); }
    [target,e,g] target[e] = g;
    [] var j = 0;
    [j,arity,g] while (j<arity[g]) {
        [child,e,j] var argNode = child[e*8+j];
        [spec,g,j] var d = 8192+spec[g]*8+j;
        [extent,d] if (extent[d]) { [bindReference,argNode,f,ctx,d] bindReference(argNode,f,ctx,d); }
        else { [bind,argNode,f,ctx] if (bind(argNode,f,ctx)) { [issue,at,name] issue(at,"type",name); } }
        [j] j = j+1;
    }
    [bindWriteCall,e,spec,g] return bindWriteCall(e,spec[g]);
}

// A snapshot belongs to one array on one symbolic path. Head zero is
// the original input. Positive heads capture the first unresolved store.
// Negative heads name fresh, mutually independent loop-entry states.
buffer readCount[1];
buffer readOwner[1024];
buffer readIndex[1024];
buffer readValue[1024];
buffer readHead[1024];
unverified proc symbolicView(e,frame) uses [op,target,env,slot,lengthName,refine,clone,lengthSlot,loc,lo,hi,extent,issue,val] {
    [target,e] var d = target[e];
    [d] if (d>=8192) { [env,frame,slot,e] return env[frame+slot[e]]; }
    [lengthName,d,op,e] if (lengthName[d] && op[e]=="id") {
        [refine,clone,env,lengthSlot,d,loc,e] var width = refine(clone(env[lengthSlot[d]]),loc[e]);
        [lo,width,hi,extent,d] if (lo[width]!=extent[d] || hi[width]!=extent[d]) { [issue,loc,e,val] issue(loc[e],"array-length",val[e]); }
    }
    [d] return d;
}
// Contract reads and writes use a relative index. Preserve the original
// array owner and the pre-call start separately, so two read-only views
// of the same buffer can overlap without inventing distinct cells.
buffer viewStart[8192];
unverified proc bindStart(e,frame) uses [op,child,target,val,symbolic,inRange,sliceLimit,extent,issue,loc,lengthName,add,constVal,compareValues,env,lengthSlot] {
    [op,e] if (op[e]!="slice") { [] return 0; }
    [target,e] var d = target[e];
    [val,child,e] var width = val[child[e*8+1]];
    [symbolic,child,e,frame] var start = symbolic(child[e*8],frame);
    [inRange,start,sliceLimit,extent,d,width] if (!inRange(start,0,sliceLimit(extent[d],width))) {
        [issue,loc,e,val] issue(loc[e],"slice-range",val[e]);
    }
    [lengthName,d] if (lengthName[d]) {
        [add,start,constVal,width,loc,e] var last = add(start,constVal(width-1),1,loc[e]);
        [compareValues,last,env,frame,lengthSlot,d,loc,e] if (!compareValues(last,env[frame+lengthSlot[d]],1,loc[e],0)) {
            [issue,loc,e,val] issue(loc[e],"slice-range",val[e]);
        }
    }
    [start] return start;
}
unverified proc shiftIndex(j,x,at) uses [viewStart,arithmeticTerm,add] {
    [viewStart,j] var start = viewStart[j];
    [start,arithmeticTerm,add,x,at] return start ? arithmeticTerm(add(start,x,1,at),"+",start,x) : x;
}
// On one symbolic path, unequal values from the same array version
// establish that the indices differ. This is symmetric, not an ordering.
buffer disjointCount[1];
buffer disjointLeft[32];
buffer disjointRight[32];
unverified proc distinctIndices(a,b) uses [disjointCount,disjointLeft,disjointRight,sameIndex,equalValue,identity,lo,hi,opaque,origin,delta] {
    [disjointCount] var j = disjointCount[0];
    [j] while (j) {
        [j] j = j-1;
        [disjointLeft,j] var x = disjointLeft[j];
        [disjointRight,j] var y = disjointRight[j];
        [sameIndex,equalValue,identity,lo,hi,a,b,x,y,opaque,origin,delta] if (
            (sameIndex(equalValue(identity[a],identity[x],lo[a],hi[a],lo[x],hi[x]),opaque[a],opaque[x],origin[a],origin[x],delta[a*16,16],delta[x*16,16]) &&
             sameIndex(equalValue(identity[b],identity[y],lo[b],hi[b],lo[y],hi[y]),opaque[b],opaque[y],origin[b],origin[y],delta[b*16,16],delta[y*16,16])) ||
            (sameIndex(equalValue(identity[a],identity[y],lo[a],hi[a],lo[y],hi[y]),opaque[a],opaque[y],origin[a],origin[y],delta[a*16,16],delta[y*16,16]) &&
             sameIndex(equalValue(identity[b],identity[x],lo[b],hi[b],lo[x],hi[x]),opaque[b],opaque[x],origin[b],origin[x],delta[b*16,16],delta[x*16,16]))) {
            [] return 1;
        }
    }
    [] return 0;
}
// A comparison such as i % 4 == j can establish aliasing without a
// linear difference. Consult the exact order before projecting offsets.
unverified proc matchCell(a,b,at) uses [inRange,distinctIndices,knownOrder,identity,rootMatch,top,add,classifyOffset,lo,hi,facts,checked,refine,clone,equalValue] {
    [distinctIndices,a,b] if (distinctIndices(a,b)) { [] return 0; }
    [knownOrder,a,b] var side = knownOrder(a,b,0);
    [side] if (side>=-1 && side<=1) { [side] return side==0; }
    // Follow live value identities, never the current binding of a name.
    // The caller still selects the array owner and write version.
    [identity,a] var rootA = identity[a];
    [identity,b] var rootB = identity[b];
    [rootA,rootB,top] if (rootA>=33 && rootB>=33 && rootA<=top[0] && rootB<=top[0]) {
        [rootMatch,lo,rootA,hi,rootB] var resolved = rootMatch(lo[rootA],hi[rootA],lo[rootB],hi[rootB]);
        [resolved] if (resolved>=0) { [resolved] return resolved; }
    }
    // No allocated value escapes this comparison. A later guard can
    // constrain the two operands separately after their original read.
    [top] var savedTop = top[0];
    [add,a,b,at] var diff = add(a,b,-1,at);
    [classifyOffset,lo,diff,hi] var match = classifyOffset(lo[diff],hi[diff]);
    [match,facts] if (match<0 && facts[0]) {
        [checked,refine,clone,a,at] var x = checked(refine(clone(a),at),at);
        [checked,refine,clone,b,at] var y = checked(refine(clone(b),at),at);
        [hi,x,lo,y] if (hi[x]<lo[y] || hi[y]<lo[x]) { [] match = 0; }
        else { [equalValue,identity,lo,hi,x,y] if (equalValue(identity[x],identity[y],lo[x],hi[x],lo[y],hi[y])) { [] match = 1; } }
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
unverified proc snapshotCell(d,x,head,at) uses [recordRead,formA,sameSnapshot,readHead,matchCell,readCount,steps,error,readOwner,readIndex,checked,refine,clone,readValue,arbitrary,varLo,varHi,interval] {
    [] var j = 0;
    [j,readCount] while (j<readCount[0]) {
        [steps] steps[0] = steps[0]+1;
        [steps] if (steps[0]>1000000) { [error] error("proof-budget"); }
        [sameSnapshot,readOwner,j,d,readHead,head] if (sameSnapshot(readOwner[j],readHead[j],d,head)) {
            [matchCell,x,readIndex,j,at] if (matchCell(x,readIndex[j],at)==1) {
                [checked,refine,clone,readValue,j,at] return checked(refine(clone(readValue[j]),at),at);
            }
        }
        [j] j = j+1;
    }
    [j] if (j>=1024) { [interval,varLo,d,varHi] return interval(varLo[d],varHi[d]); }
    [readOwner,j,d] readOwner[j] = d;
    [readIndex,j,x] readIndex[j] = x;
    [readHead,j,head] readHead[j] = head;
    [head,interval,arbitrary,varLo,d,varHi] var v = head>0 ? interval(varLo[d],varHi[d]) : arbitrary(varLo[d],varHi[d]);
    [recordRead,readValue,j,formA,v] var active = recordRead(readValue[j,1],formA[v,1],j,v);
    [readCount,active] readCount[0] = active;
    [v] return v;
}
// Read identities retain a direct link to the version at the original
// read. A clone remains usable even across a subsequent write.
unverified proc compareReads(a,b,k,at,e) uses [choiceCount,groupRow,groupOffset,choiceRows,formB,formKind,facts,recordChoice,direction,addOrder,orderCount,orderLeft,orderRight,orderDir,choiceRow,knownOrder,orderAnswer,formA,comparisonCode,byte,sameSnapshot,resolveRead,compareValues,distinctIndices,relation,readHead,readCount,identity,readSlot,readOwner,matchCell,readIndex,disjointCount,disjointLeft,disjointRight] {
    [resolveRead,a,at] a = resolveRead(a,at);
    [resolveRead,b,at] b = resolveRead(b,at);
    [k,distinctIndices,a,b] if ((k=="==" || k=="!=") && distinctIndices(a,b)) { [k] return k=="!="; }
    [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
    [readCount,identity,a,b] var possible = readCount[0]>=2 && identity[a]!=identity[b];
    [possible,readSlot,formA,identity,readCount,a] var x = possible ? readSlot(formA[identity[a]],readCount[0]) : -1;
    [x,readSlot,formA,identity,readCount,b] var y = x>=0 ? readSlot(formA[identity[b]],readCount[0]) : -1;
    [x,y,sameSnapshot,readOwner,readHead] var shared = y>=0 && sameSnapshot(readOwner[x],readHead[x],readOwner[y],readHead[y]);
    [shared,matchCell,readIndex,x,y,at] if (shared && matchCell(readIndex[x],readIndex[y],at)==1) { [relation,predicate] return relation(predicate,0); }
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
                [recordChoice,next,e,amount] recordChoice(next,e,0,amount-1,3);
                [facts,next] facts[0] = next;
                [amount,choiceRow,current,tag,payload,direction,next,groupRow,choiceRows,groupOffset] var picked =
                    amount==2 ? choiceRow(current,tag,payload,direction[next]) :
                    groupRow(choiceRows[groupOffset(tag),8],current,amount,direction[next]);
                [addOrder,orderCount,orderLeft,orderRight,orderDir,current,picked]
                    addOrder(orderCount,orderLeft,orderRight,orderDir,current,picked,0,0);
                [formKind,current] formKind[current] = 0;
                [identity,picked] current = identity[picked];
            }
            [pos] pos = pos+1;
        }
    }
    [compareValues,a,b,predicate,at,e] var answer = compareValues(a,b,predicate,at,e);
    [disjointCount] var j = disjointCount[0];
    [shared,j,answer,relation,predicate] if (shared && j<32 && answer!=relation(predicate,0)) {
        [disjointLeft,j,readIndex,x] disjointLeft[j] = readIndex[x];
        [disjointRight,j,readIndex,y] disjointRight[j] = readIndex[y];
        [disjointCount,j] disjointCount[0] = j+1;
    }
    [answer] return answer;
}
unverified proc argumentCount(s) uses [inputs,extent] {
    [] var j = 0;
    [] var n = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [extent,s,j] var width = extent[8192+s*8+j];
        [n,width] n = n+(width ? width : 1);
        [j] j = j+1;
    }
    [n] return n;
}

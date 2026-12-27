// A whole-slice update has one induction variable and one source cell.
// No other reads or calls can refer to an already updated prefix.
intent EachInput(kind:string, owner:string, required:string, indexKind:string,
                 indexName:string) -> -1..1 {
    uses [];
    ensures result==(kind=="at" ? (owner==required && indexKind=="id" && indexName=="each" ? 1 : -1) :
        kind=="id" || kind=="call" || kind=="text" || kind=="span" || kind=="slice" ? -1 : 0);
}
proc eachInput implements EachInput {
    [kind] if (kind=="at") {
        [owner,required,indexKind,indexName] return owner==required && indexKind=="id" && indexName=="each" ? 1 : -1;
    }
    [kind] return kind=="id" || kind=="call" || kind=="text" || kind=="span" || kind=="slice" ? -1 : 0;
}

intent EachLoop(init:string, loop:string, store:string, step:string, exit:string,
                initialZero:0..1, exactBody:0..1, scalarReturn:0..1) -> 0..1 {
    uses [];
    ensures result==(init=="var" && loop=="while" && store=="set" && step=="set" &&
        exit=="return" && initialZero==1 && exactBody==1 && scalarReturn==1 ? 1 : 0);
}
proc eachLoop implements EachLoop {
    [init,loop,store,step,exit,initialZero,exactBody,scalarReturn] return
        init=="var" && loop=="while" && store=="set" && step=="set" &&
        exit=="return" && initialZero==1 && exactBody==1 && scalarReturn==1 ? 1 : 0;
}

intent EachControl(condition:string, invariantOp:string, rank:string, increment:string,
        sameBounds:0..1, reversedRank:0..1, sameCursor:0..1, unitStride:0..1) -> 0..1 {
    uses [];
    ensures result==(condition=="<" && invariantOp=="<=" && rank=="-" && increment=="+" &&
        sameBounds==1 && reversedRank==1 && sameCursor==1 && unitStride==1 ? 1 : 0);
}
proc eachControl implements EachControl {
    [condition,invariantOp,rank,increment,sameBounds,reversedRank,sameCursor,unitStride] return
        condition=="<" && invariantOp=="<=" && rank=="-" && increment=="+" &&
        sameBounds==1 && reversedRank==1 && sameCursor==1 && unitStride==1 ? 1 : 0;
}

intent EachRegion<i64>(width:0..1048576, least:-1048576..1048576, most:-1048576..1048576,
                       first:-2097152..1048576, last:-2097152..1048576) -> -1..1 {
    uses [];
    ensures result==(width==0 || most<0 || first>=0 ? 0 : least>=0 && last<0 ? 1 : -1);
}
proc eachRegion implements EachRegion {
    [width,most,first] if (width==0 || most<0 || first>=0) { [] return 0; }
    [least,last] return least>=0 && last<0 ? 1 : -1;
}

intent EachRecord(kind[1]:0..65535, lengthRow[1]:-1024..32767, clause[1]:0..32767,
                  tag:1..65535, sizeRow:33..32767, updateId:16..16399) -> 0..0 {
    uses [];
    updates kind[0]=tag;
    updates lengthRow[0]=sizeRow;
    updates clause[0]=updateId;
    ensures result==0;
}
proc eachRecord implements EachRecord {
    [kind,tag] kind[0]=tag;
    [lengthRow,sizeRow] lengthRow[0]=sizeRow;
    [clause,updateId] clause[0]=updateId;
    [] return 0;
}

// Two legal starts may be at opposite ends of the largest heap.
// Compare the full signed difference before requesting more path facts.
intent LoanGap(lowGap: -1048575..1048575, highGap: -1048575..1048575,
               leftWidth: 1..1024, rightWidth: 1..1024) -> -1..1 {
    uses [];
    requires lowGap<=highGap;
    ensures result==(lowGap>=leftWidth || highGap<= -rightWidth ? 1 :
        lowGap> -rightWidth && highGap<leftWidth ? 0 : -1);
}
proc loanGap implements LoanGap {
    [lowGap,leftWidth] if (lowGap>=leftWidth) { [] return 1; }
    [highGap,rightWidth] if (highGap<= -rightWidth) { [] return 1; }
    [lowGap,rightWidth,highGap,leftWidth] return lowGap<= -rightWidth || highGap>=leftWidth ? -1 : 0;
}

// The same premises as a static window, for a capacity that only the
// actual length can bound. The start must still fit below the capacity.
intent HeapWindowSource<i64>(first: -9223372036854775808..9223372036854775807,
                             last: -9223372036854775808..9223372036854775807,
                             least: -9223372036854775808..9223372036854775807,
                             most: -9223372036854775808..9223372036854775807,
                             capacityLimit: 1..1048576, limit: -1..1048575) -> 0..1 {
    uses [];
    ensures result == (first >= 0 && first < limit+1 && first <= last &&
                       least >= 0 && most < capacityLimit+1 && least <= most ? 1 : 0);
}
proc heapWindowSource implements HeapWindowSource {
    [first,last,limit,least,most,capacityLimit] return
        first >= 0 && first < limit+1 && first <= last &&
        least >= 0 && most < capacityLimit+1 && least <= most ? 1 : 0;
}

// A fixed-length view is read-only unless its intent declares an update.
// Parameter declarations use rows 16392..24583, disjoint from statement IDs.
buffer viewCells[1025];

// Every named expression checks its direct statement edge once. Calls
// additionally require the callee's intent. An array argument must name
// storage even if its contents happen to be scalar constants.
unverified proc bindName(e,f,ctx,expected) uses [mRecordSymbol,realCast,outUnit,varUnit,action,mVariantName,mVariantAccess,mRecords,heapResult,writeRoot,rhs,heapCells,eachInput,parameter,lengthSlot,mCatalogName,op,val,loc,issue,beginExpression,wide,spec,orderedUse,strings,fnIndex,referenceScope,arity,nodeCount,flowScope,slot,retSlot,localIndex,local,nameSlots,has,nodeDeps,referenceMark,uses,intentName,count,target,referenceView,declSlot,viewFault,accessState,extent,child,lengthName,viewSlot,parameterRow,bindName,bindWriteCall,loanFault,varLo,varHi,indexUnit,operatorClass,byte,operatorType] {
    [op,e] var k = op[e];
    [val,e] var name = val[e];
    [loc,e] var at = loc[e];
    // A borrowed view is checked before entering its index. All other
    // operands are classified once, including operators and literals.
    [k,op,child,e] var named = k=="slice" && op[child[e*8+1]]=="id";
    // Negative expected values are restricted to the entry element
    // expression of a whole-slice update. The binder has the first
    // local slot, just as in the matching implementation.
    [expected] var mapping = expected<0 ? -expected : 0;
    [mapping] if (mapping) {
        [child,e] var idx = child[e*8];
        [eachInput,k,name,parameter,mapping,op,idx,val] var leaf = eachInput(k,k=="at" ? name : 0,
            parameter[mapping-16384],op[idx],op[idx]=="id" ? val[idx] : 0);
        [leaf] if (leaf<0) { [issue,at] issue(at,"update-element","expected entry value at each"); }
        [leaf] if (leaf) {
            [slot,e,mapping] slot[e] = mapping%8;
            [slot,idx,arity,f] slot[idx] = arity[f];
            [target,e,mapping] target[e] = mapping;
            [] return 0;
        }
        [] expected = 0;
    }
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
            [g] if (!g) { [issue,at,name,mCatalogName] issue(at,mCatalogName[name] ? "missing-dependency" : "unknown-function",name); }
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
            [mRecords,outUnit,spec,g,byte] if (mRecords["@variant"] && outUnit[spec[g]] && byte(outUnit[spec[g]],0)==64) {
                [writeRoot] var gate=writeRoot[0];
                [gate,rhs,e,action,varUnit,outUnit,spec,g] if (!gate || rhs[gate]!=e || action[gate]!="var" ||
                        varUnit[gate]!=outUnit[spec[g]]) { [issue,at,name] issue(at,"variant-unhandled",name); }
            }
            [mRecords,mRecordSymbol,name,target,e] if (mRecords["@result"] && mRecords[mRecordSymbol(name,"@whole",0)] && target[e]!= -1) {
                [issue,at,name] issue(at,"record-result-context",name);
            }
            [heapResult,spec,g,count,e,arity] if (heapResult[spec[g]] && count[e]==arity[g]) {
                [issue,at,name] issue(at,"heap-context",name);
            }
            [count,e,arity,g] if (count[e]!=arity[g]) {
                [writeRoot] var site=writeRoot[0];
                [heapCells,site,rhs,e,count,arity,g] if (!heapCells[site] || rhs[site]!=e || count[e]+1!=arity[g]) {
                    [issue,at,name] issue(at,"arity",name);
                }
            }
            [target,e,g] target[e] = g;
        } else {
            [slot,e] if (slot[e]<0) { [issue,at,name] issue(at,"unknown-value",name); }
            [mRecords,slot,e,arity,f] if (mRecords["@variant"] && slot[e]<arity[f]) {
                [spec,f,slot,e] var pos=spec[f]*8+slot[e];
                [mRecords,pos] var shape=mRecords[65536+pos];
                [shape,mRecords,mVariantName,mVariantAccess,ctx,pos,k,target,e] if (shape%16==2 &&
                        mRecords[mVariantName(shape/16)] && !mVariantAccess(ctx,pos,k=="id" ? target[e] : 0,k=="id")) {
                    [issue,at,name] issue(at,"variant-access",name);
                }
            }
            [referenceView,ctx,arity,f,slot,e,declSlot] d = referenceView(ctx,arity[f],slot[e],declSlot[slot[e]]);
            [k,target,e] if (k=="at" && target[e]) {
                [d,mRecords] var group=d && d<16384 ? mRecords[73736+d]%65536 : 0;
                [target,e,group] if (target[e]!=group && target[e]!= -group) {
                    [issue,at,name] issue(at,"record-index",name);
                }
            }
            [target,e,d] target[e] = d;
            [named,lengthName,expected,k,d] if (named!=(lengthName[expected]!=0) || k=="id" && d>=16384 && lengthName[d]) {
                [issue,at,name] issue(at,"slice-length",name);
            }
            [d,lengthName,extent] var availableCells = d>=16384 && lengthName[d] ? 1024 : extent[d];
            [viewFault,k,d,accessState,slot,e,availableCells,extent,expected,val,child,named] var fault =
                viewFault(k,d,accessState[slot[e]],availableCells,extent[expected],
                          named ? 1 : k=="slice" ? val[child[e*8+1]] : extent[d]);
            [fault] if (fault!="") { [issue,at,fault,name] issue(at,fault,name); }
            [k,op,child,e,lengthName,d] if (k=="at" && (op[child[e*8]]!="num" || lengthName[d])) { [orderedUse,f] orderedUse[f] = 1; }
        }
    }
    // Bind a named width just like the scalar argument it refers to.
    // Literal widths carry no dependency. A call may publish
    // writes only after all of its arguments have been checked.
    [] var j = 0;
    [] var bits = 0;
    [j,count,e,k,named] while (j<count[e]-(k=="slice" && !named)) {
        [g,viewSlot,spec,j,extent,parameterRow,mapping] var param = g ? viewSlot(spec[g],j,extent[parameterRow(spec[g]*8+j)]) : -mapping;
        [bits,bindName,child,e,j,f,ctx,param] bits = bits*2+bindName(child[e*8+j],f,ctx,param);
        [param,lengthName] if (param>0 && lengthName[param]) {
            [child,e,lengthSlot,param] var sizeExpr = child[e*8+lengthSlot[param]];
            [child,e,j] var width = child[child[e*8+j]*8+1];
            [op,sizeExpr,slot,width] if (op[sizeExpr]!="id" || slot[sizeExpr]!=slot[width]) {
                [issue,loc,width,val] issue(loc[width],"slice-length",val[width]);
            }
        }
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
    [k,realCast,operatorClass,byte] var family = k=="neg" ? 6 : realCast(k) ? 7 : operatorClass(byte(k,0),byte(k,1));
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
unverified proc proveWindow(e,frame) uses [heapCells,heapWindowSource,op,target,val,child,symbolic,inRange,refine,copyVal,fullWindow,sliceLimit,extent,issue,loc,lengthName,env,lengthSlot,add,interval,compareValues,orderCount,opaque,formRow,formKind,formA,formB,windowPrefix,lo,hi,windowNeed,windowRoom,arithmeticTerm,windowSource,narrow] {
    [target,e] var d = target[e];
    // A builder always receives the fresh view starting at zero.
    [op,e] if (op[e]=="heap-output") { [interval] return interval(0,0,2); }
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
    [slice,child,e] var widthExpr = slice ? child[e*8+1] : 0;
    [symbolic,child,e,frame] var start = symbolic(child[e*8],frame,0);
    // Only the actual length bounds a heap array below its capacity.
    [d,heapCells,lengthName] var dynamic = d<16384 ? heapCells[d]!=0 : lengthName[d]!=0;
    [dynamic,heapCells,d,extent] var cells = dynamic ? (d<16384 ? heapCells[d] : 1048576) : extent[d];
    [widthExpr,op] if (widthExpr && op[widthExpr]=="id") {
        [symbolic,widthExpr,frame] var sizeRow = symbolic(widthExpr,frame,0);
        [lengthName,d,env,frame,lengthSlot,interval,cells] var bound = lengthName[d] ?
            env[frame+lengthSlot[d]] : interval(cells,0,2);
        [inRange,start,cells,sizeRow,compareValues,add,loc,e,bound] if (inRange(start,0,cells) &&
            inRange(sizeRow,0,1048576) && compareValues(add(start,sizeRow,1,loc[e]),bound,3,loc[e],e,0)) {
            [start] return start;
        }
        [issue,loc,e,code,val] return issue(loc[e],code,val[e]);
    }
    [widthExpr,val] var width = widthExpr ? val[widthExpr] : 1;
    [sliceLimit,cells,width] var limit = sliceLimit(cells,width);
    [inRange,start,limit] var physical = inRange(start,0,limit);
    [lengthName,d] if (!lengthName[d]) {
        [physical] if (!physical) { [issue,loc,e,code,val] issue(loc[e],code,val[e]); }
        [start] return start;
    }
    [env,frame,lengthSlot,d] var n = env[frame+lengthSlot[d]];
    // A successful reserve bounds the actual length even when its
    // parameter spans all nonnegative i64 values. An ordered single
    // index below that length is inside the allocation as well.
    [physical,dynamic,width,lo,start,limit,compareValues,n,loc,e] if (!physical && dynamic &&
        width==1 && lo[start]>=0 && lo[start]<=limit && compareValues(start,n,1,loc[e],0,0)) {
        [narrow,lo,start,hi,limit] narrow(lo[start,1],hi[start,1],0,limit);
        [start] return start;
    }
    [physical] if (physical) {
        [width,start,add,interval,loc,e] var last = width==1 ? start : add(start,interval(width-1,0,2),1,loc[e]);
        [compareValues,last,n,loc,e,inRange,add] if (compareValues(last,n,1,loc[e],0,0) ||
            inRange(add(last,n,-1,loc[e]),-1048576,-1)) { [start] return start; }
    }
    // For non-affine starts the path may instead bound n-base. Try the
    // original row, then each side of one saved sum. Never split a path.
    [orderCount,opaque,start,n,dynamic,heapWindowSource,windowSource,lo,hi,cells,limit] if (orderCount[0] && (opaque[start] || opaque[n]) &&
        (dynamic ? heapWindowSource(lo[start],hi[start],lo[n],hi[n],cells,limit) :
            windowSource(lo[start],hi[start],lo[n],hi[n],cells,limit))) {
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
unverified proc snapshotCell(d,x,head,at) uses [heapCells,op,rhs,target,readBucket,readCandidate,readStart,publishRead,readHint,lo,hi,recordRead,formA,sameSnapshot,readHead,matchCell,readCount,chargeSteps,steps,error,readOwner,readIndex,checked,refine,copyVal,readValue,varLo,varHi,interval] {
    // Moving changes the local name but preserves the allocation.
    // A move can refer only to an earlier live owner in this scope.
    [d,heapCells,op,rhs] while (d<16384 && heapCells[d] && op[rhs[d]]=="id") {
        [target,rhs,d] d = target[rhs[d]];
    }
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

// Each contract has at most 16 exact writes. Count both the individual
// clauses and the distinct borrowed parameters that they may modify.
buffer updateSize[1025];
buffer writeCount[1025];
buffer updateCount[8200];
buffer remainingWrites[9];
buffer updateParam[16400];
buffer updateIndex[16400];
buffer updateValue[16400];
buffer updateLine[16400];

unverified proc readClause(s) uses [lengthName,op,val,target,wire,row,currentToken,parameterRow,writeTarget,updateSize,issue,intentName,readWord,parameter,extent,declareWrite,writeCount,updateCount,updateLine,updateParam,need,updateIndex,graphExpr,updateValue] {
    [row,currentToken] var at = row(currentToken);
    [wire] var json = wire[0]!=0;
    [json,readWord] if (!json && !readWord("updates")) { [] return 0; }
    [updateSize,s,readWord,issue,at,intentName] var name = updateSize[s]<16 ? readWord(-2) : issue(at,"update-limit",intentName[s]);
    [writeTarget,s,parameter,name] var p = writeTarget(parameter[s*8,8],s,name);
    [parameterRow,extent,p] if (!p || !extent[parameterRow(p)]) { [issue,at,name] issue(at,"update-parameter",name); }
    [declareWrite,updateSize,s,writeCount,updateCount,p] var u =
        declareWrite(updateSize[s,1],writeCount[s,1],updateCount[p,1],s);
    [updateLine,u,at] updateLine[u] = at;
    [updateParam,u,p] updateParam[u] = p;
    [need,json] need(json ? "," : "[");
    [updateIndex,u,json,graphExpr] updateIndex[u] = graphExpr(json);
    // Publish the range marker before binding any caller, including
    // definitions that precede this procedure in source order.
    [updateIndex,u] var idx = updateIndex[u];
    [parameterRow,p] var d = parameterRow(p);
    [lengthName,d,op,idx,val] if (lengthName[d] && op[idx]=="id" && val[idx]=="each") {
        [target,idx,d] target[idx] = d;
    }
    [json] if (!json) { [need] need("]"); }
    [need,json] need(json ? "," : "=");
    [updateValue,u,json,graphExpr] updateValue[u] = graphExpr(json);
    [need,json] need(json ? "]" : ";");
    [] return 1;
}
unverified proc bindUpdate(f,s) uses [heapResult,writeCount,updateCount,nodeUnit,op,slot,target,lengthSlot,exempt,mEventId,parameter,writeTarget,mLive,parameterRow,updateSize,body,issue,intentLine,intentName,updateParam,updateLine,mentionsResult,height,bindName,updateIndex,updateValue,unitPair,indexUnit,measure,paramUnit] {
    [heapResult,s] var owned=heapResult[s];
    [owned,exempt,f,mEventId,writeCount,s,updateCount] if (owned && (exempt[f] || mEventId[0]==f ||
        writeCount[s]!=1 || !updateCount[owned])) { [issue,intentLine,s,intentName] issue(intentLine[s],"heap-result",intentName[s]); }
    [updateSize,s,body,f,mLive] if (updateSize[s] && !body[f] && f>mLive[0]) { [issue,intentLine,s,intentName] issue(intentLine[s],"update-context",intentName[s]); }
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateLine,u] var at = updateLine[u];
        [parameterRow,p] var d = parameterRow(p);
        [updateIndex,u] var idx = updateIndex[u];
        [op,idx,target] var whole = op[idx]=="id" && target[idx];
        [whole] if (whole) {
            [updateSize,s,exempt,f,mEventId,writeTarget,parameter] if (updateSize[s]!=1 || exempt[f] || mEventId[0]==f ||
                writeTarget(parameter[s*8,8],s,"each")) { [issue,at] issue(at,"update-context","each"); }
            // A scalar index has no target descriptor. Preserve the
            // named length slot for unit and numeric classification.
            [slot,idx,lengthSlot,d] slot[idx] = lengthSlot[d];
            // A procedure has no graph nodes. Its first virtual local
            // gives each the declared index unit while measuring the RHS.
            [nodeUnit,f,indexUnit,d] nodeUnit[f*32] = indexUnit[d];
        }
        [whole,bindName,idx,f,updateValue,u,d,mentionsResult,height,updateIndex] if ((!whole && bindName(idx,f,-1,0)) ||
            bindName(updateValue[u],f,-1,whole ? -d : 0) ||
            mentionsResult(height[updateIndex[u]],height[updateValue[u]])) {
            [issue,at] issue(at,"contract","updates requires input expressions");
        }
        [parameterRow,unitPair,indexUnit,p,measure,updateIndex,u,f,at] unitPair(indexUnit[parameterRow(p)],measure(updateIndex[u],f),0,at);
        [unitPair,paramUnit,p,measure,updateValue,u,f,at] unitPair(paramUnit[p],measure(updateValue[u],f),0,at);
        [whole] if (whole) { [nodeUnit,f] nodeUnit[f*32] = 0; }
        [k] k = k+1;
    }
    [] return 0;
}

// A stateful call must be the sole root on the right of a scalar
// statement. Its arguments are pure and are all read before the writes.
buffer writeRoot[1];
buffer loanCount[1];
buffer writeSite[131072];
// The bound child already identifies each written array. Only the
// statement of the fully checked root call needs a separate link.
unverified proc bindWriteCall(e,s) uses [updateIndex,parameterRow,formalPosition,writeContext,loanCount,accessState,slot,op,writeCount,writeRoot,rhs,issue,loc,val,inputs,updateCount,child,requireWrite,varLo,varHi,extent,target,writeSite] {
    [writeContext,writeCount,s,writeRoot,rhs,e] var i = writeContext(writeCount[s],writeRoot[0],rhs[writeRoot[0]],e);
    [i] if (!i) { [] return 0; }
    [i] if (i<0) { [issue,loc,e,val] issue(loc[e],"update-context",val[e]); }
    [] var j = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [child,e,j] var argNode = child[e*8+j];
            [target,argNode] var d = target[argNode];
            [d,op,updateIndex,s,target] if (d>=16384 && op[updateIndex[s*16]]=="id" && target[updateIndex[s*16]]) {
                [issue,loc,e] issue(loc[e],"update-context","each requires local storage");
            }
            [requireWrite,loanCount,d,updateCount,formalPosition,accessState,slot,argNode] var allowed = requireWrite(
                loanCount,d,updateCount[formalPosition(d)],accessState[slot[argNode]]);
            [allowed,parameterRow,varLo,d,p,varHi] if (!allowed || varLo[d]!=varLo[parameterRow(p)] || varHi[d]!=varHi[parameterRow(p)]) {
                [issue,loc,allowed,e,argNode,val] issue(loc[allowed ? e : argNode],allowed ? "array-range" : "read-only",val[argNode]);
            }
            [] var h = 0;
            [h,inputs,s] while (h<inputs[s]) {
                // A whole-array loan necessarily overlaps. Two slices
                // need a proof with the caller's actual path facts.
                [parameterRow,h,j,extent,s,target,child,e,d,op,argNode] if (h!=j && extent[parameterRow(s*8+h)] && target[child[e*8+h]]==d &&
                    (op[argNode]!="slice" || op[child[e*8+h]]!="slice")) {
                    [issue,loc,e,val,argNode] issue(loc[e],"update-alias",val[argNode]);
                }
                [h] h = h+1;
            }
        }
        [j] j = j+1;
    }
    [writeSite,e,i] writeSite[e] = i;
    [] return 0;
}

// Check the argument regions before taking any facts from the callee.
// Offsets are saved once. Every pair involving a writer must be disjoint,
// including pairs which do not involve the first formal parameter.
unverified proc proveLoans(e,s,base) uses [lengthName,lengthSlot,parameterRow,writeCount,inputs,extent,env,updateCount,viewOwner,viewOffset,issue,loc,parameter,checked,add,loanGap,lo,hi,inRange,compareReads,interval] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [loc,e] var at = loc[e];
    [] var j = 1;
    [j,inputs,s] while (j<inputs[s]) {
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var w = extent[parameterRow(p)];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [s,i] var q = s*8+i;
            [parameterRow,extent,q] var n = extent[parameterRow(q)];
            [n,updateCount,p,q,viewOwner,env,base,i,j] if (n && (updateCount[p] || updateCount[q]) &&
                viewOwner(env[base+i])==viewOwner(env[base+j])) {
                [viewOffset,env,base,i] var x = viewOffset(env[base+i]);
                [viewOffset,env,base,j] var y = viewOffset(env[base+j]);
                [x,y] if (!x || !y) { [issue,at,parameter,p] issue(at,"update-alias",parameter[p]); }
                [parameterRow,q] var a = parameterRow(q);
                [parameterRow,p] var b = parameterRow(p);
                [lengthName,a,b] if (lengthName[a] || lengthName[b]) {
                    [lengthName,a,env,base,lengthSlot,interval,n] var left = lengthName[a] ? env[base+lengthSlot[a]] : interval(n,0,2);
                    [lengthName,b,env,base,lengthSlot,interval,w] var right = lengthName[b] ? env[base+lengthSlot[b]] : interval(w,0,2);
                    [hi,left,right,compareReads,add,x,at,y,e] if (hi[left] && hi[right] &&
                        !compareReads(add(x,left,0,at),y,"<=",at,e,0) && !compareReads(add(y,right,0,at),x,"<=",at,e,0)) {
                        [issue,at,parameter,p] issue(at,"update-alias",parameter[p]);
                    }
                } else {
                    [checked,add,y,x,at] var gap = checked(add(y,x,-1,at),at);
                    [loanGap,lo,gap,hi,n,w] var apart = loanGap(lo[gap],hi[gap],n,w);
                    // Two directed premises may supply a separating bound
                    // through an intermediate value absent from either slice.
                    [apart] if (apart<0) {
                        [inRange,gap,n,w] if (inRange(gap,n,1048575) || inRange(gap,-1048575,-w)) {
                            [] apart = 1;
                        } else {
                            // Preserve either orientation, including disjunctions.
                            // A pair of single cells can use a known disequality.
                            [n,w] if (n==1 && w==1) {
                                [compareReads,x,y,at,e] apart = compareReads(x,y,"!=",at,e,0);
                            } else {
                                [compareReads,add,x,interval,n,at,y,e,w] apart =
                                    compareReads(add(x,interval(n,0,2),0,at),y,"<=",at,e,0) ||
                                    compareReads(add(y,interval(w,0,2),0,at),x,"<=",at,e,0);
                            }
                        }
                    }
                    [apart] if (apart!=1) { [issue,at,parameter,p] issue(at,"update-alias",parameter[p]); }
                }
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] return 0;
}

// Contract expressions cannot call procedures. Stage every index and
// value before changing any chain, including those of other arguments.
buffer plannedKey[16];
buffer plannedValue[16];
unverified proc applyUpdate(e,s,base) uses [viewOwner,op,eachRecord,formKind,formA,formB,interval,lengthSlot,lengthName,compareValues,checkStore,writeSite,target,child,parameterRow,add,viewOffset,env,updateSize,updateParam,symbolic,updateIndex,updateValue,inRange,extent,issue,updateLine,parameter,varLo,varHi,plannedKey,plannedValue] {
    // readClause stores s*8+j with 0 <= j < 8. Both passes use j.
    [] var k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateIndex,u] var idx = updateIndex[u];
        [op,idx,target] if (op[idx]=="id" && target[idx]) {
            [interval] var marker = interval(0,0,2);
            [env,base,p] var binding = env[base+p%8];
            [viewOwner,binding] if (viewOwner(binding)>=16384) {
                [issue,updateLine,u] issue(updateLine[u],"update-context","each requires local storage");
            }
            [eachRecord,formKind,marker,formA,formB,env,base,lengthSlot,target,idx,u] eachRecord(
                formKind[marker,1],formA[marker,1],formB[marker,1],"each",env[base+lengthSlot[target[idx]]],u);
            [checkStore,writeSite,e,marker,target,child,p,viewOffset,binding] return checkStore(
                writeSite[e],marker,e,target[child[e*8+p%8]],viewOffset(binding),binding);
        }
        [symbolic,updateIndex,u,base] var x = symbolic(updateIndex[u],base,0);
        [parameterRow,p] var d = parameterRow(p);
        [lengthName,d,inRange,x,compareValues,env,base,lengthSlot,updateLine,u,extent] if (lengthName[d] ?
            !inRange(x,0,1048575) || !compareValues(x,env[base+lengthSlot[d]],1,updateLine[u],0,0) :
            !inRange(x,0,extent[d]-1)) {
            [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-index",parameter[p]);
        }
        [symbolic,updateValue,u,base] var v = symbolic(updateValue[u],base,0);
        [parameterRow,inRange,v,varLo,p,varHi] if (!inRange(v,varLo[parameterRow(p)],varHi[parameterRow(p)])) { [issue,updateLine,u,parameter,p] issue(updateLine[u],"update-value",parameter[p]); }
        [plannedKey,k,base,add,viewOffset,env,p,x,updateLine,u] plannedKey[k] =
            base ? add(viewOffset(env[base+p%8]),x,0,updateLine[u]) : x;
        [plannedValue,k,v] plannedValue[k] = v;
        [k] k = k+1;
    }
    // With base zero the caller only needs the staged entry expressions.
    [] k = 0;
    [base,k,updateSize,s] while (base && k<updateSize[s]) {
        [updateParam,s,k] var j = updateParam[s*16+k]%8;
        [checkStore,writeSite,e,plannedValue,k,target,child,j,plannedKey,env,base] checkStore(
            writeSite[e],plannedValue[k],e,target[child[e*8+j]],plannedKey[k],env[base+j]);
        [k] k = k+1;
    }
    [] return 0;
}

// A whole-slice update has one induction variable and one source cell.
// No other reads or calls can refer to an already updated prefix.
intent EachInput<i64>(kind:string, owner:-9223372036854775808..9223372036854775807, required:0..65535,
                 indexKind:string, indexName:-9223372036854775808..9223372036854775807, eachName:0..65535) -> -1..1 {
    uses [];
    ensures result==(kind=="at" ? (owner==required && indexKind=="id" && indexName==eachName ? 1 : -1) :
        kind=="id" || kind=="call" || kind=="text" || kind=="span" || kind=="slice" ? -1 : 0);
}
proc eachInput implements EachInput {
    [kind] if (kind=="at") {
        [owner,required,indexKind,indexName,eachName] return owner==required && indexKind=="id" && indexName==eachName ? 1 : -1;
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
                  tag:1..65535, sizeRow:33..32767, updateId:16..22543) -> 0..0 {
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

// A full argument list cannot omit the implicit destination of a
// heap builder. Only its initializing expression can omit one slot.
intent CallArity(owned:0..11271, supplied:0..8, required:0..8,
        heap:0..1048576, rootId:0..262143, expr:1..262143) -> string {
    uses [];
    ensures result==(supplied==required ? (owned==0 ? "" : "heap-context") :
        heap!=0 && rootId==expr && supplied+1==required ? "" : "arity");
}
proc callArity implements CallArity {
    [supplied,required] if (supplied==required) { [owned] return owned!=0 ? "heap-context" : ""; }
    [heap,rootId,expr,supplied,required] return heap!=0 && rootId==expr && supplied+1==required ? "" : "arity";
}

// The first update index of a whole-slice contract is the identifier
// each, tagged with its destination. Ordinary index names have no
// destination. An unrelated view must not inherit the restriction.
intent EachForward<i64>(kind:string, marker:-9223372036854775808..9223372036854775807,
        formal:16392..27655, actual:1..28168) -> 0..1 {
    uses [];
    ensures result==(kind=="id" && marker==formal && actual>=16384 ? 1 : 0);
}
proc eachForward implements EachForward {
    [actual,kind,marker,formal] return actual>16383 && kind=="id" && marker==formal ? 1 : 0;
}

// The actual and formal dynamic views must use the same length slot.
// Reading a whole dynamic parameter requires an explicit slice.
intent NamedView(kind:string, descriptor:0..28168, named:0..1, requested:0..65535,
        actual:0..65535, width:0..2097152) -> -1..2097152 {
    uses [];
    ensures result==(named!=(requested==0 ? 0 : 1) || kind=="id" && descriptor>=16384 && actual!=0 ?
        -1 : descriptor>=16384 && actual!=0 ? 1024 : width);
}
proc namedView implements NamedView {
    [named,requested] if (named!=(requested==0 ? 0 : 1)) { [] return -1; }
    [descriptor,actual] if (descriptor>=16384 && actual!=0) { [kind] return kind=="id" ? -1 : 1024; }
    [width] return width;
}

// Resolve a global typed buffer descriptor for an effectful procedure.
intent GlobalBuffer(ctx:-65536..45087, el:0..65535, gb:0..512, ext:0..2097152) -> 0..28168 {
    uses [];
    ensures result == (ctx< -1 && el>0 && gb>0 && ext>0 ? 27656+gb : 0);
}
fn globalBuffer implements GlobalBuffer {
    return [ctx,el,gb,ext] = ctx< -1 && el>0 && gb>0 && ext>0 ? 27656+gb : 0;
}

// Check whether a variant-returning call feeds a matching typed local.
intent VariantHandled(site:0..16383, rhsSite:0..262143, e:1..262143,
        act:string, vUnit:0..65535, oUnit:0..65535, hasVar:0..4096) -> 0..1 {
    uses [];
    ensures result == (hasVar==0 || site>0 && rhsSite==e && act=="var" && vUnit==oUnit ? 1 : 0);
}
fn variantHandled implements VariantHandled {
    return [hasVar,site,rhsSite,e,act,vUnit,oUnit] = hasVar==0 || site>0 && rhsSite==e && act=="var" && vUnit==oUnit ? 1 : 0;
}

// A fixed-length view is read-only unless its intent declares an update.
// Parameter declarations use rows 16392..24583, disjoint from statement IDs.
buffer updateSize[1409]: 0..16;
buffer updateCount[11272]: 0..16;
buffer updateIndex[22544]: 0..262143;
buffer writeCount[1409]: 0..8;
buffer viewCells[1409];

// Every named expression checks its direct statement edge once. Calls
// additionally require the callee's intent. An array argument must name
// storage even if its contents happen to be scalar constants.
unverified proc bindName(e,f,ctx,expected) uses [viewWindow,builtinCallErr,builtin,builtinNames,len,recordIndexBad,globalBuffer,variantHandled,effectList,bufIndex,eachForward,updateIndex,updateCount,callArity,namedView,mRecordSymbol,realCast,outUnit,varUnit,action,mVariantName,mVariantAccess,mRecords,heapResult,writeRoot,rhs,heapCells,eachInput,parameter,lengthSlot,mCatalogName,op,val,loc,issue,beginExpression,wide,spec,orderedUse,strings,fnIndex,referenceScope,arity,nodeCount,flowScope,slot,retSlot,localIndex,local,nameSlots,has,nodeDeps,referenceMark,uses,intentName,count,target,referenceView,declSlot,viewFault,accessState,extent,child,lengthName,viewSlot,bindName,bindWriteCall,loanFault,varLo,varHi,indexUnit,graphTag,byte,operatorType] {
    [op,e] var k = op[e];
    [val,e] var name = val[e];
    [loc,e] var at = loc[e];
    [e] var e8 = e*8;
    [arity,f] var af = arity[f];
    // A borrowed view is checked before entering its index. All other
    // operands are classified once, including operators and literals.
    [k,op,child,e8] var named = k=="slice" && op[child[e8+1]]=="id";
    // Negative expected values are restricted to the entry element
    // expression of a whole-slice update. The binder has the first
    // local slot, just as in the matching implementation.
    [expected] var mapping = expected<0 ? -expected : 0;
    [mapping] if (mapping) {
        [child,e8] var idx = child[e8];
        [eachInput,k,name,parameter,mapping,op,idx,val] var leaf = eachInput(k,name,
            parameter[mapping-16384],op[idx],val[idx],"each");
        [leaf] if (leaf) {
            [slot,e,mapping] slot[e] = mapping%8;
            [slot,idx,af] slot[idx] = af;
            [target,e,mapping] target[e] = mapping;
            [leaf,issue,at] return leaf<0 && issue(at,"update-element","expected entry value at each");
        }
        [] expected = 0;
    }
    [] var form = 1;
    [spec,f] var sf = spec[f];
    [expected] if (expected) {
        [k,issue,at] if (k!="id" && k!="slice" && issue(at,"array-argument","name required")) {}
    } else {
        [k,beginExpression,name,wide,sf,orderedUse,f,strings] form = beginExpression(k,name,wide[sf],orderedUse[f,1],strings[0,1],strings[1,1]);
    }
    [form] if (!form) { [] return 0; }
    [form,issue,at,name] if (form<0 && issue(at,form==-1 ? "range" : "slice-context",form==-1 ? "i32" : name)) {}
    [] var g = 0;
    [] var sg = 0;
    [] var d = 0;
    [form] if (form==1) {
        [effectList,sf] var el = effectList[sf];
        [] var err = "";
        [k] if (k=="call") {
            [ctx,fnIndex,name,issue,at] g = !ctx || ctx==-1 ? issue(at,"contract",name) : fnIndex[name];
        } else {
            [slot,e,ctx,name,retSlot,af,nodeCount,f,localIndex,local,referenceScope,flowScope,expected,nameSlots] slot[e] =
                ctx==-1 && name=="result" ? retSlot(af,nodeCount[f]) :
                localIndex(local[f*64,64],referenceScope(ctx,af,nodeCount[f],flowScope[0],!expected),name,nameSlots[name/2]);
        }
        [ctx,has,nodeDeps,name,at,referenceMark,k,slot,e] if (ctx && ctx!=-1 && has(ctx<0 ? -1-ctx : nodeDeps[ctx],name,at,referenceMark(ctx,k=="call",slot[e]),0)) {}
        [g] if (g) {
            [writeRoot] var site=writeRoot[0];
            [spec,g] sg = spec[g];
            [has,uses,sf,intentName,sg,at] has(uses[sf],intentName[sg],at,sg,1);
            [outUnit,sg] var ou = outUnit[sg];
            [mRecords,ou,byte,variantHandled,site,rhs,e,action,varUnit,issue,at,name] if (ou && byte(ou,0)==64 &&
                    !variantHandled(site,rhs[site],e,action[site],varUnit[site],ou,mRecords["@variant"]) && issue(at,"variant-unhandled",name)) {}
            [mRecords,mRecordSymbol,name,target,e,issue,at] if (mRecords["@result"] && mRecords[mRecordSymbol(name,"@whole",0)] && target[e]!= -1 && issue(at,"record-result-context",name)) {}
            [callArity,heapResult,sg,count,e,arity,g,heapCells,site,rhs] err =
                callArity(heapResult[sg],count[e],arity[g],heapCells[site],rhs[site],e);
            [target,e,g] target[e] = g;
        } else { [k] if (k=="call") {
            [ctx,el,builtinNames,builtin,name,len] var ba = ctx< -1 && el && builtinNames[0] ? builtin(name,len(name),builtinNames) : -1;
            [ba,has,el,name,at,builtinCallErr,mCatalogName,count,e] err = builtinCallErr(ba,mCatalogName[name],count[e],ba>=0 && has(el,name,at,1,0));
        } else {
            [slot,e] var se = slot[e];
            [se] if (se<0) {
                [globalBuffer,ctx,el,bufIndex,name,extent] d = globalBuffer(ctx,el,bufIndex[name],extent[27656+bufIndex[name]]);
                [d,issue,at,name,has,el] if ((!d && issue(at,"unknown-value",name)) || has(el,name,at,1,0)) {}
                [slot,e] slot[e] = 63;
                [] se = 0;
            } else {
                [mRecords,se,af] if (mRecords["@variant"] && se<af) {
                    [sf,se] var pos=sf*8+se;
                    [mRecords,pos] var shape=mRecords[65536+pos];
                    [shape,mRecords,mVariantName,mVariantAccess,ctx,pos,k,target,e,issue,at,name] if (shape%16==2 &&
                            mRecords[mVariantName(shape/16)] && !mVariantAccess(ctx,pos,k=="id" ? target[e] : 0,k=="id") && issue(at,"variant-access",name)) {}
                }
                [referenceView,ctx,af,se,declSlot] d = referenceView(ctx,af,se,declSlot[se]);
            }
            [k,target,e,recordIndexBad,d,mRecords,issue,at,name] if (recordIndexBad(k=="at",target[e],d<16384 ? mRecords[76808+d]%65536 : 0) && issue(at,"record-index",name)) {}
            [target,e,d] target[e] = d;
            [viewFault,k,d,accessState,se,namedView,named,lengthName,expected,extent,viewWindow,val,child,e8] err =
                viewFault(k,d,accessState[se],namedView(k,d,named,lengthName[expected],lengthName[d],extent[d]),
                          extent[expected],viewWindow(k,named,val[child[e8+1]],extent[d]));
            [k,op,child,e8,lengthName,d] if (k=="at" && (op[child[e8]]!="num" || lengthName[d])) { [orderedUse,f] orderedUse[f] = 1; }
        } }
        [err,issue,at,name] if (err!="" && issue(at,err,name)) {}
    }
    // Bind a named width just like the scalar argument it refers to.
    // Literal widths carry no dependency. A call may publish
    // writes only after all of its arguments have been checked.
    [] var j = 0;
    [] var bits = 0;
    [j,count,e,k,named] while (j<count[e]-(k=="slice" && !named)) {
        [g,viewSlot,sg,j,extent,mapping] var param = g ? viewSlot(sg,j,extent[16384+sg*8+j]) : -mapping;
        [child,e8,j] var argNode = child[e8+j];
        [bits,bindName,argNode,f,ctx,param] bits = bits*2+bindName(argNode,f,ctx,param);
        [param,lengthName] if (param>0 && lengthName[param]) {
            [child,e8,lengthSlot,param] var sizeExpr = child[e8+lengthSlot[param]];
            [child,argNode] var width = child[argNode*8+1];
            [op,sizeExpr,slot,width,issue,loc,val] if ((op[sizeExpr]!="id" || slot[sizeExpr]!=slot[width]) && issue(loc[width],"slice-length",val[width])) {}
            // Only a named array can have an each clause. Inspect its
            // bound marker after checking the actual argument and width.
            [updateCount,param,eachForward,op,updateIndex,sg,target,argNode,issue,at] if (updateCount[param-16384] &&
                eachForward(op[updateIndex[sg*16]],target[updateIndex[sg*16]],param,target[argNode]) && issue(at,"update-context","each requires local storage")) {}
        }
        [bits,form,issue,at,name] if (bits && form==1 && issue(at,"type",name)) {}
        [j] j = j+1;
    }
    [g] if (g) { [bindWriteCall,e,sg] return bindWriteCall(e,sg); }
    [expected] if (expected) {
        [loanFault,varLo,varHi,indexUnit,d,expected] var invalid =
            loanFault(varLo[d],varHi[d],varLo[expected],varHi[expected],indexUnit[d],indexUnit[expected]);
        [invalid,issue,at,name] if (invalid!="" && issue(at,invalid,name)) {}
    }
    [form] if (form==1) { [] return 0; }
    [operatorType,k,realCast,graphTag,j,bits] var category = operatorType(k=="neg" ? 6 : realCast(k) ? 7 : graphTag(k),j,bits);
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
unverified proc proveWindow(e,frame) uses [heapCells,op,target,val,child,symbolic,inRange,refine,copyVal,fullWindow,sliceLimit,extent,issue,loc,lengthName,env,lengthSlot,add,interval,compareValues,orderCount,opaque,formRow,formKind,formA,formB,windowPrefix,lo,hi,windowNeed,windowRoom,arithmeticTerm,windowSource,narrow] {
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
    [orderCount,opaque,start,n,windowSource,lo,hi,cells,limit] if (orderCount[0] && (opaque[start] || opaque[n]) &&
        windowSource(lo[start],hi[start],lo[n],hi[n],cells,limit)) {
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

// Each contract has at most 16 exact writes. Count both the individual
// clauses and the distinct borrowed parameters that they may modify.
buffer remainingWrites[9];
buffer updateParam[22544];
buffer updateValue[22544];
buffer updateLine[22544];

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
buffer writeSite[262144];

// Check the argument regions before taking any facts from the callee.
// Offsets are saved once. Every pair involving a writer must be disjoint,
// including pairs which do not involve the first formal parameter.
unverified proc proveLoans(e,s,base) uses [lengthName,lengthSlot,parameterRow,writeCount,inputs,extent,env,updateCount,loanOffsets,nextLoanPair,issue,loc,parameter,checked,add,sliceGap,lo,hi,inRange,compareReads,interval] {
    [writeCount,s] if (!writeCount[s]) { [] return 0; }
    [loc,e] var at = loc[e];
    [] var pair = 8;
    [pair,inputs,s] while (pair<inputs[s]*8) {
        [s,pair] var p = s*8+pair/8;
        [s,pair] var q = s*8+pair%8;
        [parameterRow,extent,p] var w = extent[parameterRow(p)];
        [parameterRow,extent,q] var n = extent[parameterRow(q)];
        [loanOffsets,n,w,updateCount,q,p,env,base,pair] var offsets = loanOffsets(
            n,w,updateCount[q],updateCount[p],env[base+pair%8],env[base+pair/8]);
        [offsets] if (offsets) {
            [offsets] if (offsets<0) { [issue,at,parameter,p] issue(at,"update-alias",parameter[p]); }
            [offsets] var x = offsets/32768;
            [offsets] var y = offsets%32768;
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
                [sliceGap,lo,gap,hi,n,w] var apart = sliceGap(lo[gap],hi[gap],n,w);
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
        [nextLoanPair,pair] pair = nextLoanPair(pair%8,pair/8);
    }
    [] return 0;
}

// Contract expressions cannot call procedures. Stage every index and
// value before changing any chain, including those of other arguments.
buffer plannedKey[16];
buffer plannedValue[16];
unverified proc applyUpdate(e,s,base) uses [viewOwner,op,eachRecord,formKind,formA,formB,interval,lengthSlot,lengthName,compareValues,checkStore,writeSite,target,child,childEdge,parameterRow,add,viewOffset,env,updateSize,updateSlot,updateParam,symbolic,updateIndex,updateValue,inRange,extent,issue,updateLine,parameter,varLo,varHi,stageWrite,plannedKey,plannedValue] {
    // A definition stops after staging. A call publishes the same slots
    // in order, only after every right hand side has seen the entry state.
    [updateSize,s] var total = updateSize[s];
    [] var pass = 0;
    [pass,total] while (pass<2*total) {
        [updateSlot,s,pass,total] var u = updateSlot(s,pass,total);
        [u] var k = u%16;
        [parameterRow,updateParam,u] var d = parameterRow(updateParam[u]);
        [pass,total] if (pass<total) {
            [updateIndex,u] var idx = updateIndex[u];
            [op,idx,target] if (op[idx]=="id" && target[idx]) {
                [interval] var marker = interval(0,0,2);
                [env,base,d] var binding = env[base+d%8];
                [viewOwner,binding] if (viewOwner(binding)>=16384) {
                    [issue,updateLine,u] issue(updateLine[u],"update-context","each requires local storage");
                }
                [eachRecord,formKind,marker,formA,formB,env,base,lengthSlot,target,idx,u] eachRecord(
                    formKind[marker,1],formA[marker,1],formB[marker,1],"each",env[base+lengthSlot[target[idx]]],u);
                [checkStore,writeSite,e,marker,target,child,childEdge,d,viewOffset,binding] return checkStore(
                    writeSite[e],marker,e,target[child[childEdge(e,d%8)]],viewOffset(binding),binding);
            }
            [symbolic,idx,base] var x = symbolic(idx,base,0);
            [lengthName,d,inRange,x,compareValues,env,base,lengthSlot,updateLine,u,extent] if (lengthName[d] ?
                !inRange(x,0,1048575) || !compareValues(x,env[base+lengthSlot[d]],1,updateLine[u],0,0) :
                !inRange(x,0,extent[d]-1)) {
                [issue,updateLine,u,parameter,d] issue(updateLine[u],"update-index",parameter[d-16384]);
            }
            [symbolic,updateValue,u,base] var v = symbolic(updateValue[u],base,0);
            [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) { [issue,updateLine,u,parameter,d] issue(updateLine[u],"update-value",parameter[d-16384]); }
            [stageWrite,plannedKey,plannedValue,k,total,base,add,viewOffset,env,d,x,updateLine,u,v] pass =
                stageWrite(plannedKey,plannedValue,k,total,base,base ? add(viewOffset(env[base+d%8]),x,0,updateLine[u]) : x,v);
        } else {
            [checkStore,writeSite,e,plannedValue,k,target,child,childEdge,d,plannedKey,env,base] checkStore(
                writeSite[e],plannedValue[k],e,target[child[childEdge(e,d%8)]],plannedKey[k],env[base+d%8]);
            [pass] pass = pass+1;
        }
    }
    [] return 0;
}

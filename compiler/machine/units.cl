// Optional nominal units are part of the contract. A plain integer value
// has unit 0. Only integer literals can adapt to their expected unit.
// This marker cannot be spelled as a nominal unit. Only checked code
// using strings needs the corresponding C declarations and cache keys.
// Field 1 bounds literal handles for concrete byte reads and guard trials.
// Field 2 requests the copying helper for checked text ranges.
buffer strings[3];
// Slot zero requests the value helper for the generated translation
// unit. A positive slot marks only bodies that need the new layout.
buffer ownedText[1025];
buffer paramUnit[8200];
buffer outUnit[1025];
buffer declaredUnit[32800];
buffer nodeUnit[32800];
buffer varUnit[24584];
buffer indexUnit[24584];

// Only normalized names reach the text parser. The checked rule handles
// literals, compatible names and cancellation before any text is copied.
unverified proc unitPair(a,b,mode,at) uses [mRecords,mVariantPair,byte,unitRule,issue,factorState,concreteUnit,parseFactors,canonicalUnit] {
    [mRecords,mVariantPair,a,b,mode,byte] if (mRecords["@variant"] &&
            !mVariantPair(a,b,mode,a>0 && a<65536 && byte(a,0)==64 || b>0 && b<65536 && byte(b,0)==64)) {
        [issue,at] issue(at,"variant-type","expected matching constructor");
    }
    [unitRule,a,b,mode] var tag = unitRule(a,b,mode,"$string");
    [tag] if (tag==-3) { [issue,at] issue(at,"type","string"); }
    [tag] if (tag==-1) { [issue,at,b,a] issue(at,"unit-mismatch",b ? b : a); }
    [tag] if (tag!=-2) { [tag] return tag; }
    [factorState] factorState[0] = 0;
    [concreteUnit,a] if (concreteUnit(a)) { [parseFactors,a,at] parseFactors(a,1,at); }
    [parseFactors,b,mode,at] parseFactors(b,mode,at);
    [canonicalUnit,at] return canonicalUnit(at);
}
unverified proc measure(e,f) uses [factorState,parseFactors,exponent,realRootUnit,canonicalUnit,realCast,mRecords,mVariantName,mVariantMember,byte,realSpelling,strings,ownedText,extent,stringRule,issue,op,loc,val,outUnit,spec,slot,arity,paramUnit,target,varUnit,nodeUnit,child,indexUnit,unitPair,measure,count,concreteUnit] {
    [realSpelling,op,e] var k = realSpelling(op[e]);
    [loc,e] var at = loc[e];
    [k] if (k=="text") { [] return "$string"; }
    // The target of a nominal literal is its unit. A plain number can
    // still adapt to the surrounding unit, including in old graphs.
    [target,e] var d = target[e];
    [k] if (k=="num") { [d] return d ? d : 65536; }
    [k] if (k=="call") {
        // A checked reserve guard repeats the declaration's operands.
        [d] if (!d) { [] return 0; }
        [spec,d] var s = spec[d];
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [child,e,j] var argExpr = child[e*8+j];
            [unitPair,paramUnit,s,j,measure,argExpr,f,loc] unitPair(paramUnit[s*8+j],measure(argExpr,f),0,loc[argExpr]);
            [j] j = j+1;
        }
        [j,arity,d] if (j<arity[d]) { [paramUnit,s,j] return paramUnit[s*8+j]; }
        [outUnit,s] var resultType = outUnit[s];
        [resultType] if (resultType=="$string") { [ownedText,f] ownedText[f] = 1; }
        [resultType] return resultType;
    }
    // Only the two projections built by the adjacent handler may
    // unpack a return word. Their input is a checked producer binding.
    [d,k] if (d && (k=="/" || k=="-")) {
        [k,mRecords,mVariantMember,d] return k=="/" ? mRecords[mVariantMember(d,"#")] : 0;
    }
    // Identifiers and text views resolve their source from the same binding.
    [k,measure,child,e,f] var a = k=="id" ? 0 : measure(child[e*8],f);
    [k,extent,d] if (k=="id" || k=="span" || k=="at" && !extent[d]) {
        [slot,e] var idx = slot[e];
        [val,e,outUnit,spec,f,idx,arity,paramUnit,d,varUnit,nodeUnit] var source =
            val[e]=="result" ? outUnit[spec[f]] : idx<arity[f] ? paramUnit[spec[f]*8+idx] :
            d ? varUnit[d] : nodeUnit[f*32+idx-arity[f]];
        [k] if (k=="id") { [source] return source; }
        [source] if (source!="$string") { [issue,at,val,e] issue(at,"type",val[e]); }
        [unitPair,a,at] unitPair(0,a,0,at);
        [k] if (k=="span") {
            [unitPair,measure,child,e,f,at] unitPair(0,measure(child[e*8+1],f),0,at);
            [strings] strings[2] = 1;
            [ownedText,f] ownedText[f] = 1;
            [source] return source;
        }
        [] return 0;
    }
    [a,byte,k,mRecords] if (mRecords["@variant"] && a>0 && a<65536 && byte(a,0)==64 && k!="==" && k!="!=") {
        [issue,at,k] issue(at,"variant-type",k);
    }
    [k] if (k=="at" || k=="slice") {
        [unitPair,indexUnit,d,a,at] unitPair(indexUnit[d],a,0,at);
        [varUnit,d] return varUnit[d];
    }
    [k] if (k=="#") {
        [a,issue,at,k] return a=="$string" ? 0 : issue(at,"type",k);
    }
    [k,realCast] if (k=="neg" || k=="!" || realCast(k)) {
        [a] if (a=="$string") { [issue,at,k] issue(at,"type",k); }
        [k,concreteUnit,a] if (k=="sqrt" && concreteUnit(a)) {
            [factorState] factorState[0]=0;
            [parseFactors,a,at] parseFactors(a,1,at);
            [] var pos=0;
            [pos,factorState] while (pos<factorState[0]) {
                [exponent,pos,realRootUnit] var reduced=realRootUnit(exponent[pos]);
                [reduced] if (reduced==17) { [issue,at,a] issue(at,"sqrt-unit",a); }
                [exponent,pos,reduced] exponent[pos]=reduced;
                [pos] pos=pos+1;
            }
            [canonicalUnit,at] return canonicalUnit(at);
        }
        [a] return a;
    }
    [measure,child,e,f] var b = measure(child[e*8+1],f);
    [k,d] if (k=="+" && d) {
        [unitPair,b,at] unitPair(0,b,0,at);
        [mVariantName,d] return mVariantName(d);
    }
    [k] if (k=="?:") {
        [unitPair,b,measure,child,e,f,at] return unitPair(b,measure(child[e*8+2],f),0,at);
    }
    [stringRule,a,b,k] var textOp = stringRule(a=="$string",b=="$string",k);
    [textOp] if (textOp<0) { [issue,at,k] issue(at,"type",k); }
    [textOp] if (textOp) {
        [slot,e,textOp] slot[e] = textOp;
        [textOp] if (textOp==3) { [ownedText,f] ownedText[f] = 1; [] return "$string"; }
        [] return 0;
    }
    [k] if (k=="*" || k=="/") {
        [unitPair,a,b,k,at] return unitPair(a,b,k=="*" ? 1 : -1,at);
    }
    [unitPair,a,b,at] var merged = unitPair(a,b,0,at);
    [k] if (k=="+" || k=="-" || k=="%") { [concreteUnit,merged] return concreteUnit(merged); }
    [] return 0;
}

unverified proc measureBlock(i,f) uses [heapResult,ownedText,issue,action,measure,rhs,stLine,unitPair,varUnit,lhs,outUnit,spec,invExpr,rankExpr,yes,no,measureBlock,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [measure,rhs,i,f] var u = measure(rhs[i],f);
        [stLine,i] var at = stLine[i];
        [k,u] if (k=="var" && u=="$string") { [ownedText,f] ownedText[f] = 1; }
        [k] if (k=="var") { [unitPair,varUnit,i,u,at] unitPair(varUnit[i],u,0,at); }
        [k] if (k=="set") { [unitPair,measure,lhs,i,f,u,at] unitPair(measure(lhs[i],f),u,0,at); }
        [k,heapResult,spec,f] if (k=="return" && !heapResult[spec[f]]) { [unitPair,outUnit,spec,f,u,at] unitPair(outUnit[spec[f]],u,0,at); }
        [k] if (k=="while") { [measure,invExpr,i,f] measure(invExpr[i],f); [measure,rankExpr,i,f] if (measure(rankExpr[i],f)=="$string") { [issue,at] issue(at,"type","decreases"); } }
        [yes,i] if (yes[i]) { [measureBlock,yes,i,f] measureBlock(yes[i],f); }
        [no,i] if (no[i]) { [measureBlock,no,i,f] measureBlock(no[i],f); }
        [after,i] i = after[i];
    }
    [] return 0;
}
// Integer, binary64 and binary32 have tags 0, 1 and 2. Tag floating
// operations once so the proof and native paths see the same precision.
unverified proc classifyNode(e,f) uses [realExpr,realResultKind,realSpelling,realCast,op,loc,val,realText,spec,target,count,child,classify,parameterRow,extent,realVar,realOutLow,issue,slot,arity,realNode,realRename,operatorClass,byte] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [k] if (k=="text") { [] return 0; }
    [k] if (k=="num") { [realText,e] return realText[e]!=0; }
    [k] if (k=="call") {
        [target,e] if (!target[e]) { [] return 0; }
        [spec,target,e] var s = spec[target[e]];
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [child,e,j] var argExpr = child[e*8+j];
            [classify,argExpr,f,realVar,parameterRow,s,j] if (classify(argExpr,f)!=realVar[parameterRow(s*8+j)]) {
                [issue,loc,argExpr,realVar,parameterRow,s,j,realExpr] issue(loc[argExpr],"type",
                    realVar[parameterRow(s*8+j)]==2 || realExpr[argExpr]==2 ? "f32 argument" : "f64 argument");
            }
            [j] j = j+1;
        }
        [j,arity,target,e] if (j<arity[target[e]]) { [realVar,parameterRow,s,j] return realVar[parameterRow(s*8+j)]; }
        [realResultKind,realOutLow,s] return realResultKind(realOutLow[s]);
    }
    [k,classify,child,e,f] var a = k=="id" ? 0 : classify(child[e*8],f);
    [k] if (k=="id" || k=="at" || k=="slice" || k=="span") {
        [a] if (a) { [issue,at,a] issue(at,"type",a==2 ? "f32 index" : "f64 index"); }
        [k,classify,child,e,f] if (k=="span" && classify(child[e*8+1],f)) { [issue,at] issue(at,"type","f64 index"); }
        [k,extent,target,e] if (k=="span" || k=="at" && !extent[target[e]]) { [] return 0; }
        [k] if (k!="id") { [realVar,target,e] return realVar[target[e]]; }
        [slot,e] var idx = slot[e];
        [realResultKind,val,e,realOutLow,spec,f,idx,arity,realVar,parameterRow,target,realNode] return
            val[e]=="result" ? realResultKind(realOutLow[spec[f]]) : idx<arity[f] ? realVar[parameterRow(spec[f]*8+idx)] :
            target[e] ? realVar[target[e]] : realNode[f*32+idx-arity[f]];
    }
    [realCast,k] var cast=realCast(k);
    [cast] if (cast) {
        [cast,a] if (cast==19 && a==2) { [] return 0; }
        [cast,a] if (cast==20 && !a) { [] return 2; }
        [cast,a] if ((cast==17 || cast==18) && a==2) { [op,e] op[e]="s:sqrt"; [] return 2; }
        [cast,a] if (cast==17 && a==1) { [] return 1; }
        [cast,a] if (cast==7 && a!=0) { [] return 0; }
        [cast,a] if (cast==6 && !a) { [] return 1; }
        [cast,a] if ((cast==6 || cast==10) && a==2) { [op,e] op[e]="s:f64"; [] return 1; }
        [cast,a] if (cast==8 && a==1) { [] return 2; }
        [cast,a] if ((cast==8 || cast==9) && !a) { [op,e] op[e]="i:f32"; [] return 2; }
        [issue,at,k] return issue(at,"type",k);
    }
    [k] if (k=="#") { [] return 0; }
    [k] if (k=="!") {
        [a] if (a) { [issue,at,k] issue(at,"type",k); }
        [] return 0;
    }
    // Negation has one operand, which stands for both sides below.
    [k,a,classify,child,e,f] var b = k=="neg" || k=="fneg" || k=="sneg" ? a : classify(child[e*8+1],f);
    [k] if (k=="?:") {
        [classify,child,e,f] var c = classify(child[e*8+2],f);
        [a,b,c] if (a || b!=c) { [issue,at,a,b,c] issue(at,"type",a==2 || b==2 || c==2 ? "f32 operand" : "f64 operand"); }
        [b] return b;
    }
    [a,b] if (a!=b) { [issue,at,a,b] issue(at,"type",a==2 || b==2 ? "f32 operand" : "f64 operand"); }
    [a] if (!a) { [] return 0; }
    [operatorClass,byte,k] if (operatorClass(byte(k,0),byte(k,1))==3) { [] return 0; }
    [realRename,realSpelling,k,a] var renamed = realRename(realSpelling(k),a);
    [renamed] if (renamed=="") { [issue,at,k] issue(at,"type",k); }
    [op,e,renamed] op[e] = renamed;
    [a] return a;
}
unverified proc classify(e,f) uses [realUse,classifyNode,realExpr,wide,spec,issue,loc] {
    [classifyNode,e,f] var kind = classifyNode(e,f);
    [kind,wide,spec,f] if (kind && !wide[spec[f]]) { [issue,loc,e] issue(loc[e],"f64-width","i64 intent required"); }
    [kind] if (kind) { [realUse,f] realUse[f] = 1; }
    [realExpr,e,kind] realExpr[e] = kind;
    [kind] return kind;
}
unverified proc classifyBlock(i,f) uses [varLo,varHi,realLocal,realResultKind,op,val,heapResult,mEnumIndex,varUnit,lengthName,lengthSlot,parameterRow,action,classify,rhs,stLine,realTyped,realVar,lhs,realOutLow,spec,invExpr,rankExpr,issue,yes,no,classifyBlock,after,wide] {
    [i] while (i) {
        [action,i] var k = action[i];
        [classify,rhs,i,f] var kind = classify(rhs[i],f);
        [stLine,i] var at = stLine[i];
        [k] if (k=="var") {
            // A subnormal binary64 key can fit the integer capacity range.
            // Consult the bound parameter's kind before using it as a length.
            [lengthName,i,realVar,parameterRow,spec,f,lengthSlot] if (lengthName[i] && realVar[parameterRow(spec[f]*8+lengthSlot[i])]) {
                [issue,at] issue(at,"type","f64 length");
            }
            // Zero-initialized storage has a unique positive zero in both formats.
            [realVar,i,kind,op,rhs,val] if (realVar[i]==2 && kind==1 && op[rhs[i]]=="num" && !val[rhs[i]]) { [] kind=2; }
            [realTyped,i,realVar,kind] if (realTyped[i] && realVar[i]!=kind) {
                [issue,at,realVar,i,kind] issue(at,"type",realVar[i]==2 || kind==2 ? "f32 value" : "f64 value");
            }
            [realVar,i,wide,spec,f] if (realVar[i] && !wide[spec[f]]) { [issue,at] issue(at,"f64-width","i64 intent required"); }
            [kind,mEnumIndex,varUnit,i] if (kind && mEnumIndex[varUnit[i]]) { [issue,at,varUnit,i] issue(at,"enum-range",varUnit[i]); }
            [kind,realTyped,i] if (kind && !realTyped[i]) {
                [realLocal,kind,varLo,i,varHi] realLocal(kind,varLo[i,1],varHi[i,1]);
            }
            [realVar,i,kind] realVar[i] = kind;
        }
        [k,classify,lhs,i,f,kind] if (k=="set" && classify(lhs[i],f)!=kind) { [issue,at,kind] issue(at,"type",kind==2 ? "f32 value" : "f64 value"); }
        [k,heapResult,realOutLow,spec,f,kind,realResultKind] if (k=="return" && !heapResult[spec[f]] && realResultKind(realOutLow[spec[f]])!=kind) { [issue,at,kind] issue(at,"type",kind==2 ? "f32 value" : "f64 value"); }
        [k,kind] if ((k=="if" || k=="while") && kind) { [issue,at] issue(at,"type","f64 value"); }
        [k] if (k=="while") {
            [classify,invExpr,i,f] classify(invExpr[i],f);
            [classify,rankExpr,i,f] if (classify(rankExpr[i],f)) { [issue,at] issue(at,"type","decreases"); }
        }
        [yes,i] if (yes[i]) { [classifyBlock,yes,i,f] classifyBlock(yes[i],f); }
        [no,i] if (no[i]) { [classifyBlock,no,i,f] classifyBlock(no[i],f); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc classifyFn(f,s) uses [realResultKind,mLive,mEnumIndex,nodeUnit,exempt,wide,fnLine,realUse,arity,pre,classify,post,updateSize,updateParam,updateIndex,updateValue,updateLine,parameterRow,realVar,issue,body,classifyBlock,nodeCount,order,nodeExpr,nodeName,nodeLine,realNode,realOutLow] {
    [] var k = 0;
    [realUse,f] realUse[f] = 0;
    [k,arity,f] while (k<arity[f]) {
        [realVar,parameterRow,s,k] if (realVar[parameterRow(s*8+k)]) { [realUse,f] realUse[f] = 1; }
        [k] k = k+1;
    }
    [realUse,f,realOutLow,s,wide] if ((realUse[f] || realOutLow[s]) && !wide[s]) { [issue,fnLine,f] issue(fnLine[f],"f64-width","i64 intent required"); }
    [pre,s] if (pre[s]) { [classify,pre,s,f] classify(pre[s],f); }
    [] k = 0;
    [k,updateSize,s] while (k<updateSize[s]) {
        [s,k] var u = s*16+k;
        [classify,updateIndex,u,f,updateValue,realVar,parameterRow,updateParam] if (classify(updateIndex[u],f) ||
            classify(updateValue[u],f)!=realVar[parameterRow(updateParam[u])]) {
            [issue,updateLine,u] issue(updateLine[u],"type","f64 value");
        }
        [k] k = k+1;
    }
    [body,f] if (body[f]) { [classifyBlock,body,f] classifyBlock(body[f],f); }
    [] var j = 0;
    [j,nodeCount,f,body,mLive] while (f>mLive[0] && !body[f] && j<nodeCount[f]) {
        [order,f,j] var i = order[f*32+j];
        [classify,nodeExpr,i,f] var kind = classify(nodeExpr[i],f);
        [nodeName,i,realOutLow,s,kind,realResultKind] if (nodeName[i]=="result" && realResultKind(realOutLow[s])!=kind) { [issue,nodeLine,i,realOutLow,s,kind] issue(nodeLine[i],"type",realOutLow[s]<0 || kind==2 ? "f32 value" : "f64 value"); }
        [kind,mEnumIndex,nodeUnit,i] if (kind && mEnumIndex[nodeUnit[i]]) { [issue,nodeLine,i,nodeUnit] issue(nodeLine[i],"enum-range",nodeUnit[i]); }
        [realNode,i,kind] realNode[i] = kind;
        [j] j = j+1;
    }
    // The contract is last: an ensures may name the classified result.
    [classify,post,s,f] if (classify(post[s],f)) { [issue,fnLine,f] issue(fnLine[f],"type","f64 value"); }
    // An exempt body has no declared kinds for binary64 to be checked against.
    [exempt,f,realUse] if (exempt[f] && realUse[f]) { [issue,fnLine,f] issue(fnLine[f],"type","f64 in unverified definition"); }
    [] return 0;
}
unverified proc checkUnits(f,s) uses [count,eachLoop,eachControl,loopKind,op,slot,target,action,after,yes,rhs,lhs,child,val,updateSize,updateIndex,updateValue,invExpr,rankExpr,stLine,identical,variable,mLive,realVar,parameterRow,classifyFn,ownedText,split,splitSlot,paramUnit,fnLine,issue,pre,post,measure,body,measureBlock,nodeCount,order,nodeExpr,nodeName,unitPair,outUnit,nodeLine,declaredUnit,nodeUnit,concreteUnit] {
    [split,f,splitSlot] if (split[f] && splitSlot[f]>=0) {
        [s,splitSlot,f] var p = s*8+splitSlot[f];
        [paramUnit,p] if (paramUnit[p]=="$string") { [issue,fnLine,f] issue(fnLine[f],"type","split string"); }
        [realVar,parameterRow,p] if (realVar[parameterRow(p)]) { [issue,fnLine,f] issue(fnLine[f],"type","split f64"); }
    }
    [outUnit,s] if (outUnit[s]=="$string") { [ownedText,f] ownedText[f] = 1; }
    [pre,s] if (pre[s]) { [measure,pre,s,f] measure(pre[s],f); }
    [measure,post,s,f] measure(post[s],f);
    [body,f] if (body[f]) {
        [measureBlock,body,f] measureBlock(body[f],f);
        [classifyFn,f,s] classifyFn(f,s);
        [updateIndex,s] var idx = updateIndex[s*16];
        [updateSize,s,op,idx,target] if (!updateSize[s] || op[idx]!="id" || !target[idx]) { [] return 0; }
        // The only paths are initialization, one induction step and
        // exit. The untouched suffix still has its entry values.
        [body,f] var init = body[f];
        [after,init] var loop = after[init];
        [yes,loop] var store = yes[loop];
        [after,store] var step = after[store];
        [after,loop] var end = after[loop];
        [stLine,loop,init] var at = stLine[loop ? loop : init];
        [eachLoop,action,init,loop,store,step,end,variable,op,rhs,val,after] if (!eachLoop(
            action[init],action[loop],action[store],action[step],action[end],
            variable[init]=="each" && op[rhs[init]]=="num" && val[rhs[init]]==0,
            !after[step] && !after[end],op[rhs[end]]=="id" || op[rhs[end]]=="num")) {
            [issue,at] issue(at,"update-coverage","expected each from zero and one store per iteration");
        }
        [rhs,loop] var guard = rhs[loop];
        [child,guard] var cursorId = child[guard*8];
        [child,guard] var limit = child[guard*8+1];
        [invExpr,loop] var inv = invExpr[loop];
        [rankExpr,loop] var rank = rankExpr[loop];
        [rhs,step] var inc = rhs[step];
        [count,guard,inv,rank,inc] if (count[guard]!=2 || count[inv]!=2 || count[rank]!=2 || count[inc]!=2) {
            [issue,at] issue(at,"update-coverage","expected each < length, each <= length and length - each");
        }
        [child,inc] var one = child[inc*8+1];
        [eachControl,op,guard,inv,rank,inc,cursorId,val,limit,slot,idx,identical,child,lhs,step,one] if (!eachControl(
            op[guard],op[inv],op[rank],op[inc],
            op[cursorId]=="id" && val[cursorId]=="each" && op[limit]=="id" && slot[limit]==slot[idx] &&
                identical(cursorId,child[inv*8]) && identical(limit,child[inv*8+1]),
            identical(limit,child[rank*8]) && identical(cursorId,child[rank*8+1]),
            identical(cursorId,lhs[step]) && identical(cursorId,child[inc*8]),
            op[one]=="num" && val[one]==1)) {
            [issue,at] issue(at,"update-coverage","expected each < length and each = each + 1");
        }
        [lhs,store] var dest = lhs[store];
        [op,dest,target,idx,identical,cursorId,child] if (op[dest]!="at" || target[dest]!=target[idx] || !identical(cursorId,child[dest*8])) {
            [issue,stLine,store] issue(stLine[store],"update-index","expected target[each]");
        }
        [identical,updateValue,s,rhs,store] if (!identical(updateValue[s*16],rhs[store])) {
            [issue,stLine,store] issue(stLine[store],"update-value","expected declared element expression");
        }
        // The formula is a contiguous postorder tree. Its only id
        // leaves are each. Link them to the length for contract queries,
        // where the first local slot denotes the not-yet-produced result.
        [idx] var leaf = idx;
        [leaf,updateValue,s] while (leaf<updateValue[s*16]) {
            [leaf] leaf = leaf+1;
            [op,leaf] if (op[leaf]=="id") { [slot,leaf,idx] slot[leaf] = slot[idx]; }
        }
        // The ordinary invariant, rank, arithmetic and write checks
        // still run on an arbitrary iteration, including its store.
        [loopKind,loop] loopKind[loop] = 0;
        [] return 0;
    }
    [] var j = 0;
    [j,nodeCount,f,mLive] while (f>mLive[0] && j<nodeCount[f]) {
        [order,f,j] var i = order[f*32+j];
        [measure,nodeExpr,i,f] var u = measure(nodeExpr[i],f);
        [u] if (u=="$string") { [ownedText,f] ownedText[f] = 1; }
        [nodeName,i] if (nodeName[i]=="result") { [nodeUnit,i,unitPair,outUnit,s,u,nodeLine] nodeUnit[i] = unitPair(outUnit[s],u,0,nodeLine[i]); }
        else {
            [declaredUnit,i] if (declaredUnit[i]) { [unitPair,declaredUnit,i,u,nodeLine] u = unitPair(declaredUnit[i],u,0,nodeLine[i]); }
            [nodeUnit,i,concreteUnit,u] nodeUnit[i] = concreteUnit(u);
        }
        [j] j = j+1;
    }
    [classifyFn,f,s] return classifyFn(f,s);
}

// A normalized unit is a product of sorted named factors, followed by its
// divisors. Only the type checker manipulates them. No runtime conversion.
// Two operands can contain at most 32 distinct factors before cancellation.
buffer atoms[32];
buffer exponent[32];
// Fields 0..5 are the distinct row count, name start, name width,
// next byte, completed names in this input, and exponent in transit.
buffer factorState[6];
unverified proc parseFactors(text,scaleBy,at) uses [beginFactor,factorState,factorSign,scanFactor,nameStep,byte,issue,part,insertFactor,atoms,exponent,precedes] {
    [beginFactor,factorState,factorSign,text,scaleBy] var k = beginFactor(factorState,scaleBy,factorSign(text,0,scaleBy));
    [k] while (k) {
        [scanFactor,factorState,nameStep,byte,text,k] var status = scanFactor(factorState,
            k == 2 ? -2 : nameStep(factorState[2],byte(text,factorState[3]),0));
        [status] if (status<0) {
            [issue,at,status,text] issue(at,status==-2?"unit":"unit-limit",status==-2?text:"unit");
        }
        [status] if (status) {
            [part,text,factorState] var carry = part(text,factorState[1],factorState[2]);
            [] var j = 0;
            [carry] while (carry) {
                [insertFactor,factorState,atoms,j,exponent,carry,precedes] carry = insertFactor(
                    factorState,atoms[j,1],exponent[j,1],j,carry,precedes(atoms[j],carry));
                [j] j = j+1;
            }
            [beginFactor,factorState,factorSign,text,scaleBy] k = beginFactor(factorState,0,factorSign(text,factorState[3],scaleBy));
        }
    }
    [] return 0;
}
unverified proc canonicalUnit(at) uses [factorState,countFactors,exponent,issue,capture,put,atoms,finish,factorCopies] {
    [] var j = 0;
    [] var total = 0;
    [j,factorState] while (j<factorState[0]) {
        [countFactors,total,exponent,j] total = countFactors(total,exponent[j]);
        [total] if (total<0) { [issue,at] issue(at,"unit-limit","unit"); }
        [j] j = j+1;
    }
    [total] if (!total) { [] return 0; }
    [capture] capture();
    [] var side = 1;
    [] var written = 0;
    [side] while (side>=-1) {
        [] j = 0;
        [j,factorState] while (j<factorState[0]) {
            [factorCopies,side,exponent,j] var times = factorCopies(exponent[j],side);
            [times] while (times>0) {
                [side,written] if (side<0 && !written) { [put] put("1"); }
                [side,written] if (side<0 || written) { [put,side] put(side<0 ? "/" : "*"); }
                [put,atoms,j] put(atoms[j]);
                [] written = 1;
                [times] times = times-1;
            }
            [j] j = j+1;
        }
        [side] side = side-2;
    }
    [finish] return finish();
}
// A required graph string starts directly at the name. Optional units
// have a separator. Missing units must not clear a pending factor list.
unverified proc dimension(optional) uses [row,factorState,wire,parseFactors,readWord,need,issue,canonicalUnit,currentToken] {
    [optional,readWord,wire] if (optional && !readWord(wire[0] ? "," : "@")) { [] return 0; }
    [row,currentToken] var at = row(currentToken);
    [factorState] factorState[0] = 0;
    [wire] if (wire[0]) { [parseFactors,readWord,at] parseFactors(readWord(-1),1,at); }
    else {
        [readWord] var k = readWord("1") ? -1 : 1;
        [k] if (k<0) { [need] need("/"); }
        [] var n = 0;
        [k] while (k) {
            [n] n = n+1;
            [n] if (n>16) { [issue,at] issue(at,"unit-limit","unit"); }
            [parseFactors,readWord,k,at] parseFactors(readWord(-2),k,at);
            [readWord] k = readWord("*") ? 1 : readWord("/") ? -1 : 0;
        }
    }
    [canonicalUnit,at] var u = canonicalUnit(at);
    [u] if (!u) { [issue,at] issue(at,"unit","reduces to scalar"); }
    [u] return u;
}

// Storage for effects.cl. Table sizes follow this frontend's declaration limits.
// A direct access belongs to the owning procedure's dependency slot.
// List one record at a time in buffer declaration order. The write pass
// drains listedMode, including cells which were only read.
buffer edgeMode[65536];
buffer listedMode[513];
buffer peakCells[1025];
buffer reached[1409];
buffer pending[1409];

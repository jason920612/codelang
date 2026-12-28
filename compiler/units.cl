// Optional nominal units are part of the contract. A plain integer value
// has unit 0. Only integer literals can adapt to their expected unit.
// This marker cannot be spelled as a nominal unit. Only checked code
// using strings needs the corresponding C declarations and cache keys.
// Field 1 bounds literal handles for concrete byte reads and guard trials.
// Field 2 requests the copying helper for checked text ranges.
buffer strings[3];
// Slot zero requests the value helper for the generated translation
// unit. A positive slot marks only bodies that need the new layout.
buffer ownedText[1409];
buffer paramUnit[11272];
buffer outUnit[1409];
buffer declaredUnit[45088];
buffer nodeUnit[45088];
buffer varUnit[28169];
buffer indexUnit[28169];

// Only normalized names reach the text parser. The checked rule handles
// literals, compatible names and cancellation before any text is copied.
unverified proc unitPair(a,b,mode,at) uses [unitRule,issue,factorState,concreteUnit,parseFactors,canonicalUnit] {
    [unitRule,a,b,mode] var tag = unitRule(a,b,mode,"$string");
    [tag] if (tag==-3) { [issue,at] issue(at,"type","string"); }
    [tag] if (tag==-1) { [issue,at,b,a] issue(at,"unit-mismatch",b ? b : a); }
    [tag] if (tag!=-2) { [tag] return tag; }
    [factorState] factorState[0] = 0;
    [concreteUnit,a] if (concreteUnit(a)) { [parseFactors,a,at] parseFactors(a,1,at); }
    [parseFactors,b,mode,at] parseFactors(b,mode,at);
    [canonicalUnit,at] return canonicalUnit(at);
}
unverified proc measure(e,f) uses [strings,ownedText,extent,stringRule,issue,op,loc,val,outUnit,spec,slot,arity,paramUnit,target,varUnit,nodeUnit,child,indexUnit,unitPair,measure,count,concreteUnit] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [k] if (k=="text") { [] return "$string"; }
    // The target of a nominal literal is its unit. A plain number can
    // still adapt to the surrounding unit, including in old graphs.
    [target,e] var d = target[e];
    [k] if (k=="num") { [d] return d ? d : 65536; }
    [k] if (k=="call") {
        [spec,d] var s = spec[d];
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [child,e,j] var argExpr = child[e*8+j];
            [unitPair,paramUnit,s,j,measure,argExpr,f,loc] unitPair(paramUnit[s*8+j],measure(argExpr,f),0,loc[argExpr]);
            [j] j = j+1;
        }
        [outUnit,s] var resultType = outUnit[s];
        [resultType] if (resultType=="$string") { [ownedText,f] ownedText[f] = 1; }
        [resultType] return resultType;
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
    [k] if (k=="at" || k=="slice") {
        [unitPair,indexUnit,d,a,at] unitPair(indexUnit[d],a,0,at);
        [varUnit,d] return varUnit[d];
    }
    [k] if (k=="#") {
        [a,issue,at,k] return a=="$string" ? 0 : issue(at,"type",k);
    }
    [k] if (k=="neg" || k=="!") {
        [a] if (a=="$string") { [issue,at,k] issue(at,"type",k); }
        [a] return a;
    }
    [measure,child,e,f] var b = measure(child[e*8+1],f);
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

unverified proc measureBlock(i,f) uses [ownedText,issue,action,measure,rhs,stLine,unitPair,varUnit,lhs,outUnit,spec,invExpr,rankExpr,yes,no,measureBlock,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [measure,rhs,i,f] var u = measure(rhs[i],f);
        [stLine,i] var at = stLine[i];
        [k,u] if (k=="var" && u=="$string") { [ownedText,f] ownedText[f] = 1; }
        [k] if (k=="var") { [unitPair,varUnit,i,u,at] unitPair(varUnit[i],u,0,at); }
        [k] if (k=="set") { [unitPair,measure,lhs,i,f,u,at] unitPair(measure(lhs[i],f),u,0,at); }
        [k] if (k=="return") { [unitPair,outUnit,spec,f,u,at] unitPair(outUnit[spec[f]],u,0,at); }
        [k] if (k=="while") { [measure,invExpr,i,f] measure(invExpr[i],f); [measure,rankExpr,i,f] if (measure(rankExpr[i],f)=="$string") { [issue,at] issue(at,"type","decreases"); } }
        [yes,i] if (yes[i]) { [measureBlock,yes,i,f] measureBlock(yes[i],f); }
        [no,i] if (no[i]) { [measureBlock,no,i,f] measureBlock(no[i],f); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc checkUnits(f,s) uses [ownedText,split,splitSlot,paramUnit,fnLine,issue,pre,post,measure,body,measureBlock,nodeCount,order,nodeExpr,nodeName,unitPair,outUnit,nodeLine,declaredUnit,nodeUnit,concreteUnit] {
    [split,f,paramUnit,s,splitSlot] if (split[f] && splitSlot[f]>=0 && paramUnit[s*8+splitSlot[f]]=="$string") {
        [issue,fnLine,f] issue(fnLine[f],"type","split string");
    }
    [outUnit,s] if (outUnit[s]=="$string") { [ownedText,f] ownedText[f] = 1; }
    [pre,s] if (pre[s]) { [measure,pre,s,f] measure(pre[s],f); }
    [measure,post,s,f] measure(post[s],f);
    [body,f] if (body[f]) { [measureBlock,body,f] return measureBlock(body[f],f); }
    [] var j = 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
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
    [] return 0;
}

// Storage for unit_factors.cl. Two operands have at most 32 distinct
// factors before cancellation.
buffer atoms[32];
buffer exponent[32];
// Fields 0..5 are the distinct row count, name start, name width,
// next byte, completed names in this input, and exponent in transit.
buffer factorState[6];

// Storage for effects.cl. Table sizes follow this frontend's declaration limits.
// A direct access belongs to the owning procedure's dependency slot.
// List one record at a time in buffer declaration order. The write pass
// drains listedMode, including cells which were only read.
buffer edgeMode[65536];
buffer listedMode[513];
buffer peakCells[1409];
buffer reached[1409];
buffer pending[1409];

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
buffer varUnit[16392];
buffer indexUnit[16392];

unverified proc readUnit() uses [wire,take,dimension] {
    [take,wire] if (take(wire[0] ? "," : "@")) { [dimension] return dimension(); }
    [] return 0;
}
unverified proc showUnit(u,json) uses [put,quote] {
    [u] if (u) {
        [json] if (json) { [put] put(","); [quote,u] quote(u); }
        else { [put] put(" @"); [put,u] put(u); }
    }
    [] return 0;
}
// Only normalized names reach the text parser. The checked rule handles
// literals, compatible names and cancellation before any text is copied.
unverified proc unitPair(a,b,mode,at) uses [stringRule,unitRule,issue,atomCount,concreteUnit,parseFactors,canonicalUnit] {
    [stringRule,a,b,mode] var pairKind = stringRule(a=="$string",b=="$string",mode ? 2 : 0);
    [pairKind] if (pairKind<0) { [issue,at] issue(at,"type","string"); }
    [pairKind] if (pairKind) { [] return "$string"; }
    [unitRule,a,b,mode] var tag = unitRule(a,b,mode);
    [tag] if (tag==-1) { [issue,at,b,a] issue(at,"unit-mismatch",b ? b : a); }
    [tag] if (tag!=-2) { [tag] return tag; }
    [atomCount] atomCount[0] = 0;
    [concreteUnit,a] if (concreteUnit(a)) { [parseFactors,a,at] parseFactors(a,1,at); }
    [parseFactors,b,mode,at] parseFactors(b,mode,at);
    [canonicalUnit,at] return canonicalUnit(at);
}
unverified proc measure(e,f) uses [strings,ownedText,extent,stringRule,issue,op,loc,val,outUnit,spec,slot,arity,paramUnit,target,varUnit,nodeUnit,child,indexUnit,unitPair,measure,count,concreteUnit] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [k] if (k=="text") { [] return "$string"; }
    [k] if (k=="num") { [] return 65536; }
    [k] if (k=="id") {
        [val,e] if (val[e]=="result") { [outUnit,spec,f] return outUnit[spec[f]]; }
        [slot,e] var idx = slot[e];
        [idx,arity,f] if (idx<arity[f]) { [paramUnit,spec,f,idx] return paramUnit[spec[f]*8+idx]; }
        [target,e] if (target[e]) { [varUnit,target,e] return varUnit[target[e]]; }
        [nodeUnit,f,idx,arity] return nodeUnit[f*32+idx-arity[f]];
    }
    [k] if (k=="call") {
        [spec,target,e] var s = spec[target[e]];
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [child,e,j] var argExpr = child[e*8+j];
            [unitPair,paramUnit,s,j,measure,argExpr,f,loc] unitPair(paramUnit[s*8+j],measure(argExpr,f),0,loc[argExpr]);
            [j] j = j+1;
        }
        [outUnit,s] if (outUnit[s]=="$string") { [ownedText,f] ownedText[f] = 1; }
        [outUnit,s] return outUnit[s];
    }
    [measure,child,e,f] var a = measure(child[e*8],f);
    [k,extent,target,e] if (k=="span" || k=="at" && !extent[target[e]]) {
        [slot,e] var idx = slot[e];
        [idx,arity,f,paramUnit,spec,target,e,varUnit,nodeUnit] var source = idx<arity[f] ?
            paramUnit[spec[f]*8+idx] : target[e] ? varUnit[target[e]] : nodeUnit[f*32+idx-arity[f]];
        [source] if (source!="$string") { [issue,at,val,e] issue(at,"type",val[e]); }
        [unitPair,a,at] unitPair(0,a,0,at);
        [k] if (k=="span") {
            [unitPair,measure,child,e,f,at] unitPair(0,measure(child[e*8+1],f),0,at);
            [strings] strings[2] = 1;
            [ownedText,f] ownedText[f] = 1;
            [] return "$string";
        }
        [] return 0;
    }
    [k] if (k=="at" || k=="slice") {
        [unitPair,indexUnit,target,e,a,at] unitPair(indexUnit[target[e]],a,0,at);
        [varUnit,target,e] return varUnit[target[e]];
    }
    [k] if (k=="#") {
        [a] if (a!="$string") { [issue,at,k] issue(at,"type",k); }
        [] return 0;
    }
    [k] if (k=="neg" || k=="!") {
        [a] if (a=="$string") { [issue,at,k] issue(at,"type",k); }
        [a] return a;
    }
    [measure,child,e,f] var b = measure(child[e*8+1],f);
    [k] if (k=="?:") {
        [unitPair,b,measure,child,e,f,at] return unitPair(b,measure(child[e*8+2],f),0,at);
    }
    // A comparison has no variable slot. Distinguish equality (1)
    // from byte order (2) and concatenation (3). Numeric plus keeps 0.
    [k] var ordered = k=="<" || k=="<=" || k==">" || k==">=";
    [stringRule,a,b,k,ordered] var textOp = stringRule(a=="$string",b=="$string",k=="==" || k=="!=" || ordered ? 1 : k=="+" ? 3 : 2);
    [textOp] if (textOp<0) { [issue,at,k] issue(at,"type",k); }
    [textOp] if (textOp==2) { [ownedText,f] ownedText[f] = 1; [slot,e] slot[e] = 3; [] return "$string"; }
    [textOp] if (textOp) { [slot,e,ordered] slot[e] = ordered ? 2 : 1; [] return 0; }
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

// A normalized unit is a product of sorted named factors, followed by its
// divisors. Only the type checker manipulates them. No runtime conversion.
// Two operands can contain at most 32 distinct factors before cancellation.
buffer atoms[32];
buffer exponent[32];
buffer atomCount[1];
unverified proc factor(name,k,at) uses [atomCount,atoms,precedes,issue,exponent,addPower] {
    [] var j = 0;
    [j,atomCount,precedes,atoms,name] while (j<atomCount[0] && precedes(atoms[j],name)) { [j] j = j+1; }
    [j,atomCount,atoms,name] if (j<atomCount[0] && atoms[j]==name) {
        [addPower,exponent,j,k] addPower(exponent[j,1],k);
        [] return 0;
    }
    [atomCount] var n = atomCount[0];
    [n] if (n>=32) { [issue,at] issue(at,"unit-limit","too many factors"); }
    [atomCount,n] atomCount[0] = n+1;
    [n,j] while (n>j) {
        [atoms,n] atoms[n] = atoms[n-1]; [exponent,n] exponent[n] = exponent[n-1];
        [n] n = n-1;
    }
    [atoms,j,name] atoms[j] = name;
    [exponent,j,k] exponent[j] = k;
    [] return 0;
}
unverified proc parseFactors(text,scaleBy,at) uses [byte,issue,alpha,wordByte,part,factor] {
    [] var j = 0;
    [byte,text] if (byte(text,0)==49 && byte(text,1)==47) { [] j = 1; }
    [scaleBy] var k = scaleBy;
    [] var n = 0;
    [byte,text,j] if (byte(text,j)==47 && j==1) { [scaleBy] k = -scaleBy; [] j = 2; }
    [] var more = 1;
    [more] while (more) {
        [j] var start = j;
        [alpha,byte,text,j] if (!alpha(byte(text,j))) { [issue,at,text] issue(at,"unit",text); }
        [wordByte,byte,text,j] while (wordByte(byte(text,j))) { [j] j = j+1; }
        [n] n = n+1;
        [j,start,n] if (j-start>63 || n>16) { [issue,at] issue(at,"unit-limit","unit"); }
        [factor,part,text,start,j,k,at] factor(part(text,start,j-start),k,at);
        [byte,text,j] var c = byte(text,j);
        [c] if (c && c!=42 && c!=47) { [issue,at,text] issue(at,"unit",text); }
        [c] more = c!=0;
        [c,scaleBy] k = c==47 ? -scaleBy : scaleBy;
        [j] j = j+1;
    }
    [] return 0;
}
unverified proc canonicalUnit(at) uses [atomCount,countFactors,exponent,issue,capture,put,atoms,finish,factorCopies] {
    [] var j = 0;
    [] var total = 0;
    [j,atomCount] while (j<atomCount[0]) {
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
        [j,atomCount] while (j<atomCount[0]) {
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
unverified proc dimension() uses [row,atomCount,wire,parseFactors,readWord,take,need,factor,peek,pop,issue,canonicalUnit,currentToken] {
    [row,currentToken] var at = row(currentToken);
    [atomCount] atomCount[0] = 0;
    [wire] if (wire[0]) { [parseFactors,readWord,at] parseFactors(readWord(0),1,at); }
    else {
        [] var k = 1;
        [take] if (take("1")) { [need] need("/"); [] k = -1; }
        [factor,readWord,k,at] factor(readWord(1),k,at);
        [] var n = 1;
        [peek,currentToken] while (peek(currentToken,"$string")=="*" || peek(currentToken,"$string")=="/") {
            [n] n = n+1;
            [n] if (n>16) { [issue,at] issue(at,"unit-limit","unit"); }
            [pop] k = pop()=="*" ? 1 : -1;
            [factor,readWord,k,at] factor(readWord(1),k,at);
        }
    }
    [canonicalUnit,at] var u = canonicalUnit(at);
    [u] if (!u) { [issue,at] issue(at,"unit","reduces to scalar"); }
    [u] return u;
}

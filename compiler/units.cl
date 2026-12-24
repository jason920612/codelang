// Optional nominal units are part of the contract. A plain integer value
// has unit 0. Only integer literals can adapt to their expected unit.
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
unverified proc sameUnit(a,b,at) uses [issue] {
    [a] if (a=="$literal") { [b] return b; }
    [b,a] if (b!="$literal" && a!=b) { [issue,at,b,a] issue(at,"unit-mismatch",b ? b : a); }
    [a] return a;
}
unverified proc measure(e,f) uses [op,loc,val,outUnit,spec,slot,arity,paramUnit,target,varUnit,nodeUnit,child,indexUnit,sameUnit,measure,count,combineUnits] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [k] if (k=="num") { [] return "$literal"; }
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
            [sameUnit,paramUnit,s,j,measure,argExpr,f,loc] sameUnit(paramUnit[s*8+j],measure(argExpr,f),loc[argExpr]);
            [j] j = j+1;
        }
        [outUnit,s] return outUnit[s];
    }
    [measure,child,e,f] var a = measure(child[e*8],f);
    [k] if (k=="at" || k=="slice") {
        [sameUnit,indexUnit,target,e,a,at] sameUnit(indexUnit[target[e]],a,at);
        [varUnit,target,e] return varUnit[target[e]];
    }
    [k] if (k=="neg" || k=="!") { [a] return a; }
    [measure,child,e,f] var b = measure(child[e*8+1],f);
    [k] if (k=="?:") {
        [sameUnit,b,measure,child,e,f,at] var u = sameUnit(b,measure(child[e*8+2],f),at);
        [u] return u;
    }
    [k] if (k=="*" || k=="/") {
        [combineUnits,a,b,k,at] return combineUnits(a=="$literal" ? 0 : a,b=="$literal" ? 0 : b,k=="*" ? 1 : -1,at);
    }
    [sameUnit,a,b,at] var merged = sameUnit(a,b,at);
    [k,merged] if ((k=="+" || k=="-" || k=="%") && merged!="$literal") { [merged] return merged; }
    [] return 0;
}

unverified proc measureBlock(i,f) uses [action,measure,rhs,stLine,sameUnit,varUnit,lhs,outUnit,spec,invExpr,rankExpr,yes,no,measureBlock,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [measure,rhs,i,f] var u = measure(rhs[i],f);
        [stLine,i] var at = stLine[i];
        [k] if (k=="var") { [sameUnit,varUnit,i,u,at] sameUnit(varUnit[i],u,at); }
        [k] if (k=="set") { [sameUnit,measure,lhs,i,f,u,at] sameUnit(measure(lhs[i],f),u,at); }
        [k] if (k=="return") { [sameUnit,outUnit,spec,f,u,at] sameUnit(outUnit[spec[f]],u,at); }
        [k] if (k=="while") { [measure,invExpr,i,f] measure(invExpr[i],f); [measure,rankExpr,i,f] measure(rankExpr[i],f); }
        [yes,i] if (yes[i]) { [measureBlock,yes,i,f] measureBlock(yes[i],f); }
        [no,i] if (no[i]) { [measureBlock,no,i,f] measureBlock(no[i],f); }
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc checkUnits(f,s) uses [pre,post,measure,body,measureBlock,nodeCount,order,nodeExpr,nodeName,sameUnit,outUnit,nodeLine,declaredUnit,nodeUnit] {
    [pre,s] if (pre[s]) { [measure,pre,s,f] measure(pre[s],f); }
    [measure,post,s,f] measure(post[s],f);
    [body,f] if (body[f]) { [measureBlock,body,f] return measureBlock(body[f],f); }
    [] var j = 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
        [order,f,j] var i = order[f*32+j];
        [measure,nodeExpr,i,f] var u = measure(nodeExpr[i],f);
        [nodeName,i] if (nodeName[i]=="result") { [sameUnit,outUnit,s,u,nodeLine,i] sameUnit(outUnit[s],u,nodeLine[i]); }
        else {
            [declaredUnit,i] if (declaredUnit[i]) { [sameUnit,declaredUnit,i,u,nodeLine] u = sameUnit(declaredUnit[i],u,nodeLine[i]); }
            [nodeUnit,i,u] nodeUnit[i] = u=="$literal" ? 0 : u;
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
unverified proc factor(name,k,at) uses [atomCount,atoms,precedes,issue,exponent] {
    [] var j = 0;
    [j,atomCount,precedes,atoms,name] while (j<atomCount[0] && precedes(atoms[j],name)) { [j] j = j+1; }
    [j,atomCount,atoms,name] if (j<atomCount[0] && atoms[j]==name) {
        [exponent,j,k] exponent[j] = exponent[j]+k;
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
unverified proc parseFactors(text,scaleBy,at) uses [byte,issue,alpha,digit,part,factor] {
    [] var j = 0;
    [byte,text] if (byte(text,0)==49 && byte(text,1)==47) { [] j = 1; }
    [scaleBy] var k = scaleBy;
    [] var n = 0;
    [byte,text,j] if (byte(text,j)==47 && j==1) { [scaleBy] k = -scaleBy; [] j = 2; }
    [] var more = 1;
    [more] while (more) {
        [j] var start = j;
        [alpha,byte,text,j] if (!alpha(byte(text,j))) { [issue,at,text] issue(at,"unit",text); }
        [alpha,byte,text,j,digit] while (alpha(byte(text,j)) || digit(byte(text,j))) { [j] j = j+1; }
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
unverified proc canonicalUnit(at) uses [atomCount,abs,exponent,issue,capture,put,atoms,finish] {
    [] var j = 0;
    [] var total = 0;
    [j,atomCount] while (j<atomCount[0]) {
        [total,abs,exponent,j] total = total+abs(exponent[j]);
        [j] j = j+1;
    }
    [total] if (total>16) { [issue,at] issue(at,"unit-limit","unit"); }
    [total] if (!total) { [] return 0; }
    [capture] capture();
    [] var side = 1;
    [] var written = 0;
    [side] while (side>=-1) {
        [] j = 0;
        [j,atomCount] while (j<atomCount[0]) {
            [side,exponent,j] var times = side*exponent[j];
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
unverified proc dimension() uses [row,atomCount,wire,parseFactors,quoted,take,need,factor,ident,peek,pop,issue,canonicalUnit,currentToken] {
    [row,currentToken] var at = row(currentToken);
    [atomCount] atomCount[0] = 0;
    [wire] if (wire[0]) { [parseFactors,quoted,at] parseFactors(quoted(),1,at); }
    else {
        [] var k = 1;
        [take] if (take("1")) { [need] need("/"); [] k = -1; }
        [factor,ident,k,at] factor(ident(),k,at);
        [] var n = 1;
        [peek,currentToken] while (peek(currentToken,"$string")=="*" || peek(currentToken,"$string")=="/") {
            [n] n = n+1;
            [n] if (n>16) { [issue,at] issue(at,"unit-limit","unit"); }
            [pop] k = pop()=="*" ? 1 : -1;
            [factor,ident,k,at] factor(ident(),k,at);
        }
    }
    [canonicalUnit,at] var u = canonicalUnit(at);
    [u] if (!u) { [issue,at] issue(at,"unit","reduces to scalar"); }
    [u] return u;
}
unverified proc combineUnits(a,b,k,at) uses [atomCount,parseFactors,canonicalUnit] {
    [b] if (!b) { [a] return a; }
    [a,k] if (!a && k==1) { [b] return b; }
    [atomCount] atomCount[0] = 0;
    [a] if (a) { [parseFactors,a,at] parseFactors(a,1,at); }
    [parseFactors,b,k,at] parseFactors(b,k,at);
    [canonicalUnit,at] return canonicalUnit(at);
}

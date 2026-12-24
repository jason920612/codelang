// Codelang compiler. Zero is the sentinel for empty lists and empty strings.
// Token kinds: identifier, integer, quoted string, punctuation.
buffer tok[393217];
buffer kind[393217];
buffer line[393217];
buffer cursor[1];
buffer files[65];
buffer tails[65];
buffer fileCount[1];

unverified proc issue(at,code,detail) uses [diagnostics,diagnosticError,warn,files,sourceFile,sourceLine,warnNum,failAt] {
    [diagnostics] if (diagnostics[0]) { [diagnosticError,at,code,detail] diagnosticError(at,code,detail); }
    [warn,files,sourceFile,at] warn(files[sourceFile(at)]); [warn] warn(":");
    [warnNum,sourceLine,at] warnNum(sourceLine(at)); [warn] warn(": ");
    [failAt,code,detail] return failAt(0,code,detail);
}

unverified proc lex(src,start,file) uses [sourcePosition,byte,len,issue,line,kind,tok,decode,part,alpha,digit] {
    [] var i = 0;
    [] var lineIndex = 1;
    [sourcePosition,file,lineIndex] var lineNo = sourcePosition(file,lineIndex);
    [start] var n = start;
    [n] if (n>393216) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
    [byte,src] if (byte(src,0)==239 && byte(src,1)==187 && byte(src,2)==191) { [] i = 3; }
    [i,len,src] while (i < len(src)) {
        [i] var a = i;
        [byte,src,i] var c = byte(src,i);
        [i] i = i + 1;
        [c] if (c == 32 || c == 13 || c == 10 || c == 9) {
            [c] if (c==10) {
                [lineIndex] lineIndex = lineIndex+1;
                [sourcePosition,file,lineIndex] lineNo = sourcePosition(file,lineIndex);
            }
        } else {
            [c,byte,src,i] if (c==47 && byte(src,i)==47) {
                [byte,src,i] while (byte(src,i) && byte(src,i)!=10) { [i] i = i+1; }
            } else {
                [n] if (n >= 393216) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
                [line,n,lineNo] line[n] = lineNo;
                [c] if (c == 34) {
                    [byte,src,i] while (byte(src,i) && byte(src,i)!=34) {
                        [byte,src,i] if (byte(src,i)==92) { [i] i = i+1; }
                        [i] i = i+1;
                    }
                    [byte,src,i] if (!byte(src,i)) { [issue,lineNo] issue(lineNo,"syntax","string"); }
                    [kind,n] kind[n] = 3;
                    [tok,n,decode,part,src,a,i] tok[n] = decode(part(src,a+1,i-a-1));
                    [i] i = i+1;
                } else {
                    [kind,n] kind[n] = 4;
                    [alpha,c] if (alpha(c)) {
                        [kind,n] kind[n] = 1;
                        [alpha,byte,src,i,digit] while (alpha(byte(src,i)) || digit(byte(src,i))) { [i] i = i+1; }
                        [i,a] if (i-a > 63) { [issue,lineNo] issue(lineNo,"limit","name"); }
                    } else {
                        [digit,c] if (digit(c)) {
                            [kind,n] kind[n] = 2;
                            [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                        } else {
                            [i,len,src] if (i<len(src)) {
                                [part,src,a] var pair = part(src,a,2);
                                [pair] if (pair=="==" || pair=="!=" || pair=="<=" || pair==">=" || pair=="||" || pair=="&&" || pair==".." || pair=="->") { [i] i = i+1; }
                            }
                        }
                    }
                    [tok,n,part,src,a,i] tok[n] = part(src,a,i-a);
                }
                [n] n = n+1;
            }
        }
    }
    [line,n,lineNo] line[n] = lineNo;
    [tok,n] tok[n] = 0;
    [kind,n] kind[n] = 0;
    [n] return n;
}
unverified proc row() uses [line,cursor] { [line,cursor] return line[cursor[0]]; }
unverified proc peek() uses [kind,cursor,tok] {
    [kind,cursor] if (kind[cursor[0]]==3) { [] return "$string"; }
    [tok,cursor] return tok[cursor[0]];
}
unverified proc error(code) uses [issue,row,tok,cursor] { [issue,row,code,tok,cursor] return issue(row(),code,tok[cursor[0]]); }
unverified proc pop() uses [cursor,kind,error,tok] {
    [cursor] var i = cursor[0];
    [kind,i] if (!kind[i]) { [error] error("unexpected-eof"); }
    [cursor,i] cursor[0] = i+1;
    [tok,i] return tok[i];
}
unverified proc take(s) uses [peek,pop] {
    [peek,s] if (peek()!=s) { [] return 0; }
    [pop] pop();
    [] return 1;
}
unverified proc need(s) uses [take,issue,row] {
    [take,s] if (!take(s)) { [issue,row,s] issue(row(),"expected",s); }
    [] return 0;
}
buffer wire[1];
unverified proc ident() uses [wire,quoted,alpha,byte,len,error,digit,kind,cursor,pop] {
    [wire] if (wire[0]) {
        [quoted] var id = quoted();
        [alpha,byte,id,len] if (!alpha(byte(id,0)) || len(id)>63) { [error] error("identifier"); }
        [] var j = 1;
        [j,len,id] while (j<len(id)) {
            [alpha,byte,id,j,digit] if (!alpha(byte(id,j)) && !digit(byte(id,j))) { [error] error("identifier"); }
            [j] j = j+1;
        }
        [id] return id;
    }
    [kind,cursor] if (kind[cursor[0]]!=1) { [error] error("expected-name"); }
    [pop] return pop();
}
// Accumulate non-positive digits to include the minimum integer.
// JSON uses strings outside the safe integer range of binary64.
unverified proc decimalValue(raw,neg,json,quotedNum) uses [decimalStep,quoteInteger,byte,len,error,digit] {
    [quotedNum,neg] var i = quotedNum && neg;
    [i,len,raw] if (i==len(raw)) { [error] error("range"); }
    [json,byte,raw,i,neg,len] if (json && byte(raw,i)==48 && (neg || i+1<len(raw))) { [error] error("range"); }
    [] var x = 0;
    [i,len,raw] while (i<len(raw)) {
        [byte,raw,i] var c = byte(raw,i);
        [digit,c] if (!digit(c)) { [error] error("range"); }
        [decimalStep,x,c,neg] x = decimalStep(x,c-48,neg);
        [x] if (x>0) { [error] error("range"); }
        [i] i = i+1;
    }
    [json,x,quotedNum,quoteInteger] if (json && quoteInteger(x)!=quotedNum) { [error] error("range"); }
    [neg,x] return neg ? x : -x;
}
unverified proc signedNumber(neg) uses [kind,cursor,error,decimalValue,pop,wire,tok] {
    [kind,cursor] if (kind[cursor[0]]!=2) { [error] error("expected-integer"); }
    [decimalValue,tok,cursor,neg,wire] var x = decimalValue(tok[cursor[0]],neg,wire[0],0);
    [pop] pop();
    [x] return x;
}
unverified proc natural() uses [signedNumber] { [signedNumber] return signedNumber(0); }
unverified proc integer() uses [wire,kind,cursor,pop,tok,decimalValue,byte,signedNumber,take] {
    [wire,kind,cursor] if (wire[0] && kind[cursor[0]]==3) {
        [tok,cursor] var raw = tok[cursor[0]];
        [decimalValue,raw,byte] var x = decimalValue(raw,byte(raw,0)==45,1,1);
        [pop] pop();
        [x] return x;
    }
    [signedNumber,take] return signedNumber(take("-"));
}

// Each edge declaration is checked for exact set equality.
buffer edge[65536];
// Seen entries carry the resolved spec on a contract's uses list.
// Other lists only need a nonzero marker.
buffer seen[65536];
buffer edgeTop[1];
// Binding alternates between a statement and its function's uses.
// Keep both indexes live without changing the original declaration order.
buffer edgeIndex[65536];
buffer edgeWindow[4];
unverified proc has(list,name,owner) uses [edgeWindow,edge,indexEdge,edgeIndex,openEdgeList,indexedEdge,error] {
    [list] if (!list) { [] return 0; }
    [edgeWindow,owner,list] if (edgeWindow[owner]!=list) {
        // Most lists are short. Stop at their own sentinel, even when
        // that sentinel occupies the last cell of the entire table.
        [list] var d = list;
        [d,list,edge] while (d<list+8 && edge[d]) {
            [edge,d,name] if (edge[d]==name) { [d] return d; }
            [d] d = d+1;
        }
        [edge,d] if (!edge[d]) { [] return 0; }
        [list] d = list;
        [edge,d] while (edge[d]) {
            [indexEdge,edgeIndex,edge,d,owner] indexEdge(edgeIndex[edge[d],1],owner,d);
            [d] d = d+1;
        }
        [openEdgeList,edgeWindow,owner,list,d] openEdgeList(edgeWindow,owner,list,d);
    }
    [indexedEdge,edgeIndex,name,owner,list,edgeWindow] var slotId =
        indexedEdge(edgeIndex[name],owner,list,edgeWindow[owner+2]);
    [slotId,edge,name] if (slotId && edge[slotId]!=name) { [error] error("internal-edge"); }
    [slotId] return slotId;
}
unverified proc edges() uses [nextIndex,error,need,edgeTop,take,ident,declareEdge,edgeIndex,edgeWindow,issue,row,edge] {
    [need] need("[");
    [edgeTop,nextIndex] var base = nextIndex(edgeTop[0],65536);
    [base] if (!base) { [error] error("limit"); }
    [base] var i = base;
    [take] if (!take("]")) {
        // Parsing can resume after the contracted functions were bound.
        // Only the statement half of each name is reused by the parser.
        [edgeWindow] edgeWindow[0] = 0;
        [] var more = 1;
        [more] while (more) {
            [ident] var name = ident();
            [declareEdge,edgeIndex,name,edge,i,base] i = declareEdge(edgeIndex[name,1],edge[i,1],base,i,name);
            [i] if (i<0) { [issue,row,name] issue(row(),"duplicate",name); }
            [i] if (!i) { [error] error("limit"); }
            [take] more = take(",");
        }
        [need] need("]");
    }
    [edgeTop,i] edgeTop[0] = i;
    [base] return base;
}
unverified proc requireEdge(list,name,at,reference,owner) uses [has,issue,seen,edge,recordDependency] {
    [has,list,name,owner] var k = has(list,name,owner);
    [recordDependency,seen,k,edge,name,reference] var ok = recordDependency(seen[k,1],edge[k],name,reference);
    [ok] if (!ok) { [issue,at,name] issue(at,"missing-dependency",name); }
    [k] return k;
}
unverified proc exact(list,at) uses [edge,seen,issue] {
    [edge,list] while (edge[list]) {
        [seen,list] if (!seen[list]) { [issue,at,edge,list] issue(at,"unused-dependency",edge[list]); }
        [list] list = list+1;
    }
    [] return 0;
}
unverified proc showEdges(list,json) uses [put,edge,quote] {
    [put] put("[");
    [edge,list] while (edge[list]) {
        [json] if (json) { [quote,edge,list] quote(edge[list]); } else { [put,edge,list] put(edge[list]); }
        [list] list = list+1;
        [edge,list] if (edge[list]) { [put] put(","); }
    }
    [put] return put("]");
}


// Shared expression graph. Nodes have up to eight ordered operand edges.
buffer eTop[1];
buffer op[65536];
buffer val[65536];
buffer loc[65536];
buffer count[65536];
buffer child[524288];
buffer height[65536];
buffer slot[65536];
buffer target[65536];
unverified proc make(k,v,at) uses [issue,nextIndex,eTop,op,val,loc,height] {
    [nextIndex,eTop] var e = nextIndex(eTop[0],65536);
    [e] if (!e) { [issue,at] issue(at,"limit","expressions"); }
    [eTop,e] eTop[0] = e;
    [op,e,k] op[e] = k;
    [val,e,v] val[e] = v;
    [loc,e,at] loc[e] = at;
    [height,e] height[e] = 1;
    [e] return e;
}
unverified proc append(e,a) uses [count,issue,loc,height,child] {
    [count,e] if (count[e]>=8) { [issue,loc,e] issue(loc[e],"arity","too many arguments"); }
    [height,a] if (height[a]>=64) { [issue,loc,e] issue(loc[e],"limit","expression height"); }
    [child,e,count,a] child[e*8+count[e]] = a;
    [count,e] count[e] = count[e]+1;
    [height,a,e] if (height[a]>=height[e]) { [height,e,a] height[e] = height[a]+1; }
    [e] return e;
}
// A slice can only be consumed by a fixed-width array parameter.
// Source and graph share the same literal-length check.
unverified proc makeSlice(name,at,idx,width) uses [op,val,issue,append,make] {
    [op,width,val] if (op[width]!="num" || val[width]<1 || val[width]>1024) {
        [issue,at,name] issue(at,"slice-length",name);
    }
    [append,make,name,at,idx,width] return append(append(make("slice",name,at),idx),width);
}
unverified proc primary(depth) uses [makeSlice,row,take,parseExpr,need,append,make,kind,cursor,natural,signedNumber,pop,ident] {
    [row] var at = row();
    [take] if (take("(")) {
        [parseExpr,depth] var sub = parseExpr(1,depth+1);
        [need] need(")");
        [sub] return sub;
    }
    [take] if (take("!")) { [append,make,at,parseExpr,depth] return append(make("!",0,at),parseExpr(8,depth+1)); }
    [take] if (take("-")) {
        [kind,cursor] if (kind[cursor[0]]==2) { [make,signedNumber,at] return make("num",signedNumber(1),at); }
        [append,make,at,parseExpr,depth] return append(make("neg",0,at),parseExpr(8,depth+1));
    }
    [kind,cursor] if (kind[cursor[0]]==2) { [make,natural,at] return make("num",natural(),at); }
    [kind,cursor] if (kind[cursor[0]]==3) { [make,pop,at] return make("text",pop(),at); }
    [ident] var name = ident();
    [take] if (take("[")) {
        [parseExpr,depth] var idx = parseExpr(1,depth+1);
        [take] if (take(",")) {
            [parseExpr,depth] var width = parseExpr(1,depth+1);
            [need] need("]");
            [makeSlice,name,at,idx,width] return makeSlice(name,at,idx,width);
        }
        [need] need("]");
        [append,make,name,at,idx] return append(make("at",name,at),idx);
    }
    [take] if (!take("(")) { [make,name,at] return make("id",name,at); }
    [make,name,at] var e = make("call",name,at);
    [take] if (!take(")")) {
        [] var more = 1;
        [more] while (more) {
            [append,e,parseExpr,depth] append(e,parseExpr(1,depth+1));
            [take] more = take(",");
        }
        [need] need(")");
    }
    [e] return e;
}
unverified proc parseExpr(p,depth) uses [error,primary,prec,byte,peek,row,pop,parseExpr,append,make,take,need] {
    [depth] if (depth>128) { [error] error("limit"); }
    [primary,depth] var x = primary(depth);
    [peek] var look = peek();
    [prec,byte,look] var strength = prec(byte(look,0),byte(look,1));
    [strength,p] while (strength>=p) {
        [row] var at = row();
        [pop] var k = pop();
        [parseExpr,strength,depth] var y = parseExpr(strength+1,depth+1);
        [append,make,k,at,x,y] x = append(append(make(k,0,at),x),y);
        [peek] look = peek();
        [prec,byte,look] strength = prec(byte(look,0),byte(look,1));
    }
    [p,take] if (p==1 && take("?")) {
        [append,make,row,x] var e = append(make("?:",0,row()),x);
        [append,e,parseExpr,depth] append(e,parseExpr(1,depth+1));
        [need] need(":");
        [append,e,parseExpr,depth] x = append(e,parseExpr(1,depth+1));
    }
    [x] return x;
}
unverified proc expr() uses [parseExpr] { [parseExpr] return parseExpr(1,0); }

// Common function index. Parameters and local slots are scoped per function.
buffer nf[1];
buffer fnName[513];
buffer fnLine[513];
buffer arity[513];
buffer uses[513];
buffer local[32832];
// The three namespaces have independent tables indexed by interned text.
// Zero denotes absence and cannot be registered as a symbol.
buffer fnIndex[65536];
unverified proc newFn() uses [nextIndex,nf,error,fnLine,row,ident,registerSymbol,fnIndex,issue,fnName] {
    [nextIndex,nf] var f = nextIndex(nf[0],513);
    [f] if (!f) { [error] error("limit"); }
    [fnLine,f,row] fnLine[f] = row();
    [ident] var name = ident();
    [registerSymbol,fnIndex,name,fnName,f,nf] var inserted = registerSymbol(fnIndex[name,1],fnName[f,1],nf,name,f);
    [inserted] if (!inserted) { [issue,fnLine,f,name] issue(fnLine[f],"duplicate",name); }
    [f] return f;
}
// Intent parameters use spec indices, raw procedure parameters use the
// disjoint tail of the function table. Keep locations after parsing ends.
buffer argLine[4104];
unverified proc addLocal(f,n,name,at) uses [local,issue] {
    [n] if (n>=64) { [issue,at,name] issue(at,"limit",name); }
    [] var i = 0;
    [i,n] while (i<n) {
        [local,f,i,name] if (local[f*64+i]==name) { [issue,at,name] issue(at,"duplicate",name); }
        [i] i = i+1;
    }
    [local,f,n,name] local[f*64+n] = name;
    [n] return n+1;
}
unverified proc localIndex(f,n,name,at) uses [local,issue] {
    [n] while (n>0) {
        [n] n = n-1;
        [local,f,n,name] if (local[f*64+n]==name) { [n] return n; }
    }
    [issue,at,name] return issue(at,"unknown-value",name);
}

// Codelang compiler. Zero is the sentinel for empty lists and empty strings.
// Token kinds: identifier, integer, quoted string, punctuation.
buffer tokens[1048576];
buffer cursor[1];
buffer currentToken[1];
buffer files[65];
buffer tails[65];
buffer fileCount[1];

unverified proc issue(at,code,detail) uses [diagnostics,diagnosticError,warn,files,sourceFile,sourceLine,warnNum,failAt] {
    [diagnostics] if (diagnostics[0]) { [diagnosticError,at,code,detail] diagnosticError(at,code,detail); }
    [warn,files,sourceFile,at] warn(files[sourceFile(at)]); [warn] warn(":");
    [warnNum,sourceLine,at] warnNum(sourceLine(at)); [warn] warn(": ");
    [failAt,code,detail] return failAt(0,code,detail);
}

unverified proc lex(src,start,file) uses [sourcePosition,byte,len,issue,tokens,encodeToken,decode,part,scanKind,documentMode,symbolWidth,literalWidth,nameStep,digit] {
    [] var i = 0;
    [] var lineIndex = 1;
    [sourcePosition,file,lineIndex] var lineNo = sourcePosition(file,lineIndex);
    [start] var n = start;
    [n] if (n>1048575) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
    [byte,src] if (byte(src,0)==239 && byte(src,1)==187 && byte(src,2)==191) { [] i = 3; }
    [len,src] var end = len(src);
    [] var mode = 0;
    [i,end] while (i < end) {
        [i] var a = i;
        [byte,src,i] var c = byte(src,i);
        [i] i = i + 1;
        [scanKind,c] var category = scanKind(c);
        [category] if (category<=0) {
            [category] if (category<0) {
                [lineIndex] lineIndex = lineIndex+1;
                [sourcePosition,file,lineIndex] lineNo = sourcePosition(file,lineIndex);
            }
        } else {
            [n,start] if (n==start) {
                [documentMode,mode,c] mode = documentMode(mode,c);
                [mode] if (!mode) { [issue,lineNo] issue(lineNo,"syntax","graph comment"); }
            }
            [category,symbolWidth,c,byte,src,i,mode] var width = category==4 ? symbolWidth(c,byte(src,i),mode) : 1;
            [width] if (width<0) { [issue,lineNo] issue(lineNo,"syntax","graph punctuation"); }
            [width] if (!width) {
                [byte,src,i] while (byte(src,i) && byte(src,i)!=10) { [i] i = i+1; }
            } else {
                [n] if (n >= 1048575) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
                [] var spelling = 0;
                [category] if (category==3) {
                    [] var decoded = 0;
                    [byte,src,i] var ch = byte(src,i);
                    [ch] while (ch!=34) {
                        [literalWidth,ch,byte,src,i,decoded] var step = literalWidth(ch,ch==92 ? byte(src,i+1) : 0,decoded);
                        [step] if (!step) { [issue,lineNo] issue(lineNo,"syntax","string"); }
                        [i,step] i = i+step;
                        [decoded] decoded = decoded+1;
                        [byte,src,i] ch = byte(src,i);
                    }
                    [decode,part,src,a,i] spelling = decode(part(src,a+1,i-a-1));
                    [i] i = i+1;
                } else {
                    [category] if (category==1) {
                        // scanKind has already accepted the first byte.
                        [] var used = 1;
                        [used] while (used>=0) {
                            [a,used] i = a+used;
                            [nameStep,used,byte,src,i] used = nameStep(used,byte(src,i),0);
                        }
                        [used] if (used< -1) { [issue,lineNo] issue(lineNo,"limit","name"); }
                    } else {
                        [category] if (category==2) {
                            [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                        } else { [a,width] i = a+width; }
                    }
                    [part,src,a,i] spelling = part(src,a,i-a);
                }
                [tokens,n,encodeToken,lineNo,category,spelling] tokens[n] = encodeToken(lineNo,category,spelling);
                [n] n = n+1;
            }
        }
    }
    [tokens,n,encodeToken,lineNo] tokens[n] = encodeToken(lineNo,0,0);
    [n] return n;
}
unverified proc error(code) uses [issue,row,tokenText,currentToken] { [issue,row,code,tokenText,currentToken] return issue(row(currentToken),code,tokenText(currentToken[0])); }
// A zero request reads the current spelling. The checked cursor rule
// decides matches and updates both cells, including on a failed probe.
unverified proc take(s) uses [pop,cursor,currentToken,nextToken,error,tokens] {
    [nextToken,cursor,currentToken] var next = nextToken(cursor,currentToken);
    [pop,cursor,currentToken,tokens,next,s] var value = pop(cursor,currentToken,tokens[next],s);
    [value] if (value<0) { [error] error("unexpected-eof"); }
    [value] return value;
}
unverified proc need(s) uses [take,issue,row,currentToken] {
    [take,s] if (!take(s)) { [issue,row,s,currentToken] issue(row(currentToken),"expected",s); }
    [] return 0;
}
buffer wire[1];
// asName distinguishes identifiers from quoted text such as operators,
// project paths and field names. Only consume a fully checked word.
unverified proc readWord(asName) uses [wordMode,wire,tokenKind,currentToken,error,tokenText,nameStep,byte,take] {
    [wordMode,asName,wire,tokenKind,currentToken] var mode = wordMode(asName,wire[0]!=0,tokenKind(currentToken[0]));
    [mode] if (mode<0) { [error,mode] error(mode==-2 ? "expected-name" : "graph-string"); }
    [mode] if (mode) {
        [tokenText,currentToken] var id = tokenText(currentToken[0]);
        [] var used = 0;
        [used] while (used>=0) {
            [nameStep,used,byte,id] used = nameStep(used,byte(id,used),1);
        }
        [used] if (used< -1) { [error] error("identifier"); }
    }
    [take] return take(0);
}
// Mode 3 applies graph spelling rules even before the version is known.
// Leave the cursor at the offending token until all digits are accepted.
unverified proc integer(mode) uses [take,wire,tokenText,currentToken,integerToken,tokenKind,byte,error,integerHead,len,decimalStep,quoteInteger,decimalValue] {
    [mode,take] var minus = mode==2 && take("-");
    [mode,wire] var json = mode==3 || wire[0]!=0;
    [tokenText,currentToken] var raw = tokenText(currentToken[0]);
    [integerToken,mode,json,minus,tokenKind,currentToken,byte,raw] var form =
        integerToken(mode,json,minus,tokenKind(currentToken[0]),byte(raw,0));
    [form] if (!form) { [error] error("expected-integer"); }
    [form] var neg = form==2 || form==4;
    [form] var i = form==4;
    [len,raw] var end = len(raw);
    [integerHead,json,neg,end,i,byte,raw] if (!integerHead(json,neg,end-i,byte(raw,i))) { [error] error("range"); }
    [] var x = 0;
    [i,end] while (i<end) {
        [decimalStep,x,byte,raw,i,neg] x = decimalStep(x,byte(raw,i),neg);
        [x] if (x>0) { [error] error("range"); }
        [i] i = i+1;
    }
    [json,x,form,quoteInteger] if (json && quoteInteger(x)!=(form>2)) { [error] error("range"); }
    [take] take(0);
    [decimalValue,neg,x] return decimalValue(x,neg);
}

// Each edge declaration is checked for exact set equality.
buffer edge[65536];
// Seen entries carry the resolved spec on a contract's uses list.
// Pure body reads carry slot + 2. Calls and other lists use marker 1.
buffer seen[65536];
buffer edgeTop[1];
// Binding alternates between a statement and its function's uses.
// Keep both indexes live without changing the original declaration order.
buffer edgeIndex[65536];
buffer edgeWindow[4];
unverified proc has(list,name,owner) uses [edgeWindow,edge,scanEdge,indexEdge,edgeIndex,openEdgeList,indexedEdge,error] {
    [list,name] if (!list || !name) { [] return 0; }
    [edgeWindow,owner,list] if (edgeWindow[owner]!=list) {
        // Most lists are short. Stop at their own sentinel, even when
        // that sentinel occupies the last cell of the entire table.
        [list] var d = list;
        [d,list] while (d>0 && d<list+8) {
            [scanEdge,edge,d,name] d = scanEdge(d,edge[d],name,0);
        }
        [d] if (d<=0) { [d] return -d; }
        [edge,d] if (!edge[d]) { [] return 0; }
        [list] d = list;
        [edge,d] while (edge[d]) {
            [indexEdge,edgeIndex,edge,d,owner] d = indexEdge(edgeIndex[edge[d],1],owner,d);
        }
        [openEdgeList,edgeWindow,owner,list,d] openEdgeList(edgeWindow,owner,list,d);
    }
    [indexedEdge,edgeIndex,name,owner,list,edgeWindow] var slotId =
        indexedEdge(edgeIndex[name],owner,list,edgeWindow[owner+2]);
    [slotId,edge,name] if (slotId && edge[slotId]!=name) { [error] error("internal-edge"); }
    [slotId] return slotId;
}
unverified proc edges() uses [nextIndex,error,need,edgeTop,take,readWord,declareEdge,edgeIndex,edgeWindow,issue,row,edge,currentToken,finishEdges,seen] {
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
            [readWord] var name = readWord(1);
            [declareEdge,edgeIndex,name,edge,i,base] i = declareEdge(edgeIndex[name,1],edge[i,1],base,i,name);
            [i] if (i<0) { [issue,row,name,currentToken] issue(row(currentToken),"duplicate",name); }
            [i] if (!i) { [error] error("limit"); }
            [take] more = take(",");
        }
        [need] need("]");
    }
    [finishEdges,edgeTop,base,i,edge,seen] return finishEdges(edgeTop,base,i,edge[i],seen[i]);
}
unverified proc requireEdge(list,name,at,reference,owner) uses [has,issue,seen,edge,recordDependency] {
    [has,list,name,owner] var k = has(list,name,owner);
    [recordDependency,seen,k,edge,name,reference] var ok = recordDependency(seen[k,1],edge[k],name,reference);
    [ok] if (!ok) { [issue,at,name] issue(at,"missing-dependency",name); }
    [k] return k;
}
unverified proc exact(list,at) uses [edge,seen,issue,scanEdge] {
    [list] while (list>0) {
        [scanEdge,list,edge,seen] list = scanEdge(list,edge[list],0,seen[list]);
    }
    [list] if (list<0) { [issue,at,edge,list] issue(at,"unused-dependency",edge[-list]); }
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
// Magnitude is height. Negative iff the subtree reads result.
buffer height[65536];
buffer slot[65536];
buffer target[65536];
unverified proc make(k,v,at) uses [issue,nextIndex,eTop,newExpression,markResult,op,val,loc,height] {
    [nextIndex,eTop] var e = nextIndex(eTop[0],65536);
    [e] if (!e) { [issue,at] issue(at,"limit","expressions"); }
    [newExpression,eTop,op,e,val,loc,height,markResult,k,v,at] return newExpression(
        eTop,op[e,1],val[e,1],loc[e,1],height[e,1],markResult(k,v,"id","at","span","result"),v,at);
}
unverified proc append(e,a) uses [count,issue,loc,height,childEdge,child,attachOperand,eTop] {
    [count,e] var n = count[e];
    [n] if (n>=8) { [issue,loc,e] issue(loc[e],"arity","too many arguments"); }
    [height,a] var h = height[a];
    [h] if (h>=64 || h<=-64) { [issue,loc,e] issue(loc[e],"limit","expression height"); }
    [childEdge,e,n] var edgeId = childEdge(e,n);
    [attachOperand,count,e,height,child,edgeId,eTop,a,h] return attachOperand(
        count[e,1],height[e,1],child[edgeId,1],e,eTop[0],a,h,edgeId);
}

// Children are finished before the parent is allocated. The current
// level's slots cannot be reused by any nested expression. Both input
// formats agree on edge order, unary minus and literal slice widths.
buffer pendingArgs[512];
unverified proc readOperands(k,name,at,depth,level,json) uses [operatorClass,byte,error,operandShape,take,peek,issue,graphExpr,parseExpr,pendingSlot,saveOperand,pendingArgs,eTop,need,op,val,make,takeOperand,append,currentToken] {
    [k,operatorClass,byte] var family = k=="call" ? 7 : k=="at" ? 8 : k=="slice" || k=="span" ? 9 : k=="#" ? 5 : operatorClass(byte(k,0),byte(k,1));
    [family] if (!family) { [error] error("operator"); }
    [family] var indexed = family>=8;
    [json,indexed] var close = json || indexed ? "]" : ")";
    [json,take,peek,close,currentToken] var more = json ? take(",") : peek(currentToken,"$string")!=close;
    [] var n = 0;
    [more] while (more) {
        [n] if (n>=8) { [issue,at] issue(at,"arity","too many arguments"); }
        [json,graphExpr,depth,parseExpr,level] var a = json ? graphExpr(depth+1) : parseExpr(1,depth+1,level+1);
        [pendingSlot,level,n] var p = pendingSlot(level,n);
        [saveOperand,pendingArgs,p,n,a,eTop] n = saveOperand(pendingArgs[p,1],n,a,eTop[0]);
        // Source-only colon separates the two endpoints. A graph tag
        // already determines whether the pair means a view or a string.
        [json,k,n,take] if (!json && k=="at" && n==1 && take(":")) {
            [] k = "span";
            [] family = 9;
            [] more = 1;
        } else { [take] more = take(","); }
    }
    [need,close] need(close);
    [operandShape,family,n,json] var shape = operandShape(family,n,json);
    [shape] if (!shape) { [issue,at,k] issue(at,"arity",k); }
    [shape] if (shape==2) { [] k = "neg"; }
    [shape] if (shape==3) { [] k = "slice"; }
    [k] if (k=="slice") {
        [pendingArgs,pendingSlot,level] var width = pendingArgs[pendingSlot(level,1)];
        [op,width,val] if (op[width]!="num" || val[width]<1 || val[width]>1024) {
            [issue,at,name] issue(at,"slice-length",name);
        }
    }
    [make,k,name,at] var e = make(k,name,at);
    [] var j = 0;
    [j,n] while (j<n) {
        [pendingSlot,level,j] var p = pendingSlot(level,j);
        [takeOperand,pendingArgs,p,e] var a = takeOperand(pendingArgs[p,1],e);
        [append,e,a] append(e,a);
        [j] j = j+1;
    }
    [e] return e;
}
unverified proc primary(depth,level) uses [readOperands,row,take,parseExpr,need,append,make,tokenKind,integer,readWord,currentToken] {
    [row,currentToken] var at = row(currentToken);
    [take] if (take("(")) {
        [parseExpr,depth,level] var sub = parseExpr(1,depth+1,level);
        [need] need(")");
        [sub] return sub;
    }
    [take] if (take("#")) {
        [parseExpr,depth,level] var inner = parseExpr(8,depth+1,level+1);
        [append,make,at,inner] return append(make("#",0,at),inner);
    }
    [take] if (take("!")) {
        [parseExpr,depth,level] var inner = parseExpr(8,depth+1,level+1);
        [append,make,at,inner] return append(make("!",0,at),inner);
    }
    [take] if (take("-")) {
        [tokenKind,currentToken] if (tokenKind(currentToken[0])==2) { [make,integer,at] return make("num",integer(1),at); }
        [parseExpr,depth,level] var inner = parseExpr(8,depth+1,level+1);
        [append,make,at,inner] return append(make("neg",0,at),inner);
    }
    [tokenKind,currentToken] if (tokenKind(currentToken[0])==2) { [make,integer,at] return make("num",integer(0),at); }
    [tokenKind,currentToken] if (tokenKind(currentToken[0])==3) { [make,take,at] return make("text",take(0),at); }
    [readWord] var name = readWord(1);
    [take] if (take("[")) { [readOperands,name,at,depth,level] return readOperands("at",name,at,depth,level,0); }
    [take] if (take("(")) { [readOperands,name,at,depth,level] return readOperands("call",name,at,depth,level,0); }
    [make,name,at] return make("id",name,at);
}
unverified proc parseExpr(p,depth,level) uses [error,issue,primary,prec,byte,peek,row,take,parseExpr,append,make,need,currentToken] {
    [level] if (level>=64) { [issue,row,currentToken] issue(row(currentToken),"limit","expression height"); }
    [depth] if (depth>128) { [error] error("limit"); }
    [primary,depth,level] var x = primary(depth,level);
    [peek,currentToken] var look = peek(currentToken,"$string");
    [prec,byte,look] var strength = prec(byte(look,0),byte(look,1));
    [strength,p] while (strength>=p) {
        [row,currentToken] var at = row(currentToken);
        [take] var k = take(0);
        [parseExpr,strength,depth,level] var y = parseExpr(strength+1,depth+1,level+1);
        [append,make,k,at,x,y] x = append(append(make(k,0,at),x),y);
        [peek,currentToken] look = peek(currentToken,"$string");
        [prec,byte,look] strength = prec(byte(look,0),byte(look,1));
    }
    [p,look] if (p==1 && look=="?") {
        [row,currentToken] var at = row(currentToken);
        [take] take(0);
        [parseExpr,depth,level] var whenTrue = parseExpr(1,depth+1,level+1);
        [need] need(":");
        [parseExpr,depth,level] var whenFalse = parseExpr(1,depth+1,level+1);
        [append,make,at,x,whenTrue,whenFalse] x = append(append(append(make("?:",0,at),x),whenTrue),whenFalse);
    }
    [x] return x;
}
unverified proc expr() uses [parseExpr] { [parseExpr] return parseExpr(1,0,0); }

// Common function index. Parameters and local slots are scoped per function.
buffer nf[1];
buffer fnName[1025];
buffer fnLine[1025];
buffer arity[1025];
buffer uses[1025];
buffer local[65600];
// The three namespaces have independent tables indexed by interned text.
// Zero denotes absence and cannot be registered as a symbol.
buffer fnIndex[65536];
// Read the identifier once, before publishing any part of its row.
// Intent and implementation names are allowed to coincide.
unverified proc readDeclaration(isIntent) uses [nextIndex,nf,ns,error,row,currentToken,readWord,registerSymbol,intentIndex,intentName,intentLine,fnIndex,fnName,fnLine,issue] {
    [nextIndex,isIntent,ns,nf] var id = nextIndex(isIntent ? ns[0] : nf[0],1025);
    [id] if (!id) { [error] error("limit"); }
    [row,currentToken] var at = row(currentToken);
    [readWord] var name = readWord(1);
    [] var inserted = 0;
    [isIntent] if (isIntent) {
        [registerSymbol,intentIndex,name,intentName,id,ns,intentLine,at] inserted =
            registerSymbol(intentIndex[name,1],intentName[id,1],ns,intentLine[id,1],name,id,at);
    } else {
        [registerSymbol,fnIndex,name,fnName,id,nf,fnLine,at] inserted =
            registerSymbol(fnIndex[name,1],fnName[id,1],nf,fnLine[id,1],name,id,at);
    }
    [inserted] if (!inserted) { [issue,at,name] issue(at,"duplicate",name); }
    [inserted] return inserted;
}
// Intent parameters use spec indices, raw procedure parameters use the
// disjoint tail of the function table. Keep locations after parsing ends.
buffer argLine[8200];
// Per-name slot hints are shared across functions. A hit must still match
// the name and the active prefix of the current function's local row.
buffer nameSlots[32768];

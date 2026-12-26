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
                            // A point between digits starts a binary64 fraction, so a
                            // range keeps both of its points. Graphs quote the spelling.
                            [mode,byte,src,i,digit] if (mode==1 && byte(src,i)==46 && digit(byte(src,i+1))) {
                                [i] i = i+1;
                                [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                                [byte,src,i] if (byte(src,i)==101 || byte(src,i)==69) {
                                    [byte,src,i] var mark = byte(src,i+1)==43 || byte(src,i+1)==45 ? i+2 : i+1;
                                    [digit,byte,src,mark] if (digit(byte(src,mark))) {
                                        [mark] i = mark;
                                        [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                                    }
                                }
                            }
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
unverified proc need(s) uses [readWord,issue,row,currentToken] {
    [readWord,s,issue,row,currentToken] return readWord(s) ? 0 : issue(row(currentToken),"expected",s);
}
buffer wire[1];
// A positive spelling probes a delimiter. Zero consumes any token,
// -1 reads quoted text, -2 reads a source or graph identifier.
// Only a quoted identifier requires scanning before advancing.
unverified proc readWord(request) uses [wordMode,wire,tokenKind,currentToken,nameStep,byte,tokenText,pop,cursor,tokens,nextToken,error,wordError] {
    [wordMode,request,wire,tokenKind,currentToken] var used = wordMode(request,wire[0],tokenKind(currentToken[0]));
    [used] while (used>=0) {
        [nameStep,used,byte,tokenText,currentToken] used = nameStep(used,byte(tokenText(currentToken[0]),used),1);
    }
    [pop,cursor,currentToken,tokens,nextToken,request,used] var value =
        pop(cursor,currentToken,tokens[nextToken(cursor,currentToken)],request,used);
    [value,error,wordError] return value<0 ? error(wordError(value)) : value;
}
// Mode 3 applies graph spelling rules even before the version is known.
// Leave the cursor at the offending token until all digits are accepted.
unverified proc integer(mode) uses [readWord,wire,tokenText,currentToken,integerToken,tokenKind,byte,error,integerHead,len,decimalStep,quoteInteger,decimalValue] {
    [mode,readWord] var minus = mode==2 && readWord("-");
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
    [readWord] readWord(0);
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
// A positive reference binds a name. Zero checks the entire list for
// unused declarations. Only a context query may pass -1 to read a name.
unverified proc has(list,name,at,reference,owner) uses [edgeWindow,edge,seen,scanEdge,indexEdge,edgeIndex,indexedEdge,recordDependency,edgeFault,issue] {
    [list] var d = list;
    [d] while (d>0) {
        [scanEdge,list,d,edge,name,seen,edgeWindow,owner] d = scanEdge(list,d,edge[d],name,seen[d],edgeWindow[owner]);
    }
    // Slot zero is empty. Only a failed short scan builds the index.
    [d,list] var stop = d==-65535 ? list : 0;
    [edge,stop] while (edge[stop]) {
        [indexEdge,edgeIndex,edge,stop,owner] stop = indexEdge(edgeIndex[edge[stop],1],owner,stop);
    }
    [indexedEdge,edgeIndex,name,owner,list,edgeWindow,d,stop] var k = indexedEdge(edgeIndex[name],owner,list,edgeWindow,d,stop);
    [recordDependency,seen,k,edge,name,reference] var ok = recordDependency(seen[k,1],edge[k],name,reference);
    [ok] if (!ok) {
        [issue,at,edgeFault,name,edge,k] issue(at,edgeFault(name,edge[k]),name?name:edge[k]);
    }
    [k] return k;
}
unverified proc edges() uses [nextIndex,error,need,edgeTop,readWord,declareEdge,edgeIndex,edgeWindow,issue,row,edge,currentToken,finishEdges,seen] {
    [need] need("[");
    [edgeTop,nextIndex] var base = nextIndex(edgeTop[0],65536);
    [base] if (!base) { [error] error("limit"); }
    [base] var i = base;
    [readWord] if (!readWord("]")) {
        // Parsing can resume after the contracted functions were bound.
        // Only the statement half of each name is reused by the parser.
        [edgeWindow] edgeWindow[0] = 0;
        [] var more = 1;
        [more] while (more) {
            [readWord] var name = readWord(-2);
            [declareEdge,edgeIndex,name,edge,i,base] i = declareEdge(edgeIndex[name,1],edge[i,1],base,i,name);
            [i] if (i<0) { [issue,row,name,currentToken] issue(row(currentToken),"duplicate",name); }
            [i] if (!i) { [error] error("limit"); }
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [finishEdges,edgeTop,base,i,edge,seen] return finishEdges(edgeTop,base,i,edge[i],seen[i]);
}
// Shared expression graph. Nodes have up to eight ordered operand edges.
buffer eTop[1];
buffer op[131072];
buffer val[131072];
buffer loc[131072];
buffer count[131072];
buffer child[1048576];
// Magnitude is height. Negative iff the subtree reads result.
buffer height[131072];
buffer slot[131072];
buffer target[131072];
unverified proc make(k,v,at) uses [issue,nextIndex,eTop,newExpression,markResult,op,val,loc,height] {
    [nextIndex,eTop] var e = nextIndex(eTop[0],131072);
    [e] if (!e) { [issue,at] issue(at,"limit","expressions"); }
    [newExpression,eTop,op,e,val,loc,height,markResult,k,v,at] return newExpression(
        eTop,op[e,1],val[e,1],loc[e,1],height[e,1],markResult(k,v,"id","at","span","result"),v,at);
}

// Children are finished before the parent is allocated. The current
// level's slots cannot be reused by any nested expression. Both input
// formats agree on edge order, unary minus and literal slice widths.
buffer pendingArgs[512];
// A negative name supplies the completed first child of a source operator.
// The two unused parser arguments then hold its optional second and third children.
// Otherwise positive forms are graph nodes, and -9 and -8 are source brackets and calls.
unverified proc readOperands(k,nameOrFirst,at,depth,level,form) uses [error,readWord,peek,issue,graphExpr,parseExpr,pendingSlot,saveOperand,pendingArgs,eTop,need,op,val,make,takeOperand,currentToken,readyTag,saveDirect,childEdge,attachOperand,count,height,child] {
    [] var n = 0;
    [nameOrFirst] if (nameOrFirst<0) {
        [saveDirect,pendingArgs,pendingSlot,level,nameOrFirst,depth,form,eTop] n =
            saveDirect(pendingArgs[pendingSlot(level,0),3],nameOrFirst,depth,form,eTop[0]);
        [] nameOrFirst = 0;
    } else {
        [form,error] var close = form ? (form==-8 ? ")" : "]") : error("operator");
        [form,readWord,peek,close,currentToken] var more = form>0 ? readWord(",") : peek(currentToken,"$string")!=close;
        [more] while (more) {
            [n] if (n>=8) { [issue,at] issue(at,"arity","too many arguments"); }
            [saveOperand,pendingArgs,pendingSlot,level,n,form,graphExpr,depth,parseExpr,eTop] n =
                saveOperand(pendingArgs[pendingSlot(level,n),1],n,
                    form>0 ? graphExpr(depth+1) : parseExpr(1,depth+1,level+1),eTop[0]);
            [form,n,readWord] if (form==-9 && n==1 && readWord(":")) {
                [] k = "span";
                [] form = -10;
                [] more = 1;
            } else { [readWord] more = readWord(","); }
        }
        [need,close] need(close);
        [pendingArgs,pendingSlot,level] var width = pendingArgs[pendingSlot(level,1)];
        [readyTag,k,form,n,op,width,val] var tag = readyTag(k,form,n,op[width]=="num",val[width],"neg","slice");
        [tag,issue,at,nameOrFirst,k] k = tag>0 ? tag : issue(at,tag ? "slice-length" : "arity",tag ? nameOrFirst : k);
    }
    [make,k,nameOrFirst,at] var e = make(k,nameOrFirst,at);
    [] var j = 0;
    [j,n] while (j<n) {
        [takeOperand,pendingArgs,pendingSlot,level,j,e] var a = takeOperand(pendingArgs[pendingSlot(level,j),1],e);
        [childEdge,e,j] var edgeId = childEdge(e,j);
        [attachOperand,count,e,height,child,edgeId,eTop,a] var attached = attachOperand(
            count[e,1],height[e,1],child[edgeId,1],e,eTop[0],a,height[a],edgeId);
        [attached] if (!attached) {
            [issue,at] issue(at,"limit","expression height");
        }
        [j] j = j+1;
    }
    [e] return e;
}
// The cursor is at a binary64 spelling. A source minus was consumed by the
// caller and becomes part of the literal. The spelling is left in realEdge.
unverified proc realWord(minus) uses [tokenText,currentToken,capture,put,finish,realParse,realNone,issue,row,readWord,realEdge] {
    [tokenText,currentToken] var spelling = tokenText(currentToken[0]);
    [minus] if (minus) {
        [capture] capture(); [put] put("-"); [put,spelling] put(spelling);
        [finish] spelling = finish();
    }
    [realParse,spelling] var key = realParse(spelling);
    [key,realNone] if (key==realNone()) { [issue,row,currentToken,spelling] issue(row(currentToken),"f64-literal",spelling); }
    [readWord] readWord(0);
    [realEdge,spelling] realEdge[0] = spelling;
    [key] return key;
}
// A negative literal is one node. Its value is the ordered key.
unverified proc realLiteral(minus,at) uses [realWord,make,realText,realEdge] {
    [make,realWord,minus,at] var e = make("num",realWord(minus),at);
    [realText,e,realEdge] realText[e] = realEdge[0];
    [e] return e;
}
unverified proc primary(depth,level) uses [realToken,realLiteral,tokenText,readOperands,row,readWord,parseExpr,need,make,tokenKind,integer,currentToken,peek,operatorClass,byte] {
    [row,currentToken] var at = row(currentToken);
    [readWord] if (readWord("(")) {
        [parseExpr,depth,level] var sub = parseExpr(1,depth+1,level);
        [need] need(")");
        [sub] return sub;
    }
    [peek,currentToken] var prefix = peek(currentToken,"$string");
    [operatorClass,byte,prefix] var family = operatorClass(byte(prefix,0),byte(prefix,1));
    [family] if (family>=5) {
        [readWord] readWord(0);
        [family,tokenKind,currentToken] if (family==6 && tokenKind(currentToken[0])==2) {
            [realToken,tokenText,currentToken] if (realToken(tokenText(currentToken[0]))) { [realLiteral,at] return realLiteral(1,at); }
            [make,integer,at] return make("num",integer(1),at);
        }
        [readOperands,family,prefix,at,parseExpr,depth,level] return readOperands(
            family==6 ? "neg" : prefix,-parseExpr(8,depth+1,level+1),at,0,level,0);
    }
    [tokenKind,currentToken] var category = tokenKind(currentToken[0]);
    [category,realToken,tokenText,currentToken] if (category==2 && realToken(tokenText(currentToken[0]))) { [realLiteral,at] return realLiteral(0,at); }
    [category] if (category==2) { [make,integer,at] return make("num",integer(0),at); }
    [category] if (category==3) { [make,readWord,at] return make("text",readWord(0),at); }
    [readWord] var name = readWord(-2);
    [readWord] if (readWord("[")) { [readOperands,name,at,depth,level] return readOperands("at",name,at,depth,level,-9); }
    [readWord] if (readWord("(")) { [readOperands,name,at,depth,level] return readOperands("call",name,at,depth,level,-8); }
    [make,name,at] return make("id",name,at);
}
unverified proc parseExpr(p,depth,level) uses [error,issue,primary,operandFloor,prec,byte,peek,row,readWord,parseExpr,readOperands,need,currentToken] {
    [level] if (level>=64) { [issue,row,currentToken] issue(row(currentToken),"limit","expression height"); }
    [depth] if (depth>128) { [error] error("limit"); }
    [primary,depth,level] var x = primary(depth,level);
    [] var right = 1;
    [right] while (right) {
        [peek,currentToken] var look = peek(currentToken,"$string");
        [operandFloor,prec,byte,look,p] right = operandFloor(prec(byte(look,0),byte(look,1)),p,look=="?");
        [right] if (right) {
            [row,currentToken] var at = row(currentToken);
            [readWord] var k = readWord(0);
            [parseExpr,right,depth,level] var y = parseExpr(right,depth+1,level+1);
            [right] if (right==1) {
                [need] need(":");
                [parseExpr,depth,level] var z = parseExpr(1,depth+1,level+1);
                [readOperands,at,x,y,z,level] return readOperands("?:",-x,at,y,level,z);
            }
            [readOperands,k,at,x,y,level] x = readOperands(k,-x,at,y,level,0);
        }
    }
    [x] return x;
}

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
    [readWord] var name = readWord(-2);
    [isIntent] if (isIntent) {
        [registerSymbol,intentIndex,name,intentName,id,ns,intentLine,at] id =
            registerSymbol(intentIndex[name,1],intentName[id,1],ns,intentLine[id,1],name,id,at);
    } else {
        [registerSymbol,fnIndex,name,fnName,id,nf,fnLine,at] id =
            registerSymbol(fnIndex[name,1],fnName[id,1],nf,fnLine[id,1],name,id,at);
    }
    [id] if (!id) { [issue,at,name] issue(at,"duplicate",name); }
    [id] return id;
}
// Intent parameters use spec indices, raw procedure parameters use the
// disjoint tail of the function table. Keep locations after parsing ends.
buffer argLine[8200];
// Per-name slot hints are shared across functions. A hit must still match
// the name and the active prefix of the current function's local row.
buffer nameSlots[32768];

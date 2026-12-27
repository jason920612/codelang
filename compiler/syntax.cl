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
unverified proc need(s) uses [readWord,issue,row,currentToken] {
    [readWord,s,issue,row,currentToken] return readWord(s) ? 0 : issue(row(currentToken),"expected",s);
}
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

// Sequential procedures. Each statement has a declared edge set, plus its
// predecessor in the block. Buffer writes declare the target as well.
buffer nb[1];
buffer bufName[513];
buffer bufLine[513];
buffer size[513];
buffer body[1025];
buffer stTop[1];
buffer action[16384];
buffer stLine[16384];
buffer deps[16384];
buffer lhs[16384];
buffer rhs[16384];
buffer yes[16384];
buffer no[16384];
buffer after[16384];
buffer variable[16384];
buffer varLine[16384];

// Both input formats register through the same two-way map.
buffer bufIndex[65536];
// Storage for procedures.cl. Table sizes follow this frontend's declaration limits.
// Eight origins and their signed displacements. Binding all arguments
// precedes planning. No recursive expression walk can intervene.
buffer loanTerms[16];
buffer guardPairs[16384];
buffer lastGuard[1025];
// Count temporary slots in the existing binding walk. Eager calls and
// binary operators save earlier operands. Lazy branches reuse the same slots.
buffer scratch[1025];
buffer literalCount[1025];
// A checked callee needs an ordinary boundary (1), a direct writer (2),
// both (3), or neither (0). Call slots start at zero. Only the producer
// immediately under a stream statement is marked as a direct writer.
buffer boundaryUse[1025];
buffer pureCount[1];

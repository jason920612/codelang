// The C front end retains the scalar grammar and its operand order.
buffer wire[1];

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

unverified proc bounds(s,p) uses [strings,typeToken,currentToken,readWord,wide,paramUnit,outUnit,dimension,wire,need,integer,error,lower,upper,outLo,outHi,storeBounds] {
    // Quoted integers still take the numeric path. Both spellings
    // publish one checked interval and its unit after the closing token.
    [wire] var json = wire[0]!=0;
    [json] if (json) { [need] need("["); }
    [] var lowBound = 0;
    [] var highBound = 536870912;
    [] var tag = "$string";
    [typeToken,currentToken,json] if (typeToken(currentToken,json,"string")) {
        [readWord] readWord(0);
        [strings] strings[0] = 1;
    } else {
        [integer] lowBound = integer(2);
        [need,json] need(json ? "," : "..");
        [integer] highBound = integer(2);
        [dimension] tag = dimension(1);
    }
    [json] if (json) { [need] need("]"); }
    [] var valid = 0;
    [p] if (p) {
        [storeBounds,lower,p,upper,paramUnit,lowBound,highBound,tag,wide,s] valid =
            storeBounds(lower[p,1],upper[p,1],paramUnit[p,1],lowBound,highBound,tag,wide[s]);
    } else {
        [storeBounds,outLo,s,outHi,outUnit,lowBound,highBound,tag,wide] valid =
            storeBounds(outLo[s,1],outHi[s,1],outUnit[s,1],lowBound,highBound,tag,wide[s]);
    }
    [valid] if (!valid) { [error] error("range"); }
    [] return 0;
}

// A graph local carries its width and type in one bracketed record.
// Formal views carry a separate width, after the type in a graph and
// before it in source. Only a local can name a length parameter.
unverified proc readRange(i) uses [cellOwner,declareWidth,viewCells,strings,typeToken,storeBounds,lengthName,dimension,indexUnit,varUnit,readWord,typed,wire,need,extent,error,varLo,varHi,integer,currentToken] {
    [wire] var json = wire[0]!=0;
    [cellOwner,i] var owner = cellOwner(i);
    [owner,json,readWord] if (json ? !owner || readWord(",") : readWord("[")) {
        [json] if (json) { [need] need("["); }
        [owner,typeToken,currentToken,json] if (!owner && typeToken(currentToken,json,0)) { [lengthName,i,readWord] lengthName[i] = readWord(-2); }
        else {
            [declareWidth,extent,i,viewCells,owner,integer,json] var valid =
                declareWidth(extent[i,1],viewCells[owner,1],integer(0),owner,json);
            [valid] if (!valid) { [error] error("array-size"); }
        }
        [json,owner] if (json && !owner) { [need] need(","); }
        else { [indexUnit,i,dimension] indexUnit[i] = dimension(1); [need] need("]"); }
    }
    [owner,json,readWord] if (!owner && (json || readWord(":"))) {
        [typed,i] typed[i] = 1;
        [typeToken,currentToken,json] if (typeToken(currentToken,json,"string")) {
            [extent,i,lengthName,indexUnit] if (extent[i] || lengthName[i] || indexUnit[i]) { [error] error("string-array"); }
            [readWord] readWord(0);
            [strings] strings[0] = 1;
            [storeBounds,varLo,i,varHi,varUnit] storeBounds(varLo[i,1],varHi[i,1],varUnit[i,1],0,536870912,"$string",1);
        } else {
            [varLo,i,integer] varLo[i] = integer(2);
            [need,json] need(json ? "," : "..");
            [varHi,i,integer] varHi[i] = integer(2);
            [varLo,i,varHi] if (varLo[i]>varHi[i]) { [error] error("range"); }
            [json] if (json) {
                [readWord] if (readWord(",")) {
                    [varUnit,i,readWord,dimension] varUnit[i] = readWord("null") ? 0 : dimension(0);
                    [indexUnit,i,dimension] indexUnit[i] = dimension(1);
                    [indexUnit,i,extent,lengthName] if (indexUnit[i] && !extent[i] && !lengthName[i]) { [error] error("index-unit"); }
                }
            } else { [varUnit,i,dimension] varUnit[i] = dimension(1); }
        }
        [json] if (json) { [need] need("]"); [need] need(","); }
    }
    [] return 0;
}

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
unverified proc primary(depth,level) uses [readOperands,row,readWord,parseExpr,need,make,tokenKind,integer,currentToken,peek,operatorClass,byte] {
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
            [make,integer,at] return make("num",integer(1),at);
        }
        [readOperands,family,prefix,at,parseExpr,depth,level] return readOperands(
            family==6 ? "neg" : prefix,-parseExpr(8,depth+1,level+1),at,0,level,0);
    }
    [tokenKind,currentToken] var category = tokenKind(currentToken[0]);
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

// Decode one row. A source expression statement begins with a name,
// so its first expression is an assignment target or the complete call.
unverified proc procBlock(safe,json) uses [need,storeRow,stTop,error,stLine,row,currentToken,deps,edges,readWord,tokens,nextToken,cursor,sourceAction,tokenKind,tokenText,graphExpr,action,varLine,variable,readRange,op,lhs,rhs,actionError] {
    [json] if (json) { [need] need("["); }
    [storeRow,stTop] var i = storeRow(stTop,16383);
    [i] if (!i) { [error] error("limit"); }
    [stLine,i,row,currentToken] stLine[i] = row(currentToken);
    [deps,i,edges] deps[i] = edges();
    [] var k = 0;
    [] var first = 0;
    [json] if (json) {
        [need] need(",");
        [readWord] k = readWord(-1);
        [need] need(",");
    } else {
        [tokens,nextToken,cursor,currentToken] var ahead = tokens[nextToken(cursor,currentToken)];
        // Only identifiers are keywords. A malformed numeric spelling
        // can exceed the string limit and must still reach integer().
        [sourceAction,currentToken,safe,tokenKind,ahead,tokenText] if (tokenKind(currentToken[0])==1 && sourceAction(
            tokenText(currentToken[0]),safe,tokenKind(ahead),tokenText(ahead)=="=" || tokenText(ahead)=="[")) {
            [readWord] k = readWord(0);
        } else {
            [graphExpr,json] first = graphExpr(json);
            [readWord] k = readWord("=") ? "set" : "do";
        }
    }
    [action,i,k] action[i] = k;
    [k] if (k=="var") {
        [varLine,i,row,currentToken] varLine[i] = row(currentToken);
        [variable,i,readWord] variable[i] = readWord(-2);
        [json] if (json) { [need] need(","); }
        [safe] if (safe) { [readRange,i] readRange(i); }
        [json] if (!json) { [need] need("="); }
    }
    [k] if (k=="set") {
        [json] if (json) { [graphExpr,json] first = graphExpr(json); }
        [op,first] if (op[first]!="id" && op[first]!="at") { [error] error("assignment"); }
        [lhs,i,first] lhs[i] = first;
        [json] if (json) { [need] need(","); }
    }
    [k] var branch = k=="if" || k=="while";
    [branch,json] if (branch && !json) { [need] need("("); }
    [rhs,i,k,json,first,graphExpr] rhs[i] = !json && k=="do" ? first : graphExpr(json);
    [branch] if (branch) {
        [need,json] need(json ? "," : ")");
    } else {
        [actionError,k,safe,json,op,rhs,i] var fault = actionError(k,safe,json,op[rhs[i]]=="call");
        [fault] if (fault!="") { [error,fault] error(fault); }
        [json] if (!json) { [need] need(";"); }
    }
    [i] return i;
}

// Depth zero selects the source parser. Graph roots start at one.
unverified proc graphExpr(depth) uses [readOperands,parseExpr,graphTag,issue,row,tokenKind,make,readWord,integer,tokenText,alpha,need,byte,currentToken] {
    [depth] if (!depth) { [parseExpr] return parseExpr(1,0,0); }
    [row,currentToken] var at = row(currentToken);
    [depth] if (depth>64) { [issue,at] issue(at,"limit","expression height"); }
    [tokenKind,alpha,byte,tokenText,currentToken] if (tokenKind(currentToken[0])==3 && alpha(byte(tokenText(currentToken[0]),0))) { [make,readWord,at] return make("id",readWord(-2),at); }
    [readWord] if (!readWord("[")) { [make,integer,at] return make("num",integer(2),at); }
    [readWord] var k = readWord(-1);
    [graphTag,k] var form = graphTag(k);
    [form] if (form>=8) { [need] need(","); }
    [form] if (form==11) {
        [readWord] var value = readWord(-1);
        [need] need("]");
        [make,value,at] return make("text",value,at);
    }
    [readOperands,k,form,readWord,at,depth] return readOperands(k,form>=8 ? readWord(-2) : 0,at,depth,depth-1,form);
}

// Source and graph blocks publish one linked sequence. At the outer
// checked source block the caller owns the optional proof and closing brace.
unverified proc graphBlock(depth,safe) uses [error,wire,need,readWord,peek,currentToken,procBlock,after,action,invLine,row,invDeps,edges,invExpr,graphExpr,rankLine,rankDeps,rankExpr,yes,graphBlock,no] {
    [depth] if (depth>48) { [error] error("limit"); }
    [wire] var json = wire[0]!=0;
    [need,json] need(json ? "[" : "{");
    [] var first = 0;
    [] var tail = 0;
    [json,readWord] var more = !json || !readWord("]");
    [json,more,safe,depth,peek,currentToken,readWord] while (json ? more : safe && !depth ? peek(currentToken,"$string")=="[" : !readWord("}")) {
        [procBlock,safe,json] var i = procBlock(safe,json);
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [i] tail = i;
        [action,i] var k = action[i];
        [k] if (k=="if" || k=="while") {
            [safe,k] if (safe && k=="while") {
                [invLine,i,row,currentToken] invLine[i] = row(currentToken);
                [json] if (json) { [need] need("["); }
                else { [readWord] if (!readWord("invariant")) { [error] error("loop-invariant"); } }
                [invDeps,i,edges] invDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [invExpr,i,json,graphExpr] invExpr[i] = graphExpr(json);
                [need,json] need(json ? "," : ";");
                [rankLine,i,row,currentToken] rankLine[i] = row(currentToken);
                [json,readWord] if (!json && !readWord("decreases")) { [error] error("loop-decreases"); }
                [rankDeps,i,edges] rankDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [rankExpr,i,json,graphExpr] rankExpr[i] = graphExpr(json);
                [json] if (json) { [need] need("]"); }
                [need,json] need(json ? "," : ";");
            }
            [yes,i,graphBlock,depth,safe] yes[i] = graphBlock(depth+1,safe);
            [k,json,readWord] if (k=="if" && (json || readWord("else"))) {
                [json] if (json) { [need] need(","); }
                [no,i,graphBlock,depth,safe] no[i] = graphBlock(depth+1,safe);
            }
        }
        [json] if (json) { [need] need("]"); [readWord] more = readWord(","); }
    }
    [json,first] if (json && first) { [need] need("]"); }
    [first] return first;
}

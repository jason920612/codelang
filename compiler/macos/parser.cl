// Index 0 is the shared graph version. In a checked source statement
// the other fields hold the one-based lane (0 when inactive), common
// width, saved cursor, saved token and number of normalized slices.
buffer wire[6];
buffer digitsState[4];

// Modes 0..3 read individual literals. ArmSubscript selects the two
// completed integer operands at a parser level instead. In this case
// return the number of children for the access, without reading input.
// Mode 3 applies graph spelling rules even before the version is known.
// Leave the cursor at the offending token until all digits are accepted.
unverified proc integer(mode) uses [armLane,wire,eTop,pendingArgs,op,val,loc,height,armDisplacement,error,readWord,armSpelling,currentToken,armBegin,len,byte,armDigit,armIndexError,armNumber,digitsState,armValue] {
    [mode] if (mode>3) {
        [eTop] var w=eTop[0];
        [w] var base=w-1;
        [armLane,wire,eTop,pendingArgs,mode,op,base,val,loc,w,height,armDisplacement] var n=armLane(
            wire,eTop,pendingArgs[mode-8,2],op[base,2],val[base,2],loc[w,1],height[w,1],
            armDisplacement(val[base,2],op[base],"num",wire));
        [n,error,armIndexError] return n<0 ? error(armIndexError(n)) : n;
    }
    [mode,readWord] var minus=mode==2 && readWord("-");
    [armSpelling,currentToken] var raw=armSpelling(currentToken);
    [armBegin,digitsState,currentToken,mode,wire,minus,len,raw,byte] var form=armBegin(
        digitsState,currentToken,mode,wire,minus,len(raw),byte(raw,0),byte(raw,1));
    [digitsState] while (digitsState[0]) {
        [armDigit,digitsState,byte,raw,form] armDigit(digitsState,byte(raw,digitsState[1]),form);
    }
    [armNumber,digitsState,form] if (!armNumber(digitsState,form)) { [error,form] error(form ? "range" : "expected-integer"); }
    [readWord] readWord(0);
    [digitsState,armValue,form] return armValue(digitsState,form);
}

// A negative name supplies the completed first child of a source operator.
// The two unused parser arguments then hold its optional second and third children.
// Positive forms are graph nodes. -8 is a source call, -9 a bracket,
// -10 a span, and -11 a prepared access or subscript addition.
unverified proc readOperands(k,nameOrFirst,at,depth,level,form) uses [armDelay,armTagError,issue,armPayload,armOperandFloor,wire,error,readWord,peek,graphExpr,parseExpr,pendingSlot,saveOperand,pendingArgs,eTop,need,op,val,make,currentToken,readyTag,armOperands,childEdge,armConsume,count,height,child] {
    [pendingSlot,level] var base=pendingSlot(level,0);
    [armOperands,pendingArgs,base,nameOrFirst,depth,form,eTop] var n=
        armOperands(pendingArgs[base,3],nameOrFirst,depth,form,eTop);
    [n] if (!n) {
        [wire] var serial=wire[5];
        [form,error] var close=form ? (form== -8 ? ")" : "]") : error("operator");
        [form,readWord,peek,close,currentToken] var more=form>0 ? readWord(",") : peek(currentToken,"$string")!=close;
        [more] while (more) {
            [n] if (n>=8) { [error] return error("arity"); }
            [saveOperand,pendingArgs,base,level,n,form,graphExpr,depth,parseExpr,eTop,armOperandFloor] n =
                saveOperand(pendingArgs[base+n,1],n,
                    form>0 ? graphExpr(depth+1) : parseExpr(armOperandFloor(form),depth+1,level+1),eTop[0]);
            [form,n,readWord] if (form== -9 && n==1 && readWord(":")) {
                [] k="span";
                [] form= -10;
            } else { [readWord] more=readWord(","); }
        }
        [need,close] need(close);
        [pendingArgs,base] var width=pendingArgs[base+1];
        // Keep both children pending across parentheses until we know
        // if the slice is borrowed. A changed serial means a nested lane.
        [armDelay,readyTag,k,form,n,op,width,val,wire,serial,at,nameOrFirst] k=armDelay(
            readyTag(k,form,n,op[width]=="num",val[width],"neg","slice"),wire,serial,"slice",at,nameOrFirst);
        [k] if (k<=0) {
            [k,issue,at,armTagError,nameOrFirst] return k< -2 ? k : issue(at,armTagError(k),nameOrFirst);
        }
    }
    [make,k,nameOrFirst,at,armPayload] var e=make(k,armPayload(nameOrFirst),at);
    [] var j=0;
    [j,n] while (j<n) {
        [armConsume,count,height,child,childEdge,e,eTop,pendingArgs,base,j] j=armConsume(
            count[e,1],height[e,1],child[childEdge(e,j),1],e,eTop,pendingArgs[base+j,1],height[pendingArgs[base+j]],j);
        [j] if (j<0) { [error] return error("limit"); }
    }
    [e] return e;
}
unverified proc primary(depth,level,borrow) uses [armSourceRow,currentToken,integer,armSubscript,readOperands,armAccess,armAtom,tokens,nextToken,cursor,graphExpr,readWord,armTake,parseExpr,need,armForm,make] {
    [armSourceRow,depth,currentToken] var at=armSourceRow(depth,currentToken);
    [depth] if (depth<0) {
        [borrow,integer,level,armSubscript] var n=borrow<0 ? 0 : integer(armSubscript(level));
        [readOperands,armAccess,n,depth,at,level] return readOperands(armAccess(n),-depth,at,
            n==2 ? readOperands("+",0,at,2,level,-11) : n,level,-11);
    }
    [armAtom,currentToken,tokens,nextToken,cursor] var k=armAtom(currentToken,tokens[nextToken(cursor,currentToken)],"(","-","!","#","neg");
    [k] if (k< -1) { [graphExpr,k] return graphExpr(k); }
    [readWord,armTake,k] var name=readWord(armTake(k));
    [k] if (k== -1) {
        [parseExpr,depth,level] var sub=parseExpr(0,depth+1,level);
        [need] need(")");
        [sub] return sub;
    }
    [k] if (k) {
        [readOperands,k,at,parseExpr,depth,level] return readOperands(k,-parseExpr(8,depth+1,level+1),at,0,level,0);
    }
    [readWord] var form=readWord("[") ? -9 : readWord("(") ? -8 : 0;
    [form,readOperands,armForm,name,at,depth,level,make] return form ?
        readOperands(armForm(form),name,at,depth,level,form) : make("id",name,at);
}
// Floor zero passes parentheses through. A negative floor borrows only
// a complete argument. A real operator always requests a scalar lane.
unverified proc parseExpr(p,depth,level) uses [error,primary,armFloor,armSymbol,row,readWord,parseExpr,readOperands,need,currentToken] {
    [depth,level] if (level>=64 || depth>128) { [error] error("limit"); }
    [primary,depth,level] var x=primary(depth,level,0);
    [] var right=1;
    [right] while (right) {
        [armFloor,armSymbol,currentToken,p] right=armFloor(armSymbol(currentToken),p);
        [x,p,right] if (x<0 && (p || right)) {
            [x,p,right,primary,level] x=primary(x,level,right ? 1 : p);
        }
        [right] if (right) {
            [row,currentToken] var at=row(currentToken);
            [readWord] var k=readWord(0);
            [parseExpr,right,depth,level] var y=parseExpr(right,depth+1,level+1);
            [] var z=0;
            [right] if (right==1) {
                [need] need(":");
                [] k="?:";
                [parseExpr,depth,level] z=parseExpr(1,depth+1,level+1);
            }
            [readOperands,k,at,x,y,z,level] x=readOperands(k,-x,at,y,level,z);
        }
    }
    [x] return x;
}

// Decode one row. A source expression statement begins with a name,
// so its first expression is an assignment target or the complete call.
unverified proc procBlock(safe,json) uses [armStart,wire,need,storeRow,stTop,error,stLine,row,currentToken,deps,edges,readWord,tokens,nextToken,cursor,armHead,armSymbol,armTarget,graphExpr,action,varLine,variable,readRange,op,lhs,rhs,actionError] {
    [json] if (json) { [need] need("["); }
    [storeRow,stTop] var i = storeRow(stTop,16383);
    [stLine,i,wire,row,currentToken,error] stLine[i] = i ? (wire[1] ? stLine[i-1] : row(currentToken)) : error("limit");
    [deps,i,wire,edges] deps[i] = wire[1] ? deps[i-1] : edges();
    [] var k = 0;
    [] var first = 0;
    [json] if (json) {
        [need] need(",");
        [readWord] k = readWord(-1);
        [need] need(",");
    } else {
        // Only identifiers are keywords. A malformed numeric spelling
        // can exceed the string limit and must still reach integer().
        [armHead,currentToken,safe,tokens,nextToken,cursor,armSymbol,armStart,wire] k=armStart(wire,cursor,currentToken,safe,armHead(
            armSymbol(currentToken),safe,tokens[nextToken(cursor,currentToken)],"=","["));
        [k] if (k) {
            [readWord] k = readWord(0);
        } else {
            [graphExpr] first = graphExpr(0);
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
        [lhs,i,json,first,graphExpr] lhs[i] = json ? graphExpr(1) : first;
        [armTarget,op,lhs,i] if (!armTarget(op[lhs[i]])) { [error] error("assignment"); }
        [json] if (json) { [need] need(","); }
    }
    [k] var branch = k=="if" || k=="while";
    [branch,json] if (branch && !json) { [need] need("("); }
    [rhs,i,k,json,first,graphExpr] rhs[i] = first && k=="do" ? first : graphExpr(json);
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
// Negative depths share the literal decoder with source atoms.
unverified proc graphExpr(depth) uses [readOperands,parseExpr,graphTag,issue,row,make,readWord,integer,tokenText,armLiteral,armLiteralKind,need,byte,currentToken] {
    [depth] if (!depth) { [parseExpr] return parseExpr(1,0,0); }
    [row,currentToken] var at = row(currentToken);
    [depth] if (depth>64) { [issue,at] issue(at,"limit","expression height"); }
    [readWord] if (!readWord("[")) {
        [armLiteral,depth,currentToken,byte,tokenText] var mode=armLiteral(depth,currentToken,byte(tokenText(currentToken[0]),0));
        [make,armLiteralKind,mode,readWord,integer,at] return make(armLiteralKind(mode),mode<0 ? readWord(mode) : integer(mode),at);
    }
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
unverified proc graphBlock(depth,safe) uses [armReplay,armBlockKind,cursor,error,wire,need,readWord,peek,currentToken,procBlock,after,action,invLine,row,invDeps,edges,invExpr,graphExpr,rankLine,rankDeps,rankExpr,yes,graphBlock,no] {
    [depth] if (depth>48) { [error] error("limit"); }
    [wire] var json = wire[0]!=0;
    [need,json] need(json ? "[" : "{");
    [] var first = 0;
    [] var tail = 0;
    [json,readWord] var more = json && !readWord("]");
    [json,more,safe,depth,peek,currentToken,readWord,wire] while (json ? more : wire[1] || (safe && !depth ? peek(currentToken,"$string")=="[" : !readWord("}"))) {
        [procBlock,safe,json] var i = procBlock(safe,json);
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [i] tail = i;
        [armReplay,wire,cursor,currentToken,action,i,safe,armBlockKind] var k =
            armReplay(wire,cursor,currentToken,armBlockKind(action[i],safe));
        [k] if (k) {
            [k] if (k==2) {
                [invLine,i,row,currentToken] invLine[i] = row(currentToken);
                [json,readWord] if (!readWord(json ? "[" : "invariant")) { [error] error("loop-invariant"); }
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
            [k,json,need,readWord] if (k==1 && (json ? !need(",") : readWord("else"))) {
                [no,i,graphBlock,depth,safe] no[i] = graphBlock(depth+1,safe);
            }
        }
        [json] if (json) {
            [need] need("]");
            [readWord,need] more = readWord(",") || need("]");
        }
    }
    [first] return first;
}

// Zeroed Stage A metadata buffers for the legacy macos.clproj frontend.
buffer effectList[1409];
buffer divergesFn[1409];

// Intent contracts and pure dataflow nodes. Intent and implementation
// names resolve after parsing, so either order is legal.
buffer ns[1];
buffer wide[1025];
buffer intentName[1025];
buffer intentLine[1025];
buffer impl[1025];
buffer spec[1025];
buffer contract[1025];
buffer exempt[1025];
buffer inputs[1025];
buffer parameter[8200];
buffer lower[8200];
buffer upper[8200];
buffer outLo[1025];
buffer outHi[1025];
buffer pre[1025];
buffer post[1025];
buffer multiResult[1025];
buffer nodeCount[1025];
buffer nodeName[32800];
buffer nodeLine[32800];
buffer nodeExpr[32800];
buffer nodeDeps[32800];
buffer split[1025];
buffer splitSlot[1025];
buffer cut[1025];
buffer splitLine[1025];
buffer preLine[1025];
buffer postLine[1025];
buffer nodeIdLine[32800];

// The caller supplies an opening brace, a comma or zero when the
// separator has already been consumed to inspect an optional key.
unverified proc field(key,lead) uses [readWord,issue,row,need,currentToken] {
    [lead] if (lead) { [need,lead] need(lead); }
    [readWord,key,need,issue,row,currentToken] return readWord(-1)==key ?
        need(":") : issue(row(currentToken),"expected-field",key);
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
buffer intentIndex[65536];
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

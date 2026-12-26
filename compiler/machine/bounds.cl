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
// The named output is the last view in the logical signature. The
// machine returns its pointer, while result in ensures is its length.
buffer heapResult[1025];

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
unverified proc graphExpr(depth) uses [realCast,realUnchecked,realToken,realLiteral,readOperands,parseExpr,graphTag,issue,row,tokenKind,make,readWord,integer,tokenText,alpha,need,byte,currentToken] {
    [depth] if (!depth) { [parseExpr] return parseExpr(1,0,0); }
    [row,currentToken] var at = row(currentToken);
    [depth] if (depth>64) { [issue,at] issue(at,"limit","expression height"); }
    [tokenKind,alpha,byte,tokenText,currentToken] if (tokenKind(currentToken[0])==3 && alpha(byte(tokenText(currentToken[0]),0))) { [make,readWord,at] return make("id",readWord(-2),at,0,0); }
    [tokenKind,realToken,tokenText,currentToken] if (tokenKind(currentToken[0])==3 && realToken(tokenText(currentToken[0]))) { [realLiteral,at] return realLiteral(0,at); }
    [readWord] if (!readWord("[")) { [make,integer,at] return make("num",integer(2),at,0,0); }
    [readWord] var k = readWord(-1);
    [realCast,k] var cast=realCast(k);
    [cast,realUnchecked] if (cast>8 && cast<17 || cast==18 || cast && realUnchecked[0]) { [issue,at,k] issue(at,"type",k); }
    [cast,graphTag,k] var form = cast ? 7 : graphTag(k);
    [form] if (form>=8) { [need] need(","); }
    [form] if (form==11) {
        [readWord] var value = readWord(-1);
        [need] need("]");
        [make,value,at] return make("text",value,at,0,0);
    }
    [readOperands,k,form,readWord,at,depth] return readOperands(k,form>=8 ? readWord(-2) : 0,at,depth,depth-1,form);
}
buffer intentIndex[65536];
// One endpoint of a range. A binary64 spelling yields its key and
// leaves the text in realEdge. An integer endpoint clears it.
unverified proc rangeEdge() uses [wire,realEdge,readWord,tokenKind,currentToken,realToken,tokenText,realWord,integer] {
    [wire] var json = wire[0]!=0;
    [realEdge] realEdge[0] = 0;
    [json,readWord] var minus = !json && readWord("-");
    [tokenKind,currentToken,json,realToken,tokenText] if (tokenKind(currentToken[0])==(json ? 3 : 2) && realToken(tokenText(currentToken[0]))) {
        [realWord,minus] return realWord(minus);
    }
    [minus,integer] return minus ? integer(1) : integer(2);
}
// Both endpoints of a declared range, or the keyword f64 for every finite
// value. The low bound is returned and the high bound left in realEdge[1].
// Row zero records the output of signature s. A local row has no signature.
unverified proc rangeBounds(d,s) uses [wordLimit,tokenText,tokenKind,peek,realApply,realNone,wide,wire,typeToken,currentToken,readWord,rangeEdge,realEdge,need,error,realVar,realLow,realHigh,realTyped,realOutLow,realOutHigh] {
    [wire] var json = wire[0]!=0;
    [] var lowBound = -9218868437227405311;
    [] var highBound = 9218868437227405311;
    [] var lowText = "-1.7976931348623157e308";
    [] var highText = "1.7976931348623157e308";
    [typeToken,currentToken,json] var single=typeToken(currentToken,json,"f32");
    [] var full=0;
    [json,typeToken,currentToken,wordLimit,tokenText] var maximumWord=!json && typeToken(currentToken,0,0) ?
        wordLimit(tokenText(currentToken[0])) : 0;
    [maximumWord] if (maximumWord) {
        [readWord] readWord(0);
        [] lowBound=0;
        [maximumWord] highBound=maximumWord;
        [] lowText=0;
        [] highText=0;
        [] full=1;
    } else {
        [single] if (single) {
            [readWord] readWord(0);
            [json] if (json) { [need] need(","); }
            [json,tokenKind,currentToken,peek] full=!json && tokenKind(currentToken[0])!=2 && peek(currentToken,"$string")!="-";
            [full] if (full) {
                [] lowBound= -5183643170566569984;
                [] highBound=5183643170566569984;
                [] lowText="-3.4028234663852886e38";
                [] highText="3.4028234663852886e38";
            }
        } else {
            [json,typeToken,currentToken] full=!json && typeToken(currentToken,0,"f64");
            [full] if (full) { [readWord] readWord(0); }
        }
    }
    [full] if (!full) {
        [rangeEdge] lowBound = rangeEdge();
        [realEdge] lowText = realEdge[0];
        [need,json] need(json ? "," : "..");
        [rangeEdge] highBound = rangeEdge();
        [realEdge] highText = realEdge[0];
        [lowText,highText] if ((lowText!=0)!=(highText!=0)) { [error] error("range"); }
    }
    [single,full] if (single && !full) {
        [lowText] if (!lowText) { [error] error("f32-range"); }
        [realApply,lowBound] lowBound=realApply(8,lowBound,0);
        [realApply,highBound] highBound=realApply(8,highBound,0);
        [lowBound,highBound,realNone] if (lowBound==realNone() || highBound==realNone()) { [error] error("f32-range"); }
    }
    [s,lowText,wide] if (s && lowText && !wide[s]) { [error] error("f64-width"); }
    [d] if (d) {
        [realVar,d,single,lowText] realVar[d] = single ? 2 : lowText!=0;
        [realLow,d,lowText] realLow[d] = lowText;
        [realHigh,d,highText] realHigh[d] = highText;
        [s] if (!s) { [realTyped,d] realTyped[d] = 1; }
    } else {
        [realOutLow,s,single,lowText] realOutLow[s] = single ? -lowText : lowText;
        [realOutHigh,s,highText] realOutHigh[s] = highText;
    }
    [realEdge,highBound] realEdge[1] = highBound;
    [lowBound] return lowBound;
}
unverified proc bounds(s,p) uses [mRecordSymbol,intentName,cursor,tokens,setToken,mRecords,mVariantName,mVariantMember,mVariantLimit,tokenKind,tokenText,issue,row,heapSignature,heapResult,inputs,parameter,lengthName,lengthSlot,rangeBounds,realEdge,parameterRow,strings,typeToken,currentToken,readWord,wide,paramUnit,outUnit,dimension,wire,need,error,lower,upper,outLo,outHi,storeBounds] {
    // Quoted integers still take the numeric path. Both spellings
    // publish one checked interval and its unit after the closing token.
    [wire] var json = wire[0]!=0;
    [json] if (json) { [need] need("["); }
    [] var resume=0;
    [json,p,s,mRecords] if (!json && (!p || p==s*8) && mRecords["@result"]) {
        [mRecords,mRecordSymbol,intentName,s] var returning=mRecords[mRecordSymbol(intentName[s],"@result",0)];
        [returning] if (returning) {
            [returning] var schema=returning/65536;
            [readWord,schema] if (readWord(-2)!=schema) { [issue,row,currentToken,schema] issue(row(currentToken),"record-return-type",schema); }
            [cursor] resume=cursor[0];
            [mRecords,schema] var layout=mRecords[schema];
            [layout] var pos=layout/16/1048576;
            [layout] var stop=layout/16%1048576;
            [pos,stop,tokenText,tokens,returning] while (pos<stop && tokenText(tokens[pos])!=returning%65536) {
                [pos,stop,tokenText,tokens] while (pos<stop && tokenText(tokens[pos])!=",") { [pos] pos=pos+1; }
                [pos] pos=pos+1;
            }
            [pos,stop,tokenText,tokens] if (pos+2>=stop || tokenText(tokens[pos+1])!=":") { [error] error("record-return-field"); }
            [setToken,cursor,currentToken,pos,tokens] setToken(cursor,currentToken,pos+2,tokens[pos+2]);
        }
    }
    [p] if (!p) {
        // Signature rows are reused by separate compilation.
        [heapResult,s] heapResult[s]=0;
        [json,mRecords,tokenKind,currentToken,tokenText] if (!json && mRecords["@variant"] &&
                tokenKind(currentToken[0])==1 && mRecords[tokenText(currentToken[0])]>=16777216) {
            [tokenText,currentToken] var schema=tokenText(currentToken[0]);
            [mVariantName,schema] var unitId=mVariantName(schema);
            [mRecords,mVariantMember,schema] var stride=mRecords[mVariantMember(schema,":")];
            [stride] if (!stride) { [issue,row,currentToken,schema] issue(row(currentToken),"variant-output",schema); }
            [readWord] readWord(-2);
            [storeBounds,outLo,s,outHi,outUnit,mVariantLimit,mRecords,unitId,stride,wide] return
                storeBounds(outLo[s,1],outHi[s,1],outUnit[s,1],0,mVariantLimit(mRecords[unitId],stride),unitId,wide[s]);
        }
        [typeToken,currentToken,json] if (typeToken(currentToken,json,"heap")) {
            [readWord] readWord(0);
            [json] if (json) { [need] need(","); }
            [row,currentToken] var outputLine=row(currentToken);
            [readWord] var outputName=readWord(-2);
            [json] if (json) { [need] need("]"); }
            [s,inputs] var last=s*8+inputs[s]-1;
            [heapResult,s,heapSignature,inputs,parameter,last,outputName,lengthName,lower,upper] heapResult[s]=heapSignature(
                s,inputs[s],parameter[last]==outputName,lengthName[16384+last]!=0,lower[last]<=0 && upper[last]>=0);
            [heapResult,s] if (!heapResult[s]) { [issue,outputLine,outputName] issue(outputLine,"heap-result",outputName); }
            [s,lengthSlot,last] var sizePos=s*8+lengthSlot[16384+last];
            [storeBounds,outLo,s,outHi,outUnit,lower,sizePos,upper,paramUnit,wide] return
                storeBounds(outLo[s,1],outHi[s,1],outUnit[s,1],lower[sizePos],upper[sizePos],paramUnit[sizePos],wide[s]);
        }
    }
    [] var lowBound = 0;
    [] var highBound = 536870912;
    [] var tag = "$string";
    [typeToken,currentToken,json] if (typeToken(currentToken,json,"string")) {
        [readWord] readWord(0);
        [strings] strings[0] = 1;
    } else {
        [rangeBounds,p,parameterRow,s] lowBound = rangeBounds(p ? parameterRow(p) : 0,s);
        [realEdge] highBound = realEdge[1];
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
    [resume] if (resume) { [setToken,cursor,currentToken,resume,tokens] setToken(cursor,currentToken,resume,tokens[resume]); }
    [valid] if (!valid) { [error] error("range"); }
    [] return 0;
}

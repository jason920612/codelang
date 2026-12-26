// Print source (0), graph (1), a C expression (2) or an owned C string (3).
unverified proc showExpr(e,mode) uses [callHead,operatorText,graphTag,operatorClass,byte,outUnit,spec,extent,target,len,literalCode,literalRun,literalEnd,op,val,put,num,quote,slot,count,showExpr,child,showNumber] {
    [op,e] var k = op[e];
    [slot,e] var idx = slot[e];
    [val,e] var v = val[e];
    // An owned return or local can consume a fresh value directly.
    // All other string expressions are borrowed for this expression only.
    [mode] var native = mode>=2;
    [mode] if (mode==3) {
        [k,idx] if (k!="call" && k!="span" && !(k=="+" && idx==3)) {
            [put] put("cl_text_join("); [showExpr,e] showExpr(e,2);
            [put] return put(",\"\")");
        }
    }
    [k] if (k=="num") {
        [native] if (native) { [put] put("("); }
        [put,showNumber,v,mode] stream put(showNumber(v,mode,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
        [native,put] return native ? put(")") : 0;
    }
    [k] if (k=="id") {
        [native] if (native) { [put] put("v"); [num,idx] return num(idx); }
        [mode,quote,v,put] return mode ? quote(v) : put(v);
    }
    // A graph always prefixes each child with a comma. Other calls
    // separate arguments and borrow the result only for a C string.
    [mode,k] if (mode==1 || k=="call") {
        [mode] if (mode==1) {
            [put] put("["); [quote,k] quote(k=="neg" ? "-" : k);
            [graphTag,k] if (graphTag(k)>=8) { [put] put(","); [quote,v] quote(v); }
        } else {
            [put,callHead,v,native] stream put(callHead(v,native));
        }
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [put,mode,j] put(mode==1 ? "," : j ? ", " : "");
            [showExpr,child,e,j,mode] showExpr(child[e*8+j],mode==3 ? 2 : mode);
            [j] j = j+1;
        }
        [put,mode,outUnit,spec,target,e] return put(mode==1 ? "]" :
            mode==2 && outUnit[spec[target[e]]]=="$string" ? ").data" : ")");
    }
    [k] if (k=="text") {
        [mode] if (!mode) { [quote,v] return quote(v); }
        [put] put("\"");
        [] var start = 0;
        [] var i = 0;
        [i,len,v] while (i<=len(v)) {
            [literalCode,byte,v,i] var code = literalCode(byte(v,i));
            [code] if (code>=0) {
                [start,i] if (start<i) { [put,literalRun,v,start,i] stream put(literalRun(v,start,i)); }
                [put,literalEnd,code] stream put(literalEnd(code,"01234567"));
                [i] start = i+1;
            }
            [i] i = i+1;
        }
        [] return 0;
    }
    [child,e] var x = child[e*8];
    [child,e] var y = child[e*8+1];
    [k] if (k=="#") {
        [put,native] put(native ? "((long long)cl_text_length(" : "#(");
        [showExpr,x,mode] showExpr(x,mode);
        [put,native] return put(native ? "))" : ")");
    }
    // These three C helpers have the same pair of expression arguments.
    // A span also needs its source. Only comparisons yield a scalar.
    [native] if (native) {
        [idx,operatorClass,byte,k] var comparing = idx && operatorClass(byte(k,0),byte(k,1))==3;
        [comparing,k,idx] if (comparing || k=="span" || k=="+" && idx==3) {
            [k] if (k=="span") {
                [put] put("cl_text_span(v"); [num,idx] num(idx); [put] put(",");
            } else {
                [put,comparing] put(comparing ? "(cl_text_different(" : "cl_text_join(");
            }
            [showExpr,x] showExpr(x,2); [put] put(",");
            [showExpr,y] showExpr(y,2);
            [comparing] if (comparing) {
                [put,operatorText,k] stream put(operatorText(k,1));
                [] return 0;
            }
            [put,mode] return put(mode==3 ? ")" : ").data");
        }
        [k] if (k=="at" || k=="slice") {
            [k,extent,target,e] var byteAt = k=="at" && !extent[target[e]];
            [put,byteAt,k] put(byteAt ? "((long long)(unsigned char)v" : k=="slice" ? "(v" : "v");
            [num,idx] num(idx); [put,k] put(k=="slice" ? "+(" : "[");
            [showExpr,x] showExpr(x,2);
            [put,byteAt,k] return put(byteAt ? "])" : k=="slice" ? "))" : "]");
        }
    }
    // Source notation keeps the span endpoint or array slice width.
    [k] if (k=="at" || k=="slice" || k=="span") {
        [put,v] put(v); [put] put("["); [showExpr,x] showExpr(x,0);
        [k] if (k!="at") {
            [put,k] put(k=="span" ? ":" : ", ");
            [showExpr,y] showExpr(y,0);
        }
        [put] return put("]");
    }
    [put,count,e,k] put(count[e]==1 ? (k=="neg" ? "-(" : "!(") : "(");
    [showExpr,x,mode] showExpr(x,mode);
    [count,e] if (count[e]>=2) {
        [put,operatorText,k] stream put(operatorText(k,0));
        [showExpr,y,mode] showExpr(y,mode);
    }
    [count,e] if (count[e]==3) { [put] put(" : "); [showExpr,child,e,mode] showExpr(child[e*8+2],mode); }
    [put] return put(")");
}
// Type declarations share one parameter loop. The view precedes its
// type in source and follows the closed type range in the graph.
unverified proc showContract(f,s,json,includeUses) uses [put,contractHead,fnName,intentName,wide,exempt,effectRecord,uses,arity,argumentLabel,local,rawHead,showRange,parameterRow,showNumber,showUnit,outUnit,outLo,outHi] {
    [s] if (s) {
        [put,contractHead,fnName,f,intentName,s,wide,exempt,json]
            stream put(contractHead(fnName[f],intentName[s],wide[s],exempt[f],json));
        [json] if (json) {
            [includeUses] if (includeUses) { [put] put(",\"uses\":"); [effectRecord,uses,s] effectRecord(uses[s],1); }
            [put] put(",\"inputs\":[");
        }
    } else { [put,rawHead,fnName,f,json] stream put(rawHead(fnName[f],json)); }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [put,argumentLabel,local,f,j,s,json] stream put(argumentLabel(local[f*64+j],j,s!=0,json));
        [s] if (s) { [showRange,parameterRow,s,j,json] showRange(parameterRow(s*8+j),json); }
        [j] j = j+1;
    }
    [s] if (!s) {
        [put,json] put(json ? "],\"uses\":" : ") uses "); [effectRecord,uses,f,json] effectRecord(uses[f],json);
        [] return 0;
    }
    [put,json] put(json ? "],\"output\":[" : ") -> ");
    [outUnit,s] if (outUnit[s]=="$string") { [put,json] put(json ? "\"string\"" : "string"); }
    else {
        [put,showNumber,outLo,s,json] stream put(showNumber(outLo[s],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899")); [put,json] put(json ? "," : "..");
        [put,showNumber,outHi,s,json] stream put(showNumber(outHi[s],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
        [put,showUnit,outUnit,s,json] stream put(showUnit(outUnit[s],json));
    }
    [] return 0;
}

// 0 source, 1 graph, 2 public contract, 3 proof interface, 4 imports and implementation.
unverified proc showSource(f,mode) uses [spec,showContract,put,effectRecord,uses,pre,showExpr,requiresHead,updateSize,updateHeader,parameter,updateParam,updateIndex,updateValue,outcomeHead,multiResult,post,implementationHead,fnName,intentName,exempt,body,showBlock,nodeCount,order,nodeHead,nodeName,declaredUnit,nodeDeps,nodeExpr,split,splitHead,showNumber,cut] {
    [mode] var json = mode!=0;
    [spec,f] var s = spec[f];
    // A proof lookup keys direct imports separately from the interface.
    [s,mode] if (s && mode==4) { [effectRecord,uses,s] effectRecord(uses[s],1); }
    else {
        [showContract,f,s,json,mode] showContract(f,s,json,mode!=3);
        [s] if (s) {
            [json] if (!json) { [put] put(" {\n    uses "); [effectRecord,uses,s] effectRecord(uses[s],0); }
            [put,requiresHead,json,pre,s] stream put(requiresHead(json,pre[s]!=0));
            [pre,s] if (pre[s]) { [showExpr,pre,s,json] showExpr(pre[s],json); }
            [updateSize,s] var n = updateSize[s];
            [] var j = 0;
            [j,n] while (j<n) {
                [s,j] var u = s*16+j;
                [put,updateHeader,parameter,updateParam,u,j,n,json] stream put(updateHeader(parameter[updateParam[u]],j,n,json));
                [showExpr,updateIndex,u,json] showExpr(updateIndex[u],json);
                [put,json] put(json ? "," : "] = ");
                [showExpr,updateValue,u,json] showExpr(updateValue[u],json);
                [j] j = j+1;
            }
            [put,outcomeHead,json,n,multiResult,s] stream put(outcomeHead(json,n,multiResult[s]));
            [showExpr,post,s,json] showExpr(post[s],json);
            [mode] if (mode>=2) { [put] return put("}"); }
        }
    }
    [put,implementationHead,fnName,f,intentName,s,exempt,body,json]
        stream put(implementationHead(fnName[f],intentName[s],exempt[f],body[f]!=0,json,s));
    [body,f] if (body[f]) {
        [showBlock,body,f,json] showBlock(body[f],json,0);
    } else {
        [] var j = 0;
        [j,nodeCount,f] while (j<nodeCount[f]) {
            [order,f,j] var n = order[f*32+j];
            [put,nodeHead,nodeName,n,declaredUnit,j,nodeCount,f,json]
                stream put(nodeHead(nodeName[n],declaredUnit[n],j,nodeCount[f],json));
            [effectRecord,nodeDeps,n,json] effectRecord(nodeDeps[n],json);
            [put,json] put(json ? ",\"expr\":" : " = ");
            [showExpr,nodeExpr,n,json] showExpr(nodeExpr[n],json);
            [put,json] put(json ? "}" : ";\n");
            [j] j = j+1;
        }
        [json] if (json) { [put] put("]"); }
    }
    [split,f] if (split[f]) {
        [put,splitHead,split,f,json] stream put(splitHead(split[f],json));
        [put,showNumber,cut,f,json] stream put(showNumber(cut[f],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
        [put,json] put(json ? "]" : "; }\n");
    }
    [put,json,s] return put(json ? "}" : s ? "}\n\n" : "}\n");
}
unverified proc showC(f,concurrent) uses [pureCount,moduleSignature,capacity,scratch,tempDeclaration,literalDeclaration,literalCount,emitBlock,functionHead,bindingText,outUnit,nodeUnit,spec,emitWaves,body,emitFlow,exempt,put,fnName,arity,nodeCount,order,showExpr,nodeExpr,retSlot] {
    [f,pureCount] if (f>pureCount[0]) {
        [moduleSignature,f] moduleSignature(f,0);
        [capacity,scratch,f] capacity[0] = scratch[f];
        [put,tempDeclaration,capacity] stream put(tempDeclaration("0123456789",capacity[0]));
        [put,literalDeclaration,literalCount,f] stream put(literalDeclaration("0123456789",literalCount[f]));
        [emitBlock,body,f] emitBlock(body[f]);
        [put] return put("}\n");
    }
    [outUnit,spec,f] var asText = outUnit[spec[f]]=="$string";
    [arity,f] var args = arity[f];
    [put,functionHead,fnName,f,exempt,asText,args] stream put(functionHead(fnName[f],exempt[f],asText,args));
    [moduleSignature,f] moduleSignature(f,1);
    [body,f] if (body[f]) { [put] put(" "); [emitFlow,body,f,asText] return emitFlow(body[f],asText); }
    [put] put(" {\n");
    // Serial definitions follow dependency order. Parallel declarations
    // keep source order so every slot exists before its wave executes.
    [nodeCount,f] var nodes = nodeCount[f];
    [] var j = 0;
    [j,nodes] while (j<nodes) {
        [concurrent,f,j,order] var n = concurrent ? f*32+j : order[f*32+j];
        [nodeUnit,n] var text = nodeUnit[n]=="$string";
        [args,n] var idx = args+n%32;
        [put,bindingText,idx,text,concurrent] stream put(bindingText("0123456789",idx,text,concurrent));
        [concurrent] if (!concurrent) { [showExpr,nodeExpr,n,text] showExpr(nodeExpr[n],text ? 3 : 2); }
        [put,bindingText,idx,text,j,nodes] stream put(bindingText("0123456789",idx,text,2+(j+1<nodes)));
        [j] j = j+1;
    }
    [concurrent] if (concurrent) { [emitWaves,f] emitWaves(f,1); }
    [put,bindingText,retSlot,args,nodes,asText] stream put(bindingText("0123456789",retSlot(args,nodes),asText,4));
    [] return 0;
}
// The entry boundary has checked the contract. Proof-only loop annotations
// and range constraints generate no runtime instructions.
unverified proc emitFlow(i,asText) uses [target,slot,varUnit,executable,statementAfter,put,action,showExpr,rhs,emitFlow,yes,no,num,varSlot,extent,lhs,after] {
    [put] put("{\n");
    [executable,statementAfter,i] i = executable(i,statementAfter[i]);
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="if" || k=="while") {
            [put,k] put(k); [put] put("("); [showExpr,rhs,i] showExpr(rhs[i],2); [put] put(")");
            [emitFlow,yes,i,asText] emitFlow(yes[i],asText);
            [executable,statementAfter,no,i] if (executable(no[i],statementAfter[no[i]])) { [put] put("else "); [emitFlow,no,i,asText] emitFlow(no[i],asText); }
        } else {
            [k,asText,varUnit,lhs,target,i] var text = k=="return" ? asText :
                k=="var" ? varUnit[i]=="$string" : k=="set" && varUnit[target[lhs[i]]]=="$string";
            [k] if (k=="return") { [put] put("return "); }
            [k] if (k=="var") {
                [put,text] put(text ? "struct cl_string s" : "long long v"); [num,varSlot,i] num(varSlot[i]);
                [extent,i] if (extent[i]) { [put] put("["); [num,extent,i] num(extent[i]); [put] put("]"); }
                [put] put("=");
            }
            [k] if (k=="set") {
                [text] if (text) { [put] put("s"); [num,slot,lhs,i] num(slot[lhs[i]]); }
                else { [showExpr,lhs,i] showExpr(lhs[i],2); }
                [put] put("=");
            }
            [extent,i] if (extent[i]) { [put] put("{0}"); }
            else { [showExpr,rhs,i,text] showExpr(rhs[i],text ? 3 : 2); }
            [put] put(";\n");
            [k,text] if (k=="var" && text) {
                [put] put("const char *v"); [num,varSlot,i] num(varSlot[i]); [put] put("=s"); [num,varSlot,i] num(varSlot[i]); [put] put(".data;\n");
            }
        }
        [executable,statementAfter,after,i] i = executable(after[i],statementAfter[after[i]]);
    }
    [put] return put("}\n");
}

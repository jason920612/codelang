// Source and graph must round-trip the split. A proof consumes the
// entire split, including its value. Native code never reads either.
// Modes 2 and 3 stop after the interface, before visiting the body.
intent MachineSplitVisible(mode:0..5, name:0..65535) -> 0..65535 {
    uses [];
    ensures result==(mode==0 || mode==1 || mode==4 ? name : 0);
}
fn mSplitVisible implements MachineSplitVisible {
    return [mode,name] = mode==5 || mode==2 || mode==3 ? 0 : name;
}

// Both fields are identifiers checked by readWord(-2). Their alphabet
// excludes JSON delimiters, escapes and control characters.
intent MachineProviderContract(symbol:string, inputName:string, mode:0..5,
        eventId:0..1408, fnId:1..1408) -> string {
    uses [];
    requires #symbol<=63 && #inputName<=63;
    ensures result==(mode==2 && eventId==fnId && #symbol>0 && #inputName>0 ?
        ",\"provider\":{\"symbol\":\""+symbol+"\",\"abi\":2,\"parameter\":\""+inputName+"\"}" : "")+(mode>=2 ? "}" : "");
}
fn mProviderContract implements MachineProviderContract {
    return [mode,eventId,fnId,symbol,inputName] = (mode==2 && eventId==fnId && #symbol>0 && #inputName>0 ?
        ",\"provider\":{\"symbol\":\""+symbol+"\",\"abi\":2,\"parameter\":\""+inputName+"\"}" : "")+(mode>=2 ? "}" : "");
}

intent MachineShowExprText<i64>(v: 0..65535) -> 0..0 {
    uses [LiteralCode, LiteralRun, LiteralEnd];
    effects [put, byte, len];
    ensures result == 0;
}
proc showExprText implements MachineShowExprText {
    [put] put("\"");
    [len, v] var rawLen: 0..2147483647 = len(v);
    [rawLen] var n: 0..4096 = rawLen > 4096 ? 4096 : rawLen;
    [] var start: 0..4097 = 0;
    [] var i: 0..4097 = 0;
    [i, n] while (i <= n)
        invariant [i, n, start] i >= 0 && i <= n + 1 && start >= 0 && start <= 4097 && start <= i + 1;
        decreases [n, i] n + 1 - i;
    {
        [literalCode, byte, v, i] var code: -1..255 = literalCode(byte(v, i));
        [code] if (code >= 0) {
            [start, i, rawLen] if (start < i && start <= 4095 && i <= 4096 && i <= rawLen) {
                [put, literalRun, v, start, i] put(literalRun(v, start, i));
            }
            [put, literalEnd, code] put(literalEnd(code, "01234567"));
            [i] start = i + 1;
        }
        [i] i = i + 1;
    }
    [] return 0;
}

intent MachineShowExprCall<i64>(e: 0..262143, mode: 0..3, k: 0..65535,
        v: -9223372036854775808..9223372036854775807, tg: -1..65535, native: 0..1) -> 0..0 {
    uses [GraphTag, CallHead, MachineShowExpr];
    effects [count, child, outUnit, spec, put, quote, len, op, val, slot, target, extent, realText, mRecords, num, byte];
    diverges;
    ensures result == 0;
}
proc showExprCall implements MachineShowExprCall {
    [mode] if (mode == 1) {
        [put] put("[");
        [quote, k] quote(k == "neg" ? "-" : k);
        [graphTag, k, v] if (graphTag(k) >= 8 && v >= 0 && v <= 65535) {
            [put] put(",");
            [quote, v] quote(v);
        }
    } else {
        [v, len] if (v >= 0 && v <= 65535 && len(v) > 0 && len(v) <= 63) {
            [put, callHead, v, native] put(callHead(v, native));
        }
    }
    [count, e] var n: 0..8 = count[e];
    [] var j: 0..8 = 0;
    [j, n] while (j < n)
        invariant [j, n] j >= 0 && j <= n;
        decreases [n, j] n - j;
    {
        [put, mode, j] put(mode == 1 ? "," : j != 0 ? ", " : "");
        [showExpr, child, e, j, mode] showExpr(child[e * 8 + j], mode == 3 ? 2 : mode);
        [j] j = j + 1;
    }
    [mode, tg] if (mode == 2 && tg >= 0 && tg <= 1408) {
        [put, outUnit, spec, tg] put(outUnit[spec[tg]] == "$string" ? ").data" : ")");
    } else {
        [put, mode] put(mode == 1 ? "]" : ")");
    }
    [] return 0;
}

intent MachineShowExprNative<i64>(mode: 0..3, k: 0..65535, idx: -1..63, tg: -1..65535,
        x: 0..262143, y: 0..262143) -> 0..1 {
    uses [OperatorClass, OperatorText, MachineShowExpr];
    effects [extent, put, num, byte, len, op, val, slot, count, child, target, spec, outUnit, realText, mRecords, quote];
    diverges;
    ensures result >= 0 && result <= 1;
}
proc showExprNative implements MachineShowExprNative {
    [k] if (k == "at") {
        [] var byteAt: 0..1 = 0;
        [tg, extent] if (tg >= 0 && tg <= 28168 && extent[tg] == 0) { [] byteAt = 1; }
        [put, byteAt] put(byteAt != 0 ? "((long long)(unsigned char)v" : "v");
        [num, idx] num(idx);
        [put] put("[");
        [showExpr, x] showExpr(x, 2);
        [put, byteAt] put(byteAt != 0 ? "])" : "]");
        [] return 1;
    }
    [k] if (k == "slice") {
        [put] put("(v");
        [num, idx] num(idx);
        [put] put("+(");
        [showExpr, x] showExpr(x, 2);
        [put] put("))");
        [] return 1;
    }
    [k] if (k == "span") {
        [put] put("cl_text_span(v");
        [num, idx] num(idx);
        [put] put(",");
        [showExpr, x] showExpr(x, 2);
        [put] put(",");
        [showExpr, y] showExpr(y, 2);
        [put, mode] put(mode == 3 ? ")" : ").data");
        [] return 1;
    }
    [k, idx] if (k == "+" && idx == 3) {
        [put] put("cl_text_join(");
        [showExpr, x] showExpr(x, 2);
        [put] put(",");
        [showExpr, y] showExpr(y, 2);
        [put, mode] put(mode == 3 ? ")" : ").data");
        [] return 1;
    }
    [idx] if (idx == 0) { [] return 0; }
    [operatorClass, byte, k] if (operatorClass(byte(k, 0), byte(k, 1)) != 3) { [] return 0; }
    [put] put("(cl_text_different(");
    [showExpr, x] showExpr(x, 2);
    [put] put(",");
    [showExpr, y] showExpr(y, 2);
    [k, len] if (len(k) > 0 && len(k) <= 2) {
        [put, operatorText, k] put(operatorText(k, 1));
    }
    [] return 1;
}

intent MachineShowExprNum<i64>(e: 0..262143, mode: 0..3, v: -9223372036854775808..9223372036854775807,
        native: 0..1) -> 0..0 {
    uses [ShowNumber];
    effects [realText, put, quote];
    ensures result == 0;
}
proc showExprNum implements MachineShowExprNum {
    [realText, e] var rt: 0..65535 = realText[e];
    [rt] if (rt != 0) {
        [mode] if (mode != 0) { [quote, rt] quote(rt); } else { [put, rt] put(rt); }
        [] return 0;
    }
    [native] if (native != 0) { [put] put("("); }
    [put, showNumber, v, mode] put(showNumber(v, mode == 3 ? 2 : mode, "99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
    [native] if (native != 0) { [put] put(")"); }
    [] return 0;
}

intent MachineShowExprVariant<i64>(e: 0..262143, tg: 1..65535,
        v: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [VariantMember, VariantNote, MachineShowExpr];
    effects [mRecords, child, put, num, len, op, val, slot, count, target, extent, spec, outUnit, realText, quote, byte];
    diverges;
    ensures result == 0;
}
proc showExprVariant implements MachineShowExprVariant {
    [v, len, tg] if (v >= 0 && v <= 65535 && len(tg) > 0 && len(tg) <= 63 && len(v) > 0 && len(v) <= 63) {
        [mRecords, mVariantMember, tg, v] var fld: -9223372036854775808..9223372036854775807 =
            mRecords[mVariantMember(tg, v)];
        [fld, len] if (fld >= 0 && fld <= 65535 && len(fld) > 0 && len(fld) <= 63) {
            [put, mVariantNote, tg, v, fld] put(mVariantNote(tg, v, fld, 0));
        }
        [num, mRecords, mVariantMember, tg] num(mRecords[mVariantMember(tg, ":")]);
    }
    [put] put(",");
    [showExpr, child, e] showExpr(child[e * 8], 1);
    [put] put(",");
    [showExpr, child, e] showExpr(child[e * 8 + 1], 1);
    [put] put("]");
    [] return 0;
}

// Print source (0), graph (1), a C expression (2) or an owned C string (3).
intent MachineShowExpr<i64>(e: 0..262143, mode: 0..3) -> 0..0 {
    uses [RealSpelling, RealCast, OperatorText, MachineShowExprNum, MachineShowExprVariant, MachineShowExprText, MachineShowExprCall, MachineShowExprNative, MachineShowExpr];
    effects [op, val, slot, count, child, target, extent, spec, outUnit, realText, mRecords, put, num, quote, byte, len];
    diverges;
    ensures result == 0;
}
proc showExpr implements MachineShowExpr {
    [realSpelling, op, e] var k: 0..65535 = realSpelling(op[e]);
    [slot, e] var idx: -1..63 = slot[e];
    [val, e] var v: -9223372036854775808..9223372036854775807 = val[e];
    // An owned return or local can consume a fresh value directly.
    // All other string expressions are borrowed for this expression only.
    [mode] var native: 0..1 = mode >= 2 ? 1 : 0;
    [mode] if (mode == 3) {
        [k, idx] if (k != "call" && k != "span" && !(k == "+" && idx == 3)) {
            [put] put("cl_text_join(");
            [showExpr, e] showExpr(e, 2);
            [put] put(",\"\")");
            [] return 0;
        }
    }
    [k] if (k == "num") {
        [showExprNum, e, mode, v, native] return showExprNum(e, mode, v, native);
    }
    [k] if (k == "id") {
        [native] if (native != 0) {
            [put] put("v");
            [num, idx] num(idx);
            [] return 0;
        }
        [v] if (v >= 0 && v <= 65535) {
            [mode] if (mode != 0) { [quote, v] quote(v); } else { [put, v] put(v); }
        }
        [] return 0;
    }
    [target, e] var tg: -1..65535 = target[e];
    // A graph always prefixes each child with a comma. Other calls
    // separate arguments and borrow the result only for a C string.
    [mode, k, tg] if (mode == 1 && k == "+" && tg > 0) {
        [showExprVariant, e, tg, v] return showExprVariant(e, tg, v);
    }
    [mode, k] if (mode == 1 || k == "call") {
        [showExprCall, e, mode, k, v, tg, native] return showExprCall(e, mode, k, v, tg, native);
    }
    [k] if (k == "text") {
        [v] if (v >= 0 && v <= 65535) {
            [mode] if (mode == 0) {
                [quote, v] quote(v);
                [] return 0;
            }
            [showExprText, v] showExprText(v);
        }
        [] return 0;
    }
    [child, e] var x: 0..262143 = child[e * 8];
    [child, e] var y: 0..262143 = child[e * 8 + 1];
    [realCast, k] if (realCast(k) != 0) {
        [put, k] put(k);
        [put] put("(");
        [showExpr, x, mode] showExpr(x, mode);
        [put] put(")");
        [] return 0;
    }
    [k] if (k == "#") {
        [put, native] put(native != 0 ? "((long long)cl_text_length(" : "#(");
        [showExpr, x, mode] showExpr(x, mode);
        [put, native] put(native != 0 ? "))" : ")");
        [] return 0;
    }
    [native] if (native != 0) {
        [showExprNative, mode, k, idx, tg, x, y] if (showExprNative(mode, k, idx, tg, x, y) != 0) {
            [] return 0;
        }
    }
    // Source notation keeps the span endpoint or array slice width.
    [k] if (k == "at" || k == "slice" || k == "span") {
        [v] if (v >= 0 && v <= 65535) { [put, v] put(v); }
        [put] put("[");
        [showExpr, x] showExpr(x, 0);
        [k] if (k != "at") {
            [put, k] put(k == "span" ? ":" : ", ");
            [showExpr, y] showExpr(y, 0);
        }
        [put] put("]");
        [] return 0;
    }
    [count, e] var cnt: 0..8 = count[e];
    [put, cnt, k] put(cnt == 1 ? (k == "neg" ? "-(" : "!(") : "(");
    [showExpr, x, mode] showExpr(x, mode);
    [cnt] if (cnt >= 2) {
        [k, len] if (len(k) > 0 && len(k) <= 2) {
            [put, operatorText, k] put(operatorText(k, 0));
        }
        [showExpr, y, mode] showExpr(y, mode);
    }
    [cnt] if (cnt == 3) {
        [put] put(" : ");
        [showExpr, child, e, mode] showExpr(child[e * 8 + 2], mode);
    }
    [put] put(")");
    [] return 0;
}
// Type declarations share one parameter loop. The view precedes its
// type in source and follows the closed type range in the graph.
unverified proc showContract(f,s,json,includeUses) uses [mRecordSymbol,mRecordMapName,mRecordResultName,mGenericKey,mModuleName,mFileModule,mSourceOwner,mSourcePages,fnLine,mGenericReport,mRecords,mVariantHeader,mVariantMember,put,contractHead,fnName,intentName,wide,exempt,effectRecord,uses,arity,argumentLabel,local,rawHead,showRange,parameterRow] {
    [fnName,f] var fName = fnName[f];
    [s] if (s) {
        [put,contractHead,fName,intentName,s,wide,exempt,f,json]
            stream put(contractHead(fName,intentName[s],wide[s],exempt[f],json));
        [json] if (json) {
            [includeUses] if (includeUses!=3) { [put] put(",\"uses\":"); [effectRecord,uses,s] effectRecord(uses[s],1); }
            [mRecords,mRecordSymbol,fName] var base=mRecords["@result"] ? mRecords[mRecordSymbol(fName,"@whole",0)] : 0;
            [base] if (base) {
                [mRecords,mRecordMapName,fName] var info=mRecords[mRecordMapName(fName)];
                [put,mRecordResultName,info,base] stream put(mRecordResultName(info/65536,base,info%65536));
            }
            [mRecords] if (mRecords["@generic"]) {
                [mModuleName,mFileModule,mSourceOwner,fnLine,f,mSourcePages] var instance=mModuleName[mFileModule[mSourceOwner(fnLine[f],mSourcePages[fnLine[f]/32768])]];
                [instance,mRecords,mGenericKey] var descriptor=instance ? mRecords[mGenericKey(instance)] : 0;
                [descriptor] if (descriptor) {
                    [put,mGenericReport,instance,descriptor] stream put(mGenericReport(instance,descriptor%65536,descriptor/65536,1));
                }
            }
            [mRecords] if (mRecords["@variant"]) {
                [] var n=0;
                [n,arity,f] while (n<arity[f]) {
                    [mRecords,s,n] var shape=mRecords[65536+s*8+n];
                    [shape,mRecords,mVariantMember] var cases=shape%16==1 ? mRecords[mVariantMember(shape/16,"@")] : 0;
                    [cases] if (cases) {
                        [put,mVariantHeader,mRecords,local,f,n,shape] stream put(
                            mVariantHeader(mRecords[local[f*64+n]],shape/16,n+1,"0123456789"));
                        [put,cases] put(cases);
                    }
                    [n] n=n+1;
                }
            }
            [put] put(",\"inputs\":[");
        }
    } else { [put,rawHead,fName,json] stream put(rawHead(fName,json)); }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [put,argumentLabel,local,f,j,s,json] stream put(argumentLabel(local[f*64+j],j,s!=0,json));
        [s] if (s) { [showRange,parameterRow,s,j,json] showRange(parameterRow(s*8+j),json); }
        [j] j = j+1;
    }
    [s] if (!s) {
        [put,json] put(json ? "],\"uses\":" : ") uses ");
        [effectRecord,uses,f,json] return effectRecord(uses[f],json);
    }
    [put,json] put(json ? "],\"output\":[" : ") -> ");
    [showRange,s,json] return showRange(-s,json);
}

// 0 source, 1 graph, 2 public contract, 3 proof interface, 4 proof body,
// 5 native body. Both body keys include explicit imports.
unverified proc showSource(f,mode) uses [sourceText,effectList,divergesFn,mEventId,mEventPolicy,mProviderContract,mSplitVisible,spec,showContract,put,effectRecord,uses,pre,showExpr,requiresHead,updateSize,updateHeader,parameter,updateParam,updateIndex,updateValue,outcomeHead,multiResult,post,implementationHead,fnName,intentName,exempt,body,showBlock,nodeCount,order,nodeHead,nodeName,declaredUnit,nodeDeps,nodeExpr,split,splitHead,showNumber,cut] {
    [mode] var json = mode!=0;
    [spec,f] var s = spec[f];
    // A proof lookup keys direct imports separately from the interface.
    [s,mode] if (s && mode>=4) { [effectRecord,uses,s] effectRecord(uses[s],1); }
    else {
        [showContract,f,s,json,mode] showContract(f,s,json,mode);
        [s] if (s) {
            [json] if (!json) { [put] put(" {\n    uses "); [effectRecord,uses,s] effectRecord(uses[s],0); }
            [pre,s] var pr = pre[s];
            [put,requiresHead,json,pr] stream put(requiresHead(json,pr));
            [pr,showExpr,json] if (pr && showExpr(pr,json)) {}
            [effectList,s,put,sourceText,json,effectRecord] if (effectList[s] && (put(sourceText(json,4)) || effectRecord(effectList[s],json))) {}
            [updateSize,s] var n = updateSize[s];
            [] var j = 0;
            [j,n] while (j<n) {
                [s,j] var u = s*16+j;
                [put,updateHeader,parameter,updateParam,u,j,n,json] stream put(updateHeader(parameter[updateParam[u]],j,n,json));
                [showExpr,updateIndex,u,json,put,sourceText,updateValue] if (showExpr(updateIndex[u],json) || put(sourceText(json,0)) || showExpr(updateValue[u],json)) {}
                [j] j = j+1;
            }
            [put,outcomeHead,json,n,multiResult,s,divergesFn] stream put(outcomeHead(json,n,multiResult[s],divergesFn[s]));
            [showExpr,post,s,json] showExpr(post[s],json);
            [put,mProviderContract,mEventPolicy,mode,mEventId,f] stream put(mProviderContract(mEventPolicy[13],mEventPolicy[2],mode,mEventId[0],f));
            [mode] if (mode>=2) { [] return 0; }
        }
    }
    [body,f] var b = body[f];
    [put,implementationHead,fnName,f,intentName,s,exempt,b,json]
        stream put(implementationHead(fnName[f],intentName[s],exempt[f],b,json,s));
    [b] if (b) {
        [showBlock,b,json] showBlock(b,json,0);
    } else {
        [nodeCount,f] var ncf = nodeCount[f];
        [] var j = 0;
        [j,ncf] while (j<ncf) {
            [order,f,j] var n = order[f*32+j];
            [put,nodeHead,nodeName,n,declaredUnit,j,ncf,json]
                stream put(nodeHead(nodeName[n],declaredUnit[n],j,ncf,json));
            [effectRecord,nodeDeps,n,json,put,sourceText,showExpr,nodeExpr] if (effectRecord(nodeDeps[n],json) || put(sourceText(json,1)) || showExpr(nodeExpr[n],json) || put(sourceText(json,2))) {}
            [j] j = j+1;
        }
        [json] if (json) { [put] put("]"); }
    }
    [mSplitVisible,mode,split,f] var sp = mSplitVisible(mode,split[f]);
    [sp] if (sp) {
        [put,splitHead,sp,json] stream put(splitHead(sp,json));
        [put,showNumber,cut,f,json] stream put(showNumber(cut[f],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
        [put,sourceText,json] stream put(sourceText(json,3));
    }
    [put,sourceText,json,s] return put(sourceText(json,s ? 5 : 2));
}

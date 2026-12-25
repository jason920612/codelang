unverified proc emitDefinition(i) uses [pureCount,showC,moduleSignature,put,capacity,scratch,num,emitBlock,body,literalCount] {
    [i,pureCount] if (i<=pureCount[0]) { [showC,i] return showC(i,0); }
    [moduleSignature,i] moduleSignature(i); [put] put("{");
    [capacity,scratch,i] capacity[0] = scratch[i];
    [capacity] if (capacity[0]) { [put] put("V t["); [num,capacity] num(capacity[0]); [put] put("];"); }
    [literalCount,i] if (literalCount[i]) { [put] put("static V l["); [num,literalCount,i] num(literalCount[i]); [put] put("];"); }
    [put] put("cl_enter();\n");
    [emitBlock,body,i] emitBlock(body[i]);
    [put] put("}\n");
    [] return 0;
}


// Only the actual writes need the output stream. The checked rule
// chooses the spelling for the complete signed range in each mode.
unverified proc showNumber(x,mode) uses [put,num,integerStyle] {
    [integerStyle,x,mode] var style = integerStyle(x,mode);
    [style] if (style==3) { [put] return put("(-9223372036854775807LL - 1LL)"); }
    [style] if (style==1) { [put] put("\""); }
    [num,x] num(x);
    [style] if (style) { [put,style] put(style==1 ? "\"" : "LL"); }
    [] return 0;
}

// Print source (0), graph (1), a C expression (2) or an owned C string (3).
unverified proc showExpr(e,mode) uses [graphTag,operatorClass,byte,outUnit,spec,extent,target,emitBytes,op,val,put,num,quote,slot,count,showExpr,child,showNumber] {
    [op,e] var k = op[e];
    [val,e] var v = val[e];
    // An owned return or local can consume a fresh value directly.
    // All other string expressions are borrowed for this expression only.
    [mode] var own = mode==3;
    [own] if (own) {
        [k,slot,e] if (k!="call" && k!="span" && !(k=="+" && slot[e]==3)) {
            [put] put("cl_text_join("); [showExpr,e] showExpr(e,2);
            [put] return put(",\"\")");
        }
        [] mode = 2;
    }
    [k] if (k=="num") {
        [mode] if (mode==2) { [put] put("("); [showNumber,v] showNumber(v,2); [put] return put(")"); }
        [showNumber,v,mode] return showNumber(v,mode);
    }
    [k] if (k=="id") {
        [mode] if (mode==2) { [put] put("v"); [num,slot,e] return num(slot[e]); }
        [mode,quote,v,put] return mode ? quote(v) : put(v);
    }
    [mode] if (mode==1) {
        [put] put("["); [quote,k] quote(k=="neg" ? "-" : k);
        [graphTag,k] if (graphTag(k)>=8) { [put] put(","); [quote,v] quote(v); }
        [] var j = 0;
        [j,count,e] while (j<count[e]) {
            [put] put(","); [showExpr,child,e,j] showExpr(child[e*8+j],1);
            [j] j = j+1;
        }
        [put] return put("]");
    }
    [k] if (k=="text") {
        [mode] if (mode==2) { [emitBytes,v] return emitBytes(v); }
        [quote,v] return quote(v);
    }
    [k] if (k=="#") {
        [put,mode] put(mode==2 ? "((long long)cl_text_length(" : "#(");
        [showExpr,child,e,mode] showExpr(child[e*8],mode);
        [put,mode] return put(mode==2 ? "))" : ")");
    }
    // These three C helpers have the same pair of expression arguments.
    // A span also needs its source. Only comparisons yield a scalar.
    [mode] if (mode==2) {
        [slot,e,operatorClass,byte,k] var comparing = slot[e] && operatorClass(byte(k,0),byte(k,1))==3;
        [comparing,k,slot,e] if (comparing || k=="span" || k=="+" && slot[e]==3) {
            [k] if (k=="span") {
                [put] put("cl_text_span(v"); [num,slot,e] num(slot[e]); [put] put(",");
            } else {
                [put,comparing] put(comparing ? "(cl_text_different(" : "cl_text_join(");
            }
            [showExpr,child,e] showExpr(child[e*8],2); [put] put(",");
            [showExpr,child,e] showExpr(child[e*8+1],2);
            [comparing] if (comparing) {
                [put] put(")"); [put,k] put(k); [put] return put("0)");
            }
            [put,own] return put(own ? ")" : ").data");
        }
        [k] if (k=="at" || k=="slice") {
            [k,extent,target,e] var byteAt = k=="at" && !extent[target[e]];
            [put,byteAt,k] put(byteAt ? "((long long)(unsigned char)v" : k=="slice" ? "(v" : "v");
            [num,slot,e] num(slot[e]); [put,k] put(k=="slice" ? "+(" : "[");
            [showExpr,child,e] showExpr(child[e*8],2);
            [put,byteAt,k] return put(byteAt ? "])" : k=="slice" ? "))" : "]");
        }
    }
    // Source notation keeps the span endpoint or array slice width.
    [k] if (k=="at" || k=="slice" || k=="span") {
        [put,v] put(v); [put] put("["); [showExpr,child,e] showExpr(child[e*8],0);
        [k] if (k!="at") {
            [put,k] put(k=="span" ? ":" : ", ");
            [showExpr,child,e] showExpr(child[e*8+1],0);
        }
        [put] return put("]");
    }
    [k] if (k=="call") {
        [mode] if (mode==2) { [put] put("f_"); }
        [put,v] put(v);
        [put] put("(");
        [] var i = 0;
        [i,count,e] while (i<count[e]) {
            [i] if (i) { [put] put(", "); }
            [showExpr,child,e,i,mode] showExpr(child[e*8+i],mode);
            [i] i = i+1;
        }
        [mode,own,outUnit,spec,target,e] if (mode==2 && !own && outUnit[spec[target[e]]]=="$string") {
            [put] return put(").data");
        }
        [put] return put(")");
    }
    [count,e] if (count[e]==1) { [put,k] put(k=="neg" ? "-" : "!"); }
    [put] put("(");
    [showExpr,child,e,mode] showExpr(child[e*8],mode);
    [count,e] if (count[e]>=2) {
        [put] put(" "); [put,k] put(k=="?:" ? "?" : k); [put] put(" ");
        [showExpr,child,e,mode] showExpr(child[e*8+1],mode);
    }
    [count,e] if (count[e]==3) { [put] put(" : "); [showExpr,child,e,mode] showExpr(child[e*8+2],mode); }
    [put] return put(")");
}
// Type declarations share one parameter loop. The view precedes its
// type in source and follows the closed type range in the graph.
unverified proc showContract(f,s,json,includeUses) uses [put,contractHead,fnName,intentName,wide,exempt,showEdges,uses,arity,argumentLabel,parameter,showView,extent,parameterRow,indexUnit,paramUnit,showNumber,lower,upper,showUnit,outUnit,outLo,outHi] {
    [put,contractHead,fnName,f,intentName,s,wide,exempt,json]
        stream put(contractHead(fnName[f],intentName[s],wide[s],exempt[f],json));
    [json] if (json) {
        [includeUses] if (includeUses) { [put] put(",\"uses\":"); [showEdges,uses,s] showEdges(uses[s],1); }
        [put] put(",\"inputs\":[");
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [put,argumentLabel,parameter,p,j,json] stream put(argumentLabel(parameter[p],j,1,json));
        [parameterRow,p] var a = parameterRow(p);
        [json] if (!json) {
            [put,showView,extent,a,indexUnit] stream put(showView("0123456789",extent[a],indexUnit[a],0));
            [put] put(": ");
        }
        [paramUnit,p] if (paramUnit[p]=="$string") { [put,json] put(json ? "\"string\"" : "string"); }
        else {
            [showNumber,lower,p,json] showNumber(lower[p],json); [put,json] put(json ? "," : "..");
            [showNumber,upper,p,json] showNumber(upper[p],json);
            [put,showUnit,paramUnit,p,json] stream put(showUnit(paramUnit[p],json));
        }
        [json] if (json) {
            [put] put("]");
            [put,showView,extent,a,indexUnit] stream put(showView("0123456789",extent[a],indexUnit[a],1));
            [put] put("]");
        }
        [j] j = j+1;
    }
    [put,json] put(json ? "],\"output\":[" : ") -> ");
    [outUnit,s] if (outUnit[s]=="$string") { [put,json] put(json ? "\"string\"" : "string"); }
    else {
        [showNumber,outLo,s,json] showNumber(outLo[s],json); [put,json] put(json ? "," : "..");
        [showNumber,outHi,s,json] showNumber(outHi[s],json);
        [put,showUnit,outUnit,s,json] stream put(showUnit(outUnit[s],json));
    }
    [] return 0;
}

// 0 source, 1 graph, 2 public contract, 3 proof interface, 4 imports and implementation.
unverified proc showSource(f,mode) uses [spec,showContract,put,showEdges,uses,pre,showExpr,showUpdate,multiResult,post,implementationHead,fnName,intentName,exempt,body,rawHead,arity,argumentLabel,local,showBlock,nodeCount,order,nodeHead,nodeName,declaredUnit,nodeDeps,nodeExpr,split,splitHead,showNumber,cut] {
    [mode] var json = mode!=0;
    [spec,f] var s = spec[f];
    [s] if (s) {
        // Proof lookup checks the interface separately. Preserve the
        // dependency order in its second key without repeating the contract.
        [mode] if (mode==4) { [showEdges,uses,s] showEdges(uses[s],1); }
        else {
            [showContract,f,s,json,mode] showContract(f,s,json,mode!=3);
            [json] if (json) { [put] put("],\"requires\":"); }
            else { [put] put(" {\n    uses "); [showEdges,uses,s] showEdges(uses[s],0); [put] put(";\n"); }
            [pre,s] if (pre[s]) {
                [json] if (!json) { [put] put("    requires "); }
                [showExpr,pre,s,json] showExpr(pre[s],json);
                [json] if (!json) { [put] put(";\n"); }
            } else { [json] if (json) { [put] put("null"); } }
            [showUpdate,s,json] showUpdate(s,json);
            [put,json,multiResult,s] put(json ? (multiResult[s] ? ",\"allows\":" : ",\"ensures\":") :
                (multiResult[s] ? "    allows " : "    ensures "));
            [showExpr,post,s,json] showExpr(post[s],json);
            [mode] if (mode>=2) { [put] return put("}"); }
        }
        [put,implementationHead,fnName,f,intentName,s,exempt,body,json]
            stream put(implementationHead(fnName[f],intentName[s],exempt[f],body[f]!=0,json));
    } else {
        [put,rawHead,fnName,f,json] stream put(rawHead(fnName[f],json));
        [] var j = 0;
        [j,arity,f] while (j<arity[f]) {
            [put,argumentLabel,local,f,j,json] stream put(argumentLabel(local[f*64+j],j,0,json));
            [j] j = j+1;
        }
        [put,json] put(json ? "],\"uses\":" : ") uses "); [showEdges,uses,f,json] showEdges(uses[f],json);
        [put,json] put(json ? ",\"body\":" : " ");
    }
    [body,f] if (body[f]) {
        [showBlock,body,f,json] showBlock(body[f],json,0);
    } else {
        [] var j = 0;
        [j,nodeCount,f] while (j<nodeCount[f]) {
            [order,f,j] var n = order[f*32+j];
            [put,nodeHead,nodeName,n,declaredUnit,j,nodeCount,f,json]
                stream put(nodeHead(nodeName[n],declaredUnit[n],j,nodeCount[f],json));
            [showEdges,nodeDeps,n,json] showEdges(nodeDeps[n],json);
            [put,json] put(json ? ",\"expr\":" : " = ");
            [showExpr,nodeExpr,n,json] showExpr(nodeExpr[n],json);
            [put,json] put(json ? "}" : ";\n");
            [j] j = j+1;
        }
        [json] if (json) { [put] put("]"); }
    }
    [split,f] if (split[f]) {
        [put,splitHead,split,f,json] stream put(splitHead(split[f],json));
        [showNumber,cut,f,json] showNumber(cut[f],json);
        [put,json] put(json ? "]" : "; }\n");
    }
    [put,json,s] return put(json ? "}" : s ? "}\n\n" : "}\n");
}
unverified proc showC(f,concurrent) uses [showView,parameterRow,outUnit,paramUnit,nodeUnit,updateCount,extent,spec,emitWaves,body,emitFlow,exempt,put,num,fnName,arity,nodeCount,order,showExpr,nodeExpr,retSlot] {
    [exempt,f] if (exempt[f]) { [put] put("/* unverified */\n"); }
    [outUnit,spec,f] var asText = outUnit[spec[f]]=="$string";
    [put,asText] put(asText ? "static struct cl_string f_" : "static long long f_"); [put,fnName,f] put(fnName[f]);
    [arity,f] var args = arity[f];
    [] var j = 0;
    [put,args] put(args ? "(" : "(void");
    [j,args] while (j<args) {
        [j] if (j) { [put] put(", "); }
        [spec,f,j] var p = spec[f]*8+j;
        [parameterRow,extent,p] var width = extent[parameterRow(p)];
        [width,updateCount,p] if (width && !updateCount[p]) { [put] put("const "); }
        [put,paramUnit,p] put(paramUnit[p]=="$string" ? "const char *v" : "long long v"); [num,j] num(j);
        [width] if (width) { [put,showView,width] stream put(showView("0123456789",width,"",0)); }
        [j] j = j+1;
    }
    [body,f] if (body[f]) { [put] put(") "); [emitFlow,body,f,asText] return emitFlow(body[f],asText); }
    [put] put(") {\n");
    // Serial definitions follow dependency order. Parallel declarations
    // keep source order so every slot exists before its wave executes.
    [nodeCount,f] var nodes = nodeCount[f];
    [] j = 0;
    [j,nodes] while (j<nodes) {
        [f,j] var rowId = f*32+j;
        [order,concurrent,rowId] var n = concurrent ? rowId : order[rowId];
        [nodeUnit,n] var text = nodeUnit[n]=="$string";
        [args,n] var idx = args+n%32;
        [put,text] put(text ? "    struct cl_string s" : "    long long v"); [num,idx] num(idx);
        [concurrent] if (!concurrent) { [put] put(" = "); [showExpr,nodeExpr,n,text] showExpr(nodeExpr[n],text ? 3 : 2); }
        [put] put(";\n");
        [text,j,nodes] if (text && j+1<nodes) {
            [put] put("    const char *v"); [num,idx] num(idx); [put] put(" = s"); [num,idx] num(idx); [put] put(".data;\n");
        }
        [j] j = j+1;
    }
    [concurrent] if (concurrent) { [emitWaves,f] emitWaves(f,1); }
    [put,asText] put(asText ? "    return s" : "    return v"); [num,retSlot,args,nodes] num(retSlot(args,nodes)); [put] return put(";\n}\n");
}
unverified proc emitPure(f) uses [parameterRow,ownedText,emitJoin,emitSpan,strings,outUnit,writeCount,updateCount,extent,put,pureCount,emitUnit,schedule,num,arity,spec,entryOffset,emitInput,pre,showExpr,fnName] {
    [put] put("#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n");
    [strings] if (strings[0]) {
        [put] put("#include <string.h>\n#define cl_text_different strcmp\n#define cl_text_length strlen\n#ifdef _WIN32\n#define WIN32_LEAN_AND_MEAN\n#include <windows.h>\n#include <shellapi.h>\n#ifdef _MSC_VER\n#pragma comment(lib,\"shell32.lib\")\n#endif\n");
        [put] put("static inline const char *cl_text_arg(int n, int i, char *out) {\n    int count = 0;\n    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);\n    if (!args) return NULL;\n");
        [put] put("    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, args[i], -1, out, 4097, NULL, NULL);\n    LocalFree(args);\n    return ok ? out : NULL;\n}\n#endif\n");
    }
    [put,emitJoin,ownedText] put(emitJoin(ownedText[0],0));
    [put,emitSpan,strings] put(emitSpan(strings[2]));
    [] var i = 0;
    [i,pureCount] while (i<pureCount[0]) {
        [emitUnit,schedule,i] emitUnit(schedule[i]);
        [i] i = i+1;
    }
    [spec,f] var s = spec[f];
    [put] put("int main(int argc,char **argv) {\n    if (argc!=");
    [parameterRow,num,entryOffset,arity,f,extent,s] num(entryOffset(1,arity[f],extent[parameterRow(s*8),8]));
    [put] put(") return 2;\n");
    [arity,f] if (arity[f]) { [put] put("    char *end;\n"); }
    [strings] if (strings[0]) { [put] put("    (void)argv;\n"); [arity,f] if (arity[f]) { [put] put("    (void)sizeof end;\n"); } }
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [parameterRow,emitInput,i,s,entryOffset,extent] emitInput(i,s*8+i,entryOffset(1,i,extent[parameterRow(s*8),8]));
        [i] i = i+1;
    }
    [pre,s] if (pre[s]) { [put] put("    if (!("); [showExpr,pre,s] showExpr(pre[s],2); [put] put(")) return 2;\n"); }
    [writeCount,s] var writes = writeCount[s];
    [outUnit,s] var asText = outUnit[s]=="$string";
    [put,writes,asText] put(writes ? (asText ? "    struct cl_string result = f_" : "    long long result = f_") :
        (asText ? "    return printf(\"%s\\n\",f_" : "    return printf(\"%lld\\n\",f_"));
    [put,fnName,f] put(fnName[f]); [put] put("(");
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [i] if (i) { [put] put(","); }
        [put] put("v"); [num,i] num(i);
        [i] i = i+1;
    }
    // Complete the call before observing each writable input in parameter order.
    [writes] if (writes) {
        [put,asText] put(asText ? ");\n    if (printf(\"%s\",result.data)<0) return 2;\n" : ");\n    if (printf(\"%lld\",result)<0) return 2;\n");
        [] i = 0;
        [i,arity,f] while (i<arity[f]) {
            [s,i] var p = s*8+i;
            [updateCount,p] if (updateCount[p]) {
                [put] put("    for (int j=0; j<"); [parameterRow,num,extent,p] num(extent[parameterRow(p)]);
                [put] put("; ++j) if (printf(\" %lld\",v"); [num,i] num(i);
                [put] put("[j])<0) return 2;\n");
            }
            [i] i = i+1;
        }
        [put] return put("    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n");
    }
    [put,asText] put(asText ? ").data" : ")");
    [put] return put(")<0 || fflush(stdout) ? 2 : 0;\n}\n");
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

unverified proc emitInput(i,p,offset) uses [parameterRow,paramUnit,extent,put,num,lower,upper,showNumber] {
    [paramUnit,p] if (paramUnit[p]=="$string") {
        [put] put("#ifdef _WIN32\n    char utf8"); [num,i] num(i); [put] put("[4097];\n    const char *v"); [num,i] num(i);
        [put] put("=cl_text_arg(argc,"); [num,offset] num(offset); [put] put(",utf8"); [num,i] num(i); [put] put(");\n#else\n    const char *v");
        [num,i] num(i); [put] put("=argv["); [num,offset] num(offset); [put] put("];\n#endif\n    if (!v"); [num,i] num(i);
        [put] put(" || strlen(v"); [num,i] num(i); [put] return put(")>4096) return 2;\n");
    }
    [parameterRow,extent,p] var width = extent[parameterRow(p)];
    [put] put("    long long v"); [num,i] num(i);
    [width] if (width) {
        [put] put("["); [num,width] num(width); [put] put("];\n    for(int j=0; j<");
        [num,width] num(width); [put] put("; ++j) {\n");
    } else { [put] put(";\n"); }
    [put] put("    errno=0;\n    v"); [num,i] num(i);
    [width] if (width) { [put] put("[j]"); }
    [put] put("=strtoll(argv["); [num,offset] num(offset);
    [width] if (width) { [put] put("+j"); }
    [put] put("],&end,10);\n    if (errno || end==argv["); [num,offset] num(offset);
    [width] if (width) { [put] put("+j"); }
    [put] put("] || *end || v"); [num,i] num(i);
    [width] if (width) { [put] put("[j]"); }
    [put] put("<"); [showNumber,lower,p] showNumber(lower[p],2); [put] put(" || v"); [num,i] num(i);
    [width] if (width) { [put] put("[j]"); }
    [put] put(">"); [showNumber,upper,p] showNumber(upper[p],2); [put] put(") return 2;\n");
    [width] if (width) { [put] put("    }\n"); }
    [] return 0;
}

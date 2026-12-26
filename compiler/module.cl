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
unverified proc emitFlow(i,asText) uses [bindingText,target,slot,varUnit,executable,statementAfter,put,action,showExpr,rhs,emitFlow,yes,no,num,varSlot,extent,lhs,after] {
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
            [k,text] if (k=="var" && text) {
                [put,bindingText,varSlot,i] stream put(bindingText("0123456789",varSlot[i],1,5));
            } else { [put] put(";\n"); }
        }
        [executable,statementAfter,after,i] i = executable(after[i],statementAfter[after[i]]);
    }
    [put] return put("}\n");
}

// A freestanding C11 entry point. No user pointer, I/O, string parser,
// mutable globals or runtime header crosses the application boundary.
// Mode 0 emits the full module or raw signature, also used in cache keys.
// Modes 1/2 complete the parameter list after a checked or wrapper prefix.
unverified proc moduleSignature(f,mode) uses [spec,parameterRow,paramUnit,extent,updateCount,signatureHead,moduleArgument,put,fnName,arity,cname,local] {
    [spec,f] var s = spec[f];
    [mode] if (!mode) {
        [put,signatureHead,fnName,f,arity,s] stream put(signatureHead(fnName[f],arity[f],s!=0));
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s] if (s) {
            [s,j] var p = s*8+j;
            [put,moduleArgument,fnName,f,j,extent,parameterRow,p,paramUnit,updateCount,mode] stream put(
                moduleArgument("0123456789",fnName[f],j,extent[parameterRow(p)],paramUnit[p]=="$string",updateCount[p],mode));
        } else { [put,cname,j,local,f] stream put(cname(j ? ",V v_" : "V v_",local[f*64+j])); }
        [j] j = j+1;
    }
    [put] return put(")");
}
unverified proc moduleHeader(f) uses [updateOutput,layoutKey,parameterRow,paramUnit,outUnit,strings,writeCount,updateCount,capture,finish,num,extent,spec,argType,arity,put,fnName,cname,moduleSignature] {
    // Check same-unit includes and separate linking against the same layout.
    [spec,f] var s = spec[f];
    [writeCount,s] var writes = writeCount[s];
    [arity,f] var args = arity[f];
    [] var j = 0;
    [capture] capture();
    // A single writable parameter keeps the v2 ABI even with multiple cells.
    [put,updateOutput,writes] stream put(updateOutput("0123456789",0,writes,0,0));
    [writes] if (writes) {
        [j,args] while (j<args) {
            [updateCount,s,j] if (updateCount[s*8+j]) { [num,j] num(j); [put] put("_"); }
            [j] j = j+1;
        }
    }
    [outUnit,s] if (outUnit[s]=="$string") { [put] put("t_"); }
    [num,args] num(args);
    [] j = 0;
    [j,args] while (j<args) {
        [s,j] var p = s*8+j;
        [put,layoutKey,extent,parameterRow,p,paramUnit] stream put(
            layoutKey("0123456789",extent[parameterRow(p)],paramUnit[p]=="$string",0,1));
        [j] j = j+1;
    }
    [put,cname,fnName,f] stream put(cname("_",fnName[f]));
    [finish] var layoutName = finish();
    [strings] if (strings[0]) {
        [put] put("#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n");
    }
    [put] put("#ifdef CL_API_DEFINED_"); [put,fnName,f] put(fnName[f]);
    [put] put("\n#ifndef CL_LAYOUT_"); [put,layoutName] put(layoutName);
    [put] put("\n#error incompatible Codelang parameter layout\n#endif\n#else\n#define CL_API_DEFINED_"); [put,fnName,f] put(fnName[f]);
    [put] put("\n#define CL_LAYOUT_"); [put,layoutName] put(layoutName);
    [put] put("\n#define cl_api_"); [put,fnName,f] put(fnName[f]); [put] put(" cl_entry_"); [put,layoutName] put(layoutName);
    [] j = 0;
    [j,args] while (j<args) {
        [parameterRow,extent,s,j] var width = extent[parameterRow(s*8+j)];
        [width] if (width) {
            [put] put("\n"); [put,argType,fnName,f,j] stream put(argType(fnName[f],j,"0123456789")); [put] put(" { long long data["); [num,width] num(width); [put] put("]; };");
        }
        [j] j = j+1;
    }
    [put] put("\nstruct cl_result_"); [put,fnName,f] put(fnName[f]);
    [put,outUnit,s] put(outUnit[s]=="$string" ? " { int status; struct cl_string value;" : " { int status; long long value;");
    [] j = 0;
    [j,args] while (j<args) {
        [updateCount,s,j] if (updateCount[s*8+j]) {
            [put] put(" "); [put,argType,fnName,f,j] stream put(argType(fnName[f],j,"0123456789"));
            [put,updateOutput,j,writes]
                stream put(updateOutput("0123456789",j,writes,0,1));
        }
        [j] j = j+1;
    }
    [put] put(" };\n");
    [moduleSignature,f] moduleSignature(f,0);
    [put] return put(";\n#endif\n");
}
// A command (-1) or module (0..2) owns its preamble and result layout.
// Runtime wrappers (3 ordinary, 4 direct) follow an existing definition.
// Each route checks arguments before the precondition and the call.
unverified proc emitModule(f,mode) uses [updateOutput,parameterRow,ownedText,emitJoin,emitSpan,strings,outUnit,isExempt,writeCount,updateCount,extent,showC,pureCount,issue,fnName,fnLine,summarize,reached,exempt,moduleHeader,schedule,emitUnit,moduleSignature,resultDeclaration,put,spec,arity,num,entryOffset,boundary,pre,showExpr,entryCall] {
    [mode] var cmd = mode<0;
    [] var i = 1;
    [spec,f] var s = spec[f];
    [writeCount,s] var writes = writeCount[s];
    [outUnit,s] var asText = outUnit[s]=="$string";
    [mode] var raw = mode>=3;
    [raw] if (!raw) {
        [cmd] if (cmd) {
            [put] put("#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n");
            [strings] if (strings[0]) {
                [put] put("#include <string.h>\n#define cl_text_different strcmp\n#define cl_text_length strlen\n#ifdef _WIN32\n#define WIN32_LEAN_AND_MEAN\n#include <windows.h>\n#include <shellapi.h>\n#ifdef _MSC_VER\n#pragma comment(lib,\"shell32.lib\")\n#endif\nstatic inline const char *cl_text_arg(int n, int i, char *out) {\n    int count = 0;\n    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);\n    if (!args) return NULL;\n    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, args[i], -1, out, 4097, NULL, NULL);\n    LocalFree(args);\n    return ok ? out : NULL;\n}\n#endif\n");
            }
        } else {
            [f,pureCount] if (f>pureCount[0]) { [issue,fnLine,f,fnName] issue(fnLine[f],"unverified-forbidden",fnName[f]); }
            [summarize,f] summarize(f);
            [i,pureCount] while (i<=pureCount[0]) {
                [isExempt,reached,i,pureCount,exempt] if (isExempt(reached[i],i,pureCount[0],exempt[i])) { [issue,fnLine,i,fnName] issue(fnLine[i],"unverified-forbidden",fnName[i]); }
                [i] i = i+1;
            }
            [moduleHeader,f] moduleHeader(f);
            [mode] if (mode==1) { [] return 0; }
            // Keep exported modules freestanding, including their byte comparisons.
            [strings] if (strings[0]) {
                [put] put("#ifndef CL_TEXT_HELPERS\n#define CL_TEXT_HELPERS\nstatic inline int cl_text_different(const char *a, const char *b) {\n    for (int i=0; i<=4096; ++i) {\n        if (a[i]!=b[i]) return (int)(unsigned char)a[i]-(int)(unsigned char)b[i];\n        if (!a[i]) return 0;\n    }\n    return 1;\n}\nstatic inline int cl_text_length(const char *s) {\n    for (int i=0; i<=4096; ++i) if (!s[i]) return i;\n    return -1;\n}\n#endif\n");
            }
        }
        [put,emitJoin,ownedText,cmd] put(emitJoin(ownedText[0],!cmd));
        [put,emitSpan,strings] put(emitSpan(strings[2]));
        [] i = 0;
        [i,pureCount] while (i<pureCount[0]) {
            [schedule,i] var g = schedule[i];
            [cmd,reached,g] if (cmd || reached[g]) {
                [mode,g,f] if (mode==2 && g==f) { [showC,f] showC(f,1); }
                else { [emitUnit,g] emitUnit(g); }
            }
            [i] i = i+1;
        }
        [cmd] if (cmd) {
            [put] put("int main(int argc,char **argv) {\n    if (argc!=");
            [parameterRow,num,entryOffset,arity,f,extent,s] num(entryOffset(1,arity[f],extent[parameterRow(s*8),8]));
            [put] put(") return 2;\n");
            [arity,f] if (arity[f]) { [put] put("    char *end;\n"); }
            [strings] if (strings[0]) { [put] put("    (void)argv;\n"); [arity,f] if (arity[f]) { [put] put("    (void)sizeof end;\n"); } }
        } else {
            [moduleSignature,f] moduleSignature(f,0);
            [put,resultDeclaration,fnName,f,asText,writes]
                stream put(resultDeclaration(fnName[f],asText,writes,", {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}"));
        }
    }
    [raw,mode,cmd] var abi = raw ? mode-1 : cmd;
    [boundary,f,abi] boundary(f,abi);
    [pre,s] if (pre[s]) {
        [put,raw,cmd] put(raw ? "if(!(" : cmd ? "    if (!(" : "    r.status = 2;\n    if (!(");
        [showExpr,pre,s] showExpr(pre[s],2);
        [put,raw,cmd] put(raw ? ")) cl_stop(\"precondition\");\n" : cmd ? ")) return 2;\n" : ")) return r;\n");
    }
    [put,entryCall,fnName,f,abi,arity,asText,writes] stream put(entryCall(fnName[f],
        abi ? "v0,v1,v2,v3,v4,v5,v6,v7" : "v0, v1, v2, v3, v4, v5, v6, v7",arity[f],asText,writes,abi));
    [raw,cmd,writes] if (raw || cmd && !writes) { [] return 0; }
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [s,i] var p = s*8+i;
        [updateCount,p] if (updateCount[p]) {
            [put,updateOutput,i,writes,extent,parameterRow,p,cmd]
                stream put(updateOutput("0123456789",i,writes,extent[parameterRow(p)],cmd+2));
        }
        [i] i = i+1;
    }
    [put,cmd] return put(cmd ? "    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n" :
        "    r.status = 0;\n    return r;\n}\n");
}

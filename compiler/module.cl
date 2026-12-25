// A freestanding C11 entry point. No user pointer, I/O, string parser,
// mutable globals or runtime header crosses the application boundary.
// The same parameter walk emits the declaration and definition. Raw
// procedures follow pureCount and use the runtime's V convention.
unverified proc moduleSignature(f) uses [pureCount,parameterRow,paramUnit,extent,spec,signatureHead,moduleArgument,put,fnName,arity,num,cname,local] {
    [pureCount,f] var exported = f<=pureCount[0];
    [put,signatureHead,fnName,f,arity,exported] stream put(signatureHead(fnName[f],arity[f],exported));
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [j] if (j) { [put,exported] put(exported ? ", " : ","); }
        [exported] if (exported) {
            [spec,f,j] var p = spec[f]*8+j;
            [put,moduleArgument,fnName,f,j,extent,parameterRow,p,paramUnit] stream put(
                moduleArgument(fnName[f],j,extent[parameterRow(p)],paramUnit[p]=="$string"));
            [num,j] num(j);
        } else { [put,cname,local,f,j] stream put(cname("V v_",local[f*64+j])); }
        [j] j = j+1;
    }
    [put] return put(")");
}
unverified proc moduleHeader(f) uses [layoutKey,parameterRow,paramUnit,outUnit,strings,writeCount,updateCount,capture,finish,num,extent,spec,argType,arity,put,fnName,moduleSignature] {
    // Check same-unit includes and separate linking against the same layout.
    [spec,f] var s = spec[f];
    [writeCount,s] var writes = writeCount[s];
    [] var j = 0;
    [capture] capture();
    // A single writable parameter keeps the v2 ABI even with multiple cells.
    [writes] if (writes) {
        [writes] if (writes==1) { [put] put("v2_"); }
        else { [put] put("v3_"); [num,writes] num(writes); [put] put("_"); }
        [j,arity,f] while (j<arity[f]) {
            [updateCount,s,j] if (updateCount[s*8+j]) { [num,j] num(j); [put] put("_"); }
            [j] j = j+1;
        }
    } else { [put] put("v1_"); }
    [outUnit,s] if (outUnit[s]=="$string") { [put] put("t_"); }
    [num,arity,f] num(arity[f]);
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [put,layoutKey,extent,parameterRow,p,paramUnit] stream put(
            layoutKey("0123456789",extent[parameterRow(p)],paramUnit[p]=="$string",0,1));
        [j] j = j+1;
    }
    [put] put("_"); [put,fnName,f] put(fnName[f]);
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
    [j,arity,f] while (j<arity[f]) {
        [parameterRow,extent,s,j] var width = extent[parameterRow(s*8+j)];
        [width] if (width) {
            [put] put("\n"); [put,argType,fnName,f,j] put(argType(fnName[f],j)); [put] put(" { long long data["); [num,width] num(width); [put] put("]; };");
        }
        [j] j = j+1;
    }
    [put] put("\nstruct cl_result_"); [put,fnName,f] put(fnName[f]);
    [put,outUnit,s] put(outUnit[s]=="$string" ? " { int status; struct cl_string value;" : " { int status; long long value;");
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [updateCount,s,j] if (updateCount[s*8+j]) {
            [put] put(" "); [put,argType,fnName,f,j] put(argType(fnName[f],j)); [put] put(" updated");
            [writes] if (writes>1) { [num,j] num(j); }
            [put] put(";");
        }
        [j] j = j+1;
    }
    [put] put(" };\n");
    [moduleSignature,f] moduleSignature(f);
    [put] return put(";\n#endif\n");
}
// A command (-1) or module (0..2) owns its preamble and result layout.
// Runtime wrappers (3 ordinary, 4 direct) follow an existing definition.
// Each route checks arguments before the precondition and the call.
unverified proc emitModule(f,mode) uses [parameterRow,ownedText,emitJoin,emitSpan,strings,outUnit,isExempt,writeCount,updateCount,extent,showC,pureCount,issue,fnName,fnLine,summarize,reached,exempt,moduleHeader,schedule,emitUnit,moduleSignature,put,spec,arity,num,entryOffset,boundary,pre,showExpr,entryCall] {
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
            [moduleSignature,f] moduleSignature(f);
            [put] put(" {\n    struct cl_result_"); [put,fnName,f] put(fnName[f]);
            [put,asText] put(asText ? " r = {1, {{0}}" : " r = {1, 0");
            [] i = 0;
            [i,writes] while (i<writes) { [put] put(", {{0}}"); [i] i = i+1; }
            [put] put("};\n");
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
            [cmd] if (cmd) {
                [put] put("    for (int j=0; j<"); [parameterRow,num,extent,p] num(extent[parameterRow(p)]);
                [put] put("; ++j) if (printf(\" %lld\",v"); [num,i] num(i);
                [put] put("[j])<0) return 2;\n");
            } else {
                [put] put("    r.updated"); [writes] if (writes>1) { [num,i] num(i); }
                [put] put(" = input"); [num,i] num(i); [put] put(";\n");
            }
        }
        [i] i = i+1;
    }
    [put,cmd] return put(cmd ? "    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n" :
        "    r.status = 0;\n    return r;\n}\n");
}

// The context graph and C sections visit the same nodes in source order.
// The dependency checker places the final result in the last wave.
unverified proc emitWaves(f,cOutput) uses [nodeUnit,nodeCount,put,num,arity,wave,showExpr,nodeExpr,nodeName,quote] {
    [f] var first = f*32;
    [first,nodeCount,f] var limit = first+nodeCount[f];
    [cOutput] if (!cOutput) { [put] put(",\"waves\":["); }
    [] var level = 1;
    [level,wave,limit] while (level<=wave[limit-1]) {
        [] var width = 0;
        [first] var i = first;
        [cOutput] if (cOutput) {
            [i,limit] while (i<limit) {
                [wave,i,level] if (wave[i]==level) { [width] width = width+1; }
                [i] i = i+1;
            }
            [width] if (width>1) {
                [put] put("#ifdef _OPENMP\n#pragma omp parallel sections num_threads("); [num,width] num(width);
                [put] put(")\n#endif\n    {\n");
            }
            [first] i = first;
        } else { [put,level] put(level>1 ? "],[" : "["); }
        [] var found = 0;
        [i,limit] while (i<limit) {
            [wave,i,level] if (wave[i]==level) {
                [cOutput] if (cOutput) {
                    [width] if (width>1) { [put] put("#ifdef _OPENMP\n#pragma omp section\n#endif\n"); }
                    [nodeUnit,i] var owned = nodeUnit[i]=="$string";
                    [put,owned] put(owned ? "    { s" : "    { v"); [num,arity,f,i,first] num(arity[f]+i-first); [put] put(" = ");
                    [showExpr,nodeExpr,i,owned] showExpr(nodeExpr[i],owned ? 3 : 2); [put] put("; }\n");
                } else {
                    [found] if (found) { [put] put(","); }
                    [quote,nodeName,i] quote(nodeName[i]);
                    [] found = 1;
                }
            }
            [i] i = i+1;
        }
        [width] if (width>1) { [put] put("    }\n"); }
        [level] level = level+1;
    }
    [cOutput,put] return cOutput ? 0 : put("]]");
}

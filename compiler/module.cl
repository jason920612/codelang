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
unverified proc moduleHeader(f) uses [parameterRow,paramUnit,outUnit,strings,writeCount,updateCount,capture,finish,num,extent,spec,argType,arity,put,fnName,moduleSignature] {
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
        [put] put("_");
        [paramUnit,s,j] if (paramUnit[s*8+j]=="$string") { [put] put("t"); }
        else { [parameterRow,num,extent,s,j] num(extent[parameterRow(s*8+j)]); }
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
unverified proc emitModule(f,mode) uses [parameterRow,ownedText,emitJoin,emitSpan,strings,paramUnit,outUnit,isExempt,writeCount,updateCount,extent,showC,pureCount,issue,fnName,fnLine,summarize,reached,exempt,moduleHeader,schedule,emitUnit,moduleSignature,put,spec,arity,num,lower,upper,pre,showExpr,showNumber] {
    [f,pureCount] if (f>pureCount[0]) { [issue,fnLine,f,fnName] issue(fnLine[f],"unverified-forbidden",fnName[f]); }
    [summarize,f] summarize(f);
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [isExempt,reached,i,pureCount,exempt] if (isExempt(reached[i],i,pureCount[0],exempt[i])) { [issue,fnLine,i,fnName] issue(fnLine[i],"unverified-forbidden",fnName[i]); }
        [i] i = i+1;
    }
    [moduleHeader,f] moduleHeader(f);
    [mode] if (mode==1) { [] return 0; }
    // Keep exported modules freestanding, including their byte comparisons.
    [strings] if (strings[0]) {
        [put] put("#ifndef CL_TEXT_HELPERS\n#define CL_TEXT_HELPERS\n");
        [put] put("static inline int cl_text_different(const char *a, const char *b) {\n    for (int i=0; i<=4096; ++i) {\n        if (a[i]!=b[i]) return (int)(unsigned char)a[i]-(int)(unsigned char)b[i];\n        if (!a[i]) return 0;\n    }\n    return 1;\n}\n");
        [put] put("static inline int cl_text_length(const char *s) {\n    for (int i=0; i<=4096; ++i) if (!s[i]) return i;\n    return -1;\n}\n#endif\n");
    }
    [put,emitJoin,ownedText] put(emitJoin(ownedText[0],1));
    [put,emitSpan,strings] put(emitSpan(strings[2]));
    [] i = 0;
    [i,pureCount] while (i<pureCount[0]) {
        [schedule,i] var g = schedule[i];
        [reached,g] if (reached[g]) {
            [mode,g,f] if (mode==2 && g==f) { [showC,f] showC(f,1); }
            else { [emitUnit,g] emitUnit(g); }
        }
        [i] i = i+1;
    }
    [moduleSignature,f] moduleSignature(f);
    [put] put(" {\n    struct cl_result_"); [put,fnName,f] put(fnName[f]);
    [spec,f] var s = spec[f];
    [writeCount,s] var writes = writeCount[s];
    [outUnit,s] var asText = outUnit[s]=="$string";
    [put,asText] put(asText ? " r = {1, {{0}}" : " r = {1, 0");
    [] i = 0;
    [i,writes] while (i<writes) { [put] put(", {{0}}"); [i] i = i+1; }
    [put] put("};\n");
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [s,i] var p = s*8+i;
        [paramUnit,p] if (paramUnit[p]=="$string") {
            [put] put("    const char *v"); [num,i] num(i); [put] put(" = input"); [num,i] num(i);
            [put] put(".data;\n    if (cl_text_length(v"); [num,i] num(i); [put] put(")<0) return r;\n");
        } else {
            [parameterRow,extent,p] var width = extent[parameterRow(p)];
            [width] if (width) {
                [put,p,updateCount] put(updateCount[p] ? "    long long *v" : "    const long long *v");
                [num,i] num(i); [put] put(" = input"); [num,i] num(i);
                [put] put(".data;\n    for (int j=0; j<"); [num,width] num(width); [put] put("; ++j)\n");
            }
            [put] put("    if (v"); [num,i] num(i); [width] if (width) { [put] put("[j]"); }
            [put] put(" < "); [showNumber,lower,p] showNumber(lower[p],2);
            [put] put(" || v"); [num,i] num(i); [width] if (width) { [put] put("[j]"); }
            [put] put(" > "); [showNumber,upper,p] showNumber(upper[p],2); [put] put(") return r;\n");
        }
        [i] i = i+1;
    }
    [pre,s] if (pre[s]) {
        [put] put("    r.status = 2;\n    if (!("); [showExpr,pre,s] showExpr(pre[s],2); [put] put(")) return r;\n");
    }
    [put] put("    r.value = f_"); [put,fnName,f] put(fnName[f]); [put] put("(");
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [i] if (i) { [put] put(", "); }
        [put] put("v"); [num,i] num(i);
        [i] i = i+1;
    }
    [put] put(");\n");
    [] i = 0;
    [i,arity,f] while (i<arity[f]) {
        [updateCount,s,i] if (updateCount[s*8+i]) {
            [put] put("    r.updated"); [writes] if (writes>1) { [num,i] num(i); }
            [put] put(" = input"); [num,i] num(i); [put] put(";\n");
        }
        [i] i = i+1;
    }
    [put] return put("    r.status = 0;\n    return r;\n}\n");
}

// Each wave is an antichain of the checked dataflow graph. Only the selected
// entry uses parallel sections. All child calls remain serial and local.
unverified proc emitWaves(f,asText) uses [nodeUnit,nodeCount,put,num,arity,wave,showExpr,nodeExpr,retSlot] {
    [f] var first = f*32;
    [first,nodeCount,f] var limit = first+nodeCount[f];
    [first] var i = first;
    [i,limit] while (i<limit) {
        [nodeUnit,i] var text = nodeUnit[i]=="$string";
        [arity,f,i,first] var idx = arity[f]+i-first;
        [put,text] put(text ? "    struct cl_string s" : "    long long v"); [num,idx] num(idx); [put] put(";\n");
        [text,i,limit] if (text && i+1<limit) {
            [put] put("    const char *v"); [num,idx] num(idx); [put] put(" = s"); [num,idx] num(idx); [put] put(".data;\n");
        }
        [i] i = i+1;
    }
    [] var level = 1;
    [level,wave,limit] while (level<=wave[limit-1]) {
        [] var width = 0;
        [first] i = first;
        [i,limit] while (i<limit) {
            [wave,i,level] if (wave[i]==level) { [width] width = width+1; }
            [i] i = i+1;
        }
        [width] if (width>1) {
            [put] put("#ifdef _OPENMP\n#pragma omp parallel sections num_threads("); [num,width] num(width);
            [put] put(")\n#endif\n    {\n");
        }
        [first] i = first;
        [i,limit] while (i<limit) {
            [wave,i,level] if (wave[i]==level) {
                [width] if (width>1) { [put] put("#ifdef _OPENMP\n#pragma omp section\n#endif\n"); }
                [nodeUnit,i] var owned = nodeUnit[i]=="$string";
                [put,owned] put(owned ? "    { s" : "    { v"); [num,arity,f,i,first] num(arity[f]+i-first); [put] put(" = ");
                [showExpr,nodeExpr,i,owned] showExpr(nodeExpr[i],owned ? 3 : 2); [put] put("; }\n");
            }
            [i] i = i+1;
        }
        [width] if (width>1) { [put] put("    }\n"); }
        [level] level = level+1;
    }
    [put,asText] put(asText ? "    return s" : "    return v"); [num,retSlot,arity,f,nodeCount] num(retSlot(arity[f],nodeCount[f])); [put] return put(";\n}\n");
}
unverified proc showWaves(f) uses [nodeCount,wave,put,quote,nodeName] {
    [f] var first = f*32;
    [first,nodeCount,f] var limit = first+nodeCount[f];
    [put] put(",\"waves\":[");
    [] var level = 1;
    [level,wave,limit] while (level<=wave[limit-1]) {
        [level] if (level>1) { [put] put(","); }
        [put] put("[");
        [] var found = 0;
        [first] var i = first;
        [i,limit] while (i<limit) {
            [wave,i,level] if (wave[i]==level) {
                [found] if (found) { [put] put(","); }
                [quote,nodeName,i] quote(nodeName[i]);
                [] found = 1;
            }
            [i] i = i+1;
        }
        [put] put("]");
        [level] level = level+1;
    }
    [put] return put("]");
}

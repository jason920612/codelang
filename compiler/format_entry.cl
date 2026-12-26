// Parts 0..3 follow the entry convention. Only a command needs two
// more fragments (4, 5) separated by the two identical argv indices.
intent TextInput(digits: string, position: 0..7, partId: 0..5) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == (partId >= 2 && partId <= 3 ? "const char *v" + digits[position:position+1] + "=cl_ptr(t" +
        digits[position:position+1] + ");if(strlen(v" + digits[position:position+1] + ")>4096) cl_stop(\"string-length\");\n" :
        partId == 0 ? "    const char *v" + digits[position:position+1] + " = input" +
        digits[position:position+1] + ".data;\n    if (cl_text_length(v" + digits[position:position+1] + ")<0) return r;\n" :
        partId == 1 ? "#ifdef _WIN32\n    char utf8" + digits[position:position+1] +
        "[4097];\n    const char *v" + digits[position:position+1] + "=cl_text_arg(argc," :
        partId == 4 ? ",utf8" + digits[position:position+1] + ");\n#else\n    const char *v" +
        digits[position:position+1] + "=argv[" : "];\n#endif\n    if (!v" + digits[position:position+1] +
        " || strlen(v" + digits[position:position+1] + ")>4096) return 2;\n");
}
proc textInput implements TextInput {
    [digits,position] var id: string = digits[position:position+1];
    [partId] if (partId >= 2 && partId <= 3) { [id] return "const char *v" + id + "=cl_ptr(t" + id +
        ");if(strlen(v" + id + ")>4096) cl_stop(\"string-length\");\n"; }
    [partId] if (partId == 0) { [id] return "    const char *v" + id + " = input" + id +
        ".data;\n    if (cl_text_length(v" + id + ")<0) return r;\n"; }
    [partId] if (partId == 1) { [id] return "#ifdef _WIN32\n    char utf8" + id +
        "[4097];\n    const char *v" + id + "=cl_text_arg(argc,"; }
    [partId] if (partId == 4) { [id] return ",utf8" + id + ");\n#else\n    const char *v" + id + "=argv["; }
    [id] return "];\n#endif\n    if (!v" + id + " || strlen(v" + id + ")>4096) return 2;\n";
}

intent NumberInput<i64>(digits: string, position: 0..7, width: 0..1024, writes: 0..16, mode: 0..3) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (mode == 1 ? "    long long v" + digits[position:position+1] : "") +
        (width == 0 ? (mode == 1 ? ";\n" : "") :
            (mode >= 2 ? "for(int j=0;j<" :
            mode == 1 ? "[" + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
            digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "];\n    for(int j=0; j<" :
            (writes > 0 ? "    long long *v" : "    const long long *v") +
            digits[position:position+1] + " = input" + digits[position:position+1] + ".data;\n    for (int j=0; j<") +
            (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
            digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
            (mode >= 2 ? ";++j) " : mode == 1 ? "; ++j) {\n" : "; ++j)\n")) +
        (mode >= 2 ? "if(v" : mode == 1 ? "    errno=0;\n    v" + digits[position:position+1] +
        (width == 0 ? "" : "[j]") + "=strtoll(argv[" : "    if (v");
}
proc numberInput implements NumberInput {
    [digits,width,widthText] var n: string = width == 0 ? "" : widthText(digits,width);
    [mode] if (mode >= 2) { [width,n] return (width == 0 ? "" : "for(int j=0;j<" + n + ";++j) ") + "if(v"; }
    [digits,position] var id: string = digits[position:position+1];
    [mode] if (mode == 0) {
        [width] if (width == 0) { [] return "    if (v"; }
        [writes,id,n] return (writes > 0 ? "    long long *v" : "    const long long *v") +
            id + " = input" + id + ".data;\n    for (int j=0; j<" + n + "; ++j)\n" + "    if (v";
    }
    [id,width,n] return "    long long v" + id +
        (width == 0 ? ";\n" : "[" + n + "];\n    for(int j=0; j<" + n + "; ++j) {\n") +
        ("    errno=0;\n    v" + id + (width == 0 ? "" : "[j]") + "=strtoll(argv[");
}

// Both limits must compare the same parameter or array element.
intent BoundOperator(digits: string, position: 0..7, width: 0..1024, mode: 0..3, upperSide: 0..1) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == digits[position:position+1] + (width == 0 ? "" : "[j]") +
        (mode == 0 ? (upperSide == 1 ? " > " : " < ") : (upperSide == 1 ? ">" : "<"));
}
proc boundOperator implements BoundOperator {
    [digits,position,width,mode,upperSide] return digits[position:position+1] + (width == 0 ? "" : "[j]") +
        (mode == 0 ? (upperSide == 1 ? " > " : " < ") : (upperSide == 1 ? ">" : "<"));
}

// The comma spacing is part of the existing C interface's spelling.
// The selected prefix always ends exactly at the last variable.
intent EntryCall(name: string, fields: string, countArgs: 0..8, asText: 0..1, writes: 0..8, mode: 0..3) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && (mode != 3 || asText == 1) &&
        fields == (mode > 0 ? "v0,v1,v2,v3,v4,v5,v6,v7" : "v0, v1, v2, v3, v4, v5, v6, v7");
    ensures result == (mode == 3 ? "struct cl_string out=f_" :
        mode == 2 ? (asText == 1 ? "return cl_s(f_" : "return f_") : mode == 0 ? "    r.value = f_" : writes > 0 ?
        (asText == 1 ? "    struct cl_string result = f_" : "    long long result = f_") :
        (asText == 1 ? "    return printf(\"%s\\n\",f_" : "    return printf(\"%lld\\n\",f_")) +
        (name + "(" + fields[0:countArgs == 0 ? 0 : mode > 0 ? countArgs*3-1 : countArgs*4-2]) +
        (mode == 3 ? ");return cl_write(out.data,strlen(out.data));}\n" :
        mode == 2 ? (asText == 1 ? ").data);}\n" : ");}\n") : mode == 0 ? ");\n" : writes == 0 ?
        (asText == 1 ? ").data)<0 || fflush(stdout) ? 2 : 0;\n}\n" : "))<0 || fflush(stdout) ? 2 : 0;\n}\n") :
        (asText == 1 ? ");\n    if (printf(\"%s\",result.data)<0) return 2;\n" : ");\n    if (printf(\"%lld\",result)<0) return 2;\n"));
}
proc entryCall implements EntryCall {
    [countArgs,mode] var end = countArgs == 0 ? 0 : mode > 0 ? countArgs*3-1 : countArgs*4-2;
    [name,fields,end] var invocation: string = name + "(" + fields[0:end];
    [mode] if (mode == 3) { [invocation] return "struct cl_string out=f_" + invocation + ");return cl_write(out.data,strlen(out.data));}\n"; }
    [mode] if (mode == 2) { [invocation,asText] return (asText == 1 ? "return cl_s(f_" : "return f_") +
        invocation + (asText == 1 ? ").data);}\n" : ");}\n"); }
    [mode] if (mode == 0) { [invocation] return "    r.value = f_" + invocation + ");\n"; }
    [writes] if (writes == 0) {
        [invocation,asText] return (asText == 1 ? "    return printf(\"%s\\n\",f_" : "    return printf(\"%lld\\n\",f_") +
            invocation + (asText == 1 ? ").data)<0 || fflush(stdout) ? 2 : 0;\n}\n" : "))<0 || fflush(stdout) ? 2 : 0;\n}\n");
    }
    [asText,invocation] return (asText == 1 ? "    struct cl_string result = f_" : "    long long result = f_") +
        invocation + (asText == 1 ? ");\n    if (printf(\"%s\",result.data)<0) return 2;\n" :
        ");\n    if (printf(\"%lld\",result)<0) return 2;\n");
}

intent SliceBoundText<i64>(name: string, width: 1..1024, digits: string) -> string {
    uses [WidthText];
    requires #name > 0 && #name <= 63 && digits == "0123456789";
    ensures result == ",sizeof(b_" + name + ")/sizeof(b_" + name + "[0])-" +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "+1";
}
proc sliceBoundText implements SliceBoundText {
    [name,widthText,digits,width] return ",sizeof(b_" + name + ")/sizeof(b_" + name + "[0])-" + widthText(digits,width) + "+1";
}

intent RawOperation(kind: string, name: string, direct: 0..1) -> string {
    uses [MathOp];
    requires #kind > 0 && #kind <= 5 && #name <= 63 &&
        (kind != "call" && kind != "at" && kind != "slice" || #name > 0);
    ensures result == (kind == "!" ? "(!" : kind == "neg" ? "cl_sub(0," :
        kind == "at" ? "AT(b_" + name + "," : kind == "slice" ? "cl_index(" :
        kind == "call" ? (direct == 1 ? "w_" : "z_") + name + "(" :
        kind == "+" ? "cl_add(" : kind == "-" ? "cl_sub(" : kind == "*" ? "cl_mul(" :
        kind == "/" ? "cl_div(" : kind == "%" ? "cl_mod(" : "");
}
proc rawOperation implements RawOperation {
    [kind] if (kind == "!") { [] return "(!"; }
    [kind] if (kind == "neg") { [] return "cl_sub(0,"; }
    [kind] if (kind == "at") { [name] return "AT(b_" + name + ","; }
    [kind] if (kind == "slice") { [] return "cl_index("; }
    [kind] if (kind == "call") { [direct,name] return (direct == 1 ? "w_" : "z_") + name + "("; }
    [kind,mathOp] var code: 0..5 = mathOp(kind);
    [code] return code == 1 ? "cl_add(" : code == 2 ? "cl_sub(" : code == 3 ? "cl_mul(" :
        code == 4 ? "cl_div(" : code == 5 ? "cl_mod(" : "";
}

// Typed C exports use the C scalar type only at the public boundary.
// Each internal numeric slot is still a signed integer or an ordered key.
intent RefABIType(kind:0..3) -> string {
    uses [];
    ensures result==(kind==0 ? "long long" : kind==1 ? "double" : kind==2 ? "float" : "struct cl_string");
}
fn refABIType implements RefABIType {
    return [kind] = kind==3 ? "struct cl_string" : kind==2 ? "float" : kind==1 ? "double" : "long long";
}

// The result tag and each input tag distinguish signed keys, binary64,
// binary32 and text even when two C types have the same width.
intent RefABIStart(name:string, args:0..8, resultKind:0..3, phase:0..3) -> string {
    uses [RefABIType,SignatureHead];
    requires #name>0 && #name<=63;
    ensures result==(phase==2 ? "struct cl_result_"+name+" { int status; "+
        (resultKind==0 ? "long long" : resultKind==1 ? "double" : resultKind==2 ? "float" : "struct cl_string")+
        " value;" : phase==3 ? "struct cl_result_"+name+" cl_api_"+name+(args==0 ? "(void" : "(") : "");
}
proc refABIStart implements RefABIStart {
    [phase] if (phase==3) { [signatureHead,name,args] return signatureHead(name,args,1); }
    [phase] if (phase<2) { [] return ""; }
    [name,refABIType,resultKind] return "struct cl_result_"+name+" { int status; "+refABIType(resultKind)+" value;";
}

// One layout component per argument. The mode digit is followed by the
// precision digit, then a decimal width. An underscore starts each field.
// The result kind and argument count precede these components in the key.
intent RefABIKey(digits:string, kind:0..3, width:0..1024, writable:0..1) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="_"+digits[writable:writable+1]+digits[kind:kind+1]+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1]) &&
        #result>=4 && #result<=7;
}
proc refABIKey implements RefABIKey {
    [digits,writable,kind,widthText,width] return "_"+digits[writable:writable+1]+digits[kind:kind+1]+widthText(digits,width);
}

intent RefABIField(digits:string, name:string, pos:0..7, kind:0..3, width:0..1024,
                   writable:0..1, writes:0..8, phase:0..3) -> string {
    uses [ArgType,WidthText,RefABIKey,RefABIType];
    requires digits=="0123456789" && #name>0 && #name<=63 && (kind!=3 || width==0) &&
        (writable==0 || width>0 && writes>0);
    ensures result==(phase==0 ? "_"+digits[writable:writable+1]+digits[kind:kind+1]+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1]) :
        phase==1 ? (width==0 ? "" : ("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" { "+
        (kind==0 ? "long long" : kind==1 ? "double" : kind==2 ? "float" : "struct cl_string")+" data["+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"]; };\n") :
        phase==2 ? (writable==0 ? "" : " "+("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" updated"+
            (writes==1 ? "" : digits[pos:pos+1])+";") :
        (width==0 ? (kind==0 ? "long long" : kind==1 ? "double" : kind==2 ? "float" : "struct cl_string") :
            "struct cl_arg_"+name+"_"+digits[pos:pos+1])+" input"+digits[pos:pos+1]);
}
proc refABIField implements RefABIField {
    [phase] if (phase==0) {
        [refABIKey,digits,kind,width,writable] return refABIKey(digits,kind,width,writable);
    }
    [digits,pos] var index:string=digits[pos:pos+1];
    [argType,name,pos,digits] var arrayName:string=argType(name,pos,digits);
    [phase] if (phase==2) {
        [writable,arrayName,writes,index] return writable==0 ? "" : " "+arrayName+" updated"+(writes==1 ? "" : index)+";";
    }
    [phase,width] if (phase==1 && width==0) { [] return ""; }
    [phase,width] if (phase==3 && width>0) { [arrayName,index] return arrayName+" input"+index; }
    [refABIType,kind] var typeName:string=refABIType(kind);
    [phase] if (phase==1) {
        [arrayName,typeName,widthText,digits,width] return arrayName+" { "+typeName+" data["+widthText(digits,width)+"]; };\n";
    }
    [typeName,index] return typeName+" input"+index;
}

intent RefABIHeader(digits:string, name:string, kind:0..3, args:0..8, layout:string) -> string {
    uses [];
    requires digits=="0123456789" && #name>0 && #name<=63 && #layout<=56;
    ensures result=="#ifdef CL_API_DEFINED_"+name+"\n#ifndef CL_LAYOUT_"+("v4_"+digits[kind:kind+1]+digits[args:args+1]+layout+"_"+name)+
        "\n#error incompatible Codelang parameter layout\n#endif\n#else\n#define CL_API_DEFINED_"+name+
        "\n#define CL_LAYOUT_"+("v4_"+digits[kind:kind+1]+digits[args:args+1]+layout+"_"+name)+
        "\n#define cl_api_"+name+" cl_entry_"+("v4_"+digits[kind:kind+1]+digits[args:args+1]+layout+"_"+name)+"\n";
}
proc refABIHeader implements RefABIHeader {
    [digits,kind,args,layout,name] var key:string="v4_"+digits[kind:kind+1]+digits[args:args+1]+layout+"_"+name;
    [name,key] return "#ifdef CL_API_DEFINED_"+name+"\n#ifndef CL_LAYOUT_"+key+
        "\n#error incompatible Codelang parameter layout\n#endif\n#else\n#define CL_API_DEFINED_"+name+
        "\n#define CL_LAYOUT_"+key+"\n#define cl_api_"+name+" cl_entry_"+key+"\n";
}

// V, D and F distinguish signed, binary64 and binary32 storage.
// Mode 2 is the last, named result. It has no public input slot.
intent RefViewField(digits:string, name:string, pos:1..7, sizeArg:0..6,
        access:0..2, phase:0..3, precision:0..2) -> string {
    uses [ArgType,RefABIType];
    requires digits=="0123456789" && #name>0 && #name<=63 && sizeArg<pos;
    ensures result==(phase==0 ? (precision==0 ? "_V" : precision==1 ? "_D" : "_F")+
        digits[access:access+1]+digits[sizeArg:sizeArg+1] :
        access==2 ? (phase==2 ? " "+(precision==0 ? "long long" : precision==1 ? "double" : "float")+" *data;" :
            phase!=1 || precision==0 ? "" : precision==1 ?
            "double *cl_heap_acquire_f64(unsigned long long cells);\nvoid cl_heap_release_f64(double *data);\n" :
            "float *cl_heap_acquire_f32(unsigned long long cells);\nvoid cl_heap_release_f32(float *data);\n") :
        phase==1 ? ("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" { "+
            (access==1 ? "" : "const ")+(precision==0 ? "long long" : precision==1 ? "double" : "float")+
            " *data; unsigned long long length; };\n" :
        phase==2 ? "" : ("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" input"+digits[pos:pos+1]);
}
proc refViewField implements RefViewField {
    [phase] if (phase==0) {
        [precision,digits,access,sizeArg] return (precision==2 ? "_F" : precision==1 ? "_D" : "_V")+
            digits[access:access+1]+digits[sizeArg:sizeArg+1];
    }
    [access] if (access==2) {
        [phase] if (phase==2) { [refABIType,precision] return " "+refABIType(precision)+" *data;"; }
        [phase,precision] if (phase!=1 || precision==0) { [] return ""; }
        [precision] return precision==1 ?
            "double *cl_heap_acquire_f64(unsigned long long cells);\nvoid cl_heap_release_f64(double *data);\n" :
            "float *cl_heap_acquire_f32(unsigned long long cells);\nvoid cl_heap_release_f32(float *data);\n";
    }
    [phase] if (phase==2) { [] return ""; }
    [argType,name,pos,digits] var typeName:string=argType(name,pos,digits);
    [phase] if (phase==3) { [typeName,digits,pos] return typeName+" input"+digits[pos:pos+1]; }
    [typeName,access,refABIType,precision] return typeName+" { "+(access==0 ? "const " : "")+
        refABIType(precision)+" *data; unsigned long long length; };\n";
}

// Check the entire public input before acquiring conversion buffers.
// Only integer loans are passed through without changing representation.
intent RefViewRead(digits:string, pos:1..7, sizeArg:0..6, writable:0..1, real:0..1) -> string {
    uses [];
    requires digits=="0123456789" && sizeArg<pos;
    ensures result=="    if (!cl_view_check(loans,&used,input"+digits[pos:pos+1]+".data,v"+
        digits[sizeArg:sizeArg+1]+",input"+digits[pos:pos+1]+".length,sizeof *input"+
        digits[pos:pos+1]+".data,"+digits[writable:writable+1]+")) return r;\n    for (cl_key j=0; j<v"+
        digits[sizeArg:sizeArg+1]+"; ++j)\n        if (!cl_in_range("+(real==1 ? "cl_encode(" : "")+
        "input"+digits[pos:pos+1]+".data[j]"+(real==1 ? ")," : ",");
}
proc refViewRead implements RefViewRead {
    [digits,pos] var index:string=digits[pos:pos+1];
    [digits,sizeArg] var n:string=digits[sizeArg:sizeArg+1];
    [index,n,digits,writable,real] return "    if (!cl_view_check(loans,&used,input"+index+".data,v"+n+
        ",input"+index+".length,sizeof *input"+index+".data,"+digits[writable:writable+1]+
        ")) return r;\n    for (cl_key j=0; j<v"+n+"; ++j)\n        if (!cl_in_range("+
        (real==0 ? "" : "cl_encode(")+"input"+index+".data[j]"+(real==0 ? "," : "),");
}

// A zero-length loan still needs a valid base for zero-offset slicing.
// Named results always own one allocation, including empty results.
intent RefViewOpen(digits:string, pos:1..7, sizeArg:0..6, access:0..2, real:0..1) -> string {
    uses [];
    requires digits=="0123456789" && sizeArg<pos;
    ensures result==(access==2 ? "    cl_key *v"+digits[pos:pos+1]+"=work["+digits[pos:pos+1]+
        "]=cl_zero(v"+digits[sizeArg:sizeArg+1]+");\n    if (!v"+digits[pos:pos+1]+") goto cl_finish;\n" :
        (real==0 ? "    cl_key empty"+digits[pos:pos+1]+"=0;\n    "+
            (access==0 ? "const " : "")+"cl_key *v"+digits[pos:pos+1]+"=v"+digits[sizeArg:sizeArg+1]+
            " ? input"+digits[pos:pos+1]+".data : &empty"+digits[pos:pos+1]+";\n" :
            "    cl_key empty"+digits[pos:pos+1]+"=0;\n    "+"cl_key *v"+digits[pos:pos+1]+"=&empty"+digits[pos:pos+1]+";\n    if (v"+digits[sizeArg:sizeArg+1]+
            ") {\n        v"+digits[pos:pos+1]+"=work["+digits[pos:pos+1]+"]=cl_heap_acquire(v"+
            digits[sizeArg:sizeArg+1]+");\n        if (!v"+digits[pos:pos+1]+") goto cl_finish;\n        for (cl_key j=0; j<v"+
            digits[sizeArg:sizeArg+1]+"; ++j) v"+digits[pos:pos+1]+"[j]=cl_encode(input"+digits[pos:pos+1]+".data[j]);\n    }\n"));
}
proc refViewOpen implements RefViewOpen {
    [digits,pos] var id:string=digits[pos:pos+1];
    [digits,sizeArg] var n:string=digits[sizeArg:sizeArg+1];
    [access] if (access==2) {
        [id,n] return "    cl_key *v"+id+"=work["+id+"]=cl_zero(v"+n+");\n    if (!v"+id+") goto cl_finish;\n";
    }
    [id] var localCell:string="    cl_key empty"+id+"=0;\n    ";
    [real] if (real==0) {
        [localCell,access,id,n] return localCell+(access==0 ? "const " : "")+"cl_key *v"+id+"=v"+n+
            " ? input"+id+".data : &empty"+id+";\n";
    }
    [localCell,id,n] return localCell+"cl_key *v"+id+"=&empty"+id+";\n    if (v"+n+
        ") {\n        v"+id+"=work["+id+"]=cl_heap_acquire(v"+n+");\n        if (!v"+id+
        ") goto cl_finish;\n        for (cl_key j=0; j<v"+n+"; ++j) v"+id+"[j]=cl_encode(input"+id+".data[j]);\n    }\n";
}

// A named output is the only writable argument. Integer storage can
// transfer directly. Floating results need a distinct, correctly typed
// destination before releasing the internal keys.
intent RefViewWrite(digits:string, pos:1..7, sizeArg:0..6, owned:0..1, precision:0..2) -> string {
    uses [];
    requires digits=="0123456789" && sizeArg<pos;
    ensures result==(precision==0 ? (owned==0 ? "" :
        "    r.data=v"+digits[pos:pos+1]+";\n    work["+digits[pos:pos+1]+"]=0;\n") :
        (owned==0 ? "" : "    r.data=cl_heap_acquire_"+(precision==1 ? "f64" : "f32")+"(v"+
            digits[sizeArg:sizeArg+1]+" ? v"+digits[sizeArg:sizeArg+1]+
            " : 1);\n    if (!r.data) { r.value=0; r.status=3; goto cl_finish; }\n")+
        "    for (cl_key j=0; j<v"+digits[sizeArg:sizeArg+1]+"; ++j) "+
        (owned==1 ? "r" : "input"+digits[pos:pos+1])+".data[j]=cl_value(v"+digits[pos:pos+1]+"[j]);\n");
}
proc refViewWrite implements RefViewWrite {
    [digits,pos] var id:string=digits[pos:pos+1];
    [digits,sizeArg] var n:string=digits[sizeArg:sizeArg+1];
    [precision] if (precision==0) {
        [owned,id] return owned==1 ? "    r.data=v"+id+";\n    work["+id+"]=0;\n" : "";
    }
    [owned,precision,n] var allocate:string=owned==1 ? "    r.data=cl_heap_acquire_"+
        (precision==2 ? "f32" : "f64")+"(v"+n+" ? v"+n+
        " : 1);\n    if (!r.data) { r.value=0; r.status=3; goto cl_finish; }\n" : "";
    [allocate,n,owned,id] return allocate+"    for (cl_key j=0; j<v"+n+"; ++j) "+
        (owned==0 ? "input"+id : "r")+".data[j]=cl_value(v"+id+"[j]);\n";
}

// Conversion resources belong to this invocation. All exits after
// opening storage go through one cleanup point. A transferred result
// has already been detached by RefViewWrite.
intent RefViewScope(name:string, stage:0..3, hasWork:0..1) -> string {
    uses [];
    requires #name>0 && #name<=63;
    ensures result==(stage==0 ? " {\n    struct cl_result_"+name+
        " r = {.status=1};\n    struct cl_loan loans[8];\n    int used=0;\n    (void)loans; (void)used;\n" :
        stage==1 ? (hasWork==1 ? "    cl_key *work[8]={0};\n    r.status=3;\n" : "") :
        stage==2 ? (hasWork==1 ? ")) goto cl_finish;\n" : ")) return r;\n") :
        "    r.status = 0;\n"+(hasWork==0 ? "" :
        "cl_finish:\n    for (int i=7; i>=0; --i) if (work[i]) cl_heap_release(work[i]);\n")+
        "    return r;\n}\n");
}
proc refViewScope implements RefViewScope {
    [stage] if (stage==0) { [name] return " {\n    struct cl_result_"+name+
        " r = {.status=1};\n    struct cl_loan loans[8];\n    int used=0;\n    (void)loans; (void)used;\n"; }
    [stage] if (stage==1) { [hasWork] return hasWork==0 ? "" : "    cl_key *work[8]={0};\n    r.status=3;\n"; }
    [stage] if (stage==2) { [hasWork] return hasWork==0 ? ")) return r;\n" : ")) goto cl_finish;\n"; }
    [hasWork] return "    r.status = 0;\n"+(hasWork==1 ?
        "cl_finish:\n    for (int i=7; i>=0; --i) if (work[i]) cl_heap_release(work[i]);\n" : "")+
        "    return r;\n}\n";
}

// No operand crosses into a checked function until all public arguments
// pass their exact key bounds. Both signs of zero encode as key zero.
intent RefABIRead(digits:string, pos:0..7, width:0..1024, precision:0..2) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    cl_key v"+digits[pos:pos+1]+(width==0 ? ";\n    " :
        "["+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"];\n    for (int j=0; j<"+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"; ++j)\n        ")+
        "if (!cl_accept(&v"+digits[pos:pos+1]+(width==0 ? "," : "[j],")+
        (precision==0 ? "" : "cl_encode(")+"input"+digits[pos:pos+1]+(width==0 ? "" : ".data[j]")+
        (precision==0 ? "," : "),");
}
proc refABIRead implements RefABIRead {
    [digits,pos] var index:string=digits[pos:pos+1];
    [widthText,digits,width] var amount:string=widthText(digits,width);
    [width,index,amount,precision] return "    cl_key v"+index+(width==0 ? ";\n    " :
        "["+amount+"];\n    for (int j=0; j<"+amount+"; ++j)\n        ")+
        "if (!cl_accept(&v"+index+(width==0 ? "," : "[j],")+(precision==0 ? "" : "cl_encode(")+
        "input"+index+(width==0 ? "" : ".data[j]")+(precision==0 ? "," : "),");
}

intent RefABICall(name:string, fields:string, args:0..8, kind:0..3) -> string {
    uses [];
    requires #name>0 && #name<=63 && fields=="v0,v1,v2,v3,v4,v5,v6,v7";
    ensures result=="    r.value = "+(kind==1 || kind==2 ? "cl_value(" : "")+"f_"+name+
        "("+fields[0:args==0 ? 0 : args*3-1]+(kind==1 || kind==2 ? "));\n" : ");\n");
}
proc refABICall implements RefABICall {
    [args] var end=args==0 ? 0 : args*3-1;
    [kind] var floating=kind==1 || kind==2 ? 1 : 0;
    [floating,name,fields,end] return "    r.value = "+(floating==1 ? "cl_value(" : "")+
        "f_"+name+"("+fields[0:end]+(floating==1 ? "));\n" : ");\n");
}

intent RefABIWrite(digits:string, pos:0..7, width:1..1024, floating:0..1, writes:1..8) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    for (int j=0; j<"+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"; ++j) r.updated"+
        (writes==1 ? "" : digits[pos:pos+1])+".data[j] = "+(floating==1 ? "cl_value(" : "")+
        "v"+digits[pos:pos+1]+(floating==1 ? "[j]);\n" : "[j];\n");
}
proc refABIWrite implements RefABIWrite {
    [digits,pos] var index:string=digits[pos:pos+1];
    [widthText,digits,width,writes,index,floating] return "    for (int j=0; j<"+widthText(digits,width)+
        "; ++j) r.updated"+(writes==1 ? "" : index)+".data[j] = "+(floating==1 ? "cl_value(" : "")+
        "v"+index+(floating==1 ? "[j]);\n" : "[j];\n");
}

// Both C targets use the same opcode spelling as the call site.
// Code 7 (truncation) is supplied by the target-specific preamble.
intent RefCArithmetic(digits:string, code:1..15) -> string {
    uses [RefCOperation];
    requires digits=="0123456789";
    ensures result==(code==7 ? "" : "static inline cl_key f_"+("0r"+digits[code/10:code/10+(code+1014)/1024]+
        digits[code%10:code%10+1])+(code<=4 || code>=11 && code<=14 ?
        "(cl_key x, cl_key y) { return "+(code<=4 ? "cl_encode" : "cl_single")+"(cl_value(x)"+
        (code==1 || code==11 ? "+" : code==2 || code==12 ? "-" : code==3 || code==13 ? "*" : "/")+
        "cl_value(y)); }\n" : code==5 || code==15 ? "(cl_key x) { return -x; }\n" :
        code==6 ? "(cl_key x) { return cl_encode((double)x); }\n" :
        code==8 ? "(cl_key x) { return cl_single(cl_value(x)); }\n" :
        code==9 ? "(cl_key x) { volatile float y = (float)x; return cl_encode(y); }\n" :
        "(cl_key x) { return x; }\n"));
}
proc refCArithmetic implements RefCArithmetic {
    [code] if (code==7) { [] return ""; }
    [code] var id=code>10 ? code-10 : code;
    [] var suffix:string="";
    [id] if (id<=4) {
        [id] var glyph:string=id==1 ? "+" : id==2 ? "-" : id==3 ? "*" : "/";
        [code,glyph] suffix="(cl_key x, cl_key y) { return "+
            (code<=4 ? "cl_encode" : "cl_single")+"(cl_value(x)"+glyph+"cl_value(y)); }\n";
    } else {
        [id] suffix=id==5 ? "(cl_key x) { return -x; }\n" :
            id==6 ? "(cl_key x) { return cl_encode((double)x); }\n" :
            id==8 ? "(cl_key x) { return cl_single(cl_value(x)); }\n" :
            id==9 ? "(cl_key x) { volatile float y = (float)x; return cl_encode(y); }\n" :
            "(cl_key x) { return x; }\n";
    }
    [digits,code,refCOperation,suffix] return "static inline cl_key f_"+refCOperation(digits,code)+suffix;
}

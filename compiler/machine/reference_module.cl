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

// V marks a borrowed integer view. The next digits identify access
// and the earlier length argument. Writable loans update caller storage
// directly, so only fixed arrays need fields in the result.
intent RefViewField(digits:string, name:string, pos:1..7, sizeArg:0..6,
        writable:0..1, phase:0..3) -> string {
    uses [ArgType];
    requires digits=="0123456789" && #name>0 && #name<=63 && sizeArg<pos;
    ensures result==(phase==0 ? "_V"+digits[writable:writable+1]+digits[sizeArg:sizeArg+1] :
        phase==1 ? ("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" { "+
            (writable==1 ? "" : "const ")+"long long *data; unsigned long long length; };\n" :
        phase==2 ? "" : ("struct cl_arg_"+name+"_"+digits[pos:pos+1])+" input"+digits[pos:pos+1]);
}
proc refViewField implements RefViewField {
    [phase] if (phase==0) { [digits,writable,sizeArg] return "_V"+digits[writable:writable+1]+digits[sizeArg:sizeArg+1]; }
    [phase] if (phase==2) { [] return ""; }
    [argType,name,pos,digits] var typeName:string=argType(name,pos,digits);
    [phase] if (phase==3) { [typeName,digits,pos] return typeName+" input"+digits[pos:pos+1]; }
    [typeName,writable] return typeName+" { "+(writable==0 ? "const " : "")+
        "long long *data; unsigned long long length; };\n";
}

// Form the loan only after its scalar length passed the range check.
// Give each empty view its own valid pointer for zero-offset slices.
intent RefViewRead(digits:string, pos:1..7, sizeArg:0..6, writable:0..1) -> string {
    uses [];
    requires digits=="0123456789" && sizeArg<pos;
    ensures result=="    cl_key empty"+digits[pos:pos+1]+"=0;\n    "+(writable==0 ? "const " : "")+
        "cl_key *v"+digits[pos:pos+1]+"=v"+digits[sizeArg:sizeArg+1]+" ? input"+digits[pos:pos+1]+
        ".data : &empty"+digits[pos:pos+1]+";\n    if (!cl_view_check(loans,&used,v"+digits[pos:pos+1]+
        ",v"+digits[sizeArg:sizeArg+1]+",input"+digits[pos:pos+1]+".length,"+digits[writable:writable+1]+",";
}
proc refViewRead implements RefViewRead {
    [digits,pos] var index:string=digits[pos:pos+1];
    [digits,sizeArg] var n:string=digits[sizeArg:sizeArg+1];
    [index,writable,n,digits] return "    cl_key empty"+index+"=0;\n    "+(writable==1 ? "" : "const ")+
        "cl_key *v"+index+"=v"+n+" ? input"+index+".data : &empty"+index+
        ";\n    if (!cl_view_check(loans,&used,v"+index+",v"+n+",input"+index+
        ".length,"+digits[writable:writable+1]+",";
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

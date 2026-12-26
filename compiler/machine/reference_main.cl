// Real values cross all internal calls as signed, ordered binary64
// keys. A generated helper starts with a digit after the shared f_
// prefix, which no checked Codelang function name can start with.
intent RefCOperation(digits:string, code:1..20) -> string {
    uses [];
    requires digits=="0123456789" && code!=16;
    ensures result=="0r"+digits[code/10:code/10+(code+1014)/1024]+digits[code%10:code%10+1];
}
proc refCOperation implements RefCOperation {
    [digits,code] return "0r"+digits[code/10:code/10+(code+1014)/1024]+digits[code%10:code%10+1];
}

// Numeric arguments share a range check. String arguments retain the
// existing UTF-8 boundary. Count every earlier argument once in pos,
// and only the additional cells of earlier arrays in offset.
intent RefCRead(digits:string, pos:0..7, width:0..1024, offset:0..1024, precision:0..2) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    cl_key v"+digits[pos:pos+1]+(width==0 ? ";\n    " :
        "["+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+
        "];\n    for (int j=0; j<"+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"; ++j)\n        ")+
        "if (!cl_number(argv[1+"+digits[pos:pos+1]+"+"+(digits[1:1+offset/1000]+digits[offset/100%10:offset/100%10+(offset+924)/1024]+
        digits[offset/10%10:offset/10%10+(offset+1014)/1024]+digits[offset%10:offset%10+1])+
        (width==0 ? "],&v" : "+j],&v")+digits[pos:pos+1]+(width==0 ? "," : "[j],")+digits[precision:precision+1]+",";
}
proc refCRead implements RefCRead {
    [digits,pos] var index:string=digits[pos:pos+1];
    [widthText,digits,width] var amount:string=widthText(digits,width);
    [index,width,amount,widthText,digits,offset,precision,pos] return "    cl_key v"+index+(width==0 ? ";\n    " :
        "["+amount+"];\n    for (int j=0; j<"+amount+"; ++j)\n        ")+
        "if (!cl_number(argv[1+"+digits[pos:pos+1]+"+"+widthText(digits,offset)+(width==0 ? "],&v" : "+j],&v")+
        index+(width==0 ? "," : "[j],")+digits[precision:precision+1]+",";
}

intent RefCCall(name:string, fields:string, args:0..8, asText:0..1, floating:0..1) -> string {
    uses [];
    requires #name>0 && #name<=63 && fields=="v0,v1,v2,v3,v4,v5,v6,v7" && asText+floating<=1;
    ensures result==(asText==1 ? "    struct cl_string" : "    cl_key")+" result=f_"+name+
        "("+fields[0:args==0 ? 0 : args*3-1]+");\n    if ("+
        (asText==1 ? "fputs(result.data,stdout)==EOF" : floating==1 ? "cl_write_real(result)" :
        "printf(\"%lld\",result)<0")+") return 2;\n";
}
proc refCCall implements RefCCall {
    [args] var end=args==0 ? 0 : args*3-1;
    [asText,name,fields,end,floating] return (asText==1 ? "    struct cl_string" : "    cl_key")+
        " result=f_"+name+"("+fields[0:end]+");\n    if ("+
        (asText==1 ? "fputs(result.data,stdout)==EOF" : floating==1 ? "cl_write_real(result)" :
        "printf(\"%lld\",result)<0")+") return 2;\n";
}

intent RefCWrite(digits:string, pos:0..7, width:1..1024, floating:0..1) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    for (int j=0; j<"+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+
        "; ++j) if ("+(floating==1 ? "putchar(' ')==EOF || cl_write_real(v" : "printf(\" %lld\",v")+
        digits[pos:pos+1]+(floating==1 ? "[j])) return 2;\n" : "[j])<0) return 2;\n");
}
proc refCWrite implements RefCWrite {
    [widthText,digits,width,floating,pos] return "    for (int j=0; j<"+widthText(digits,width)+
        "; ++j) if ("+(floating==1 ? "putchar(' ')==EOF || cl_write_real(v" : "printf(\" %lld\",v")+
        digits[pos:pos+1]+(floating==1 ? "[j])) return 2;\n" : "[j])<0) return 2;\n");
}

// Requested flags in OptionMode order. Strict uses the nonzero spelling
// of --strict. The three paired options keep the original path handles.
buffer cliFlags[4];
unverified proc main() uses [installNames,builtinNames,nargs,warn,arg,optionMode,len,cliFlags,commandMode,diagnostics,loadProgram,enforce,showEffects,contracts,reportProcs,put,contextMode,context,nf,localGraph,fnIndex,issue,emitModule,refCReal,runPure,eTop,op,realOperator,realCast,target,val,refCOperation,realText,strings,emitJoin,ownedText,emitSpan,pureCount,emitUnit,schedule,spec,arity,parameterRow,num,entryOffset,extent,paramUnit,textInput,refCRead,realVar,showNumber,lower,upper,pre,showExpr,refCCall,fnName,outUnit,realOutLow,updateCount,refCWrite] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [warn] warn("clref check|diagnose|contracts|effects|graph|source FILE\nclref preview-contracts|preview-effects FILE\nclref context FILE SYMBOL|--locals\nclref context FILE FUNCTION VARIABLE|--locals\nclref context FILE [FUNCTION [VARIABLE]] --links\nclref run FILE FUNCTION [ARGS]\nclref emit-c|emit-module|emit-header|emit-parallel FILE ENTRY\nOptional suffix: [--strict] [--require-contracts FILE] [--require-effects FILE] [--incremental PATH.clcache]\n");
        [] return 2;
    }
    [arg] var command = arg(1);
    [command] var preview = command=="preview-contracts" || command=="preview-effects";
    [] var option = 1;
    [option,argc] while (option>0 && argc>3) {
        [arg,argc] var last = arg(argc-1);
        // A path or run argument can exceed the string bound. Such a word
        // cannot be a flag. Keep its original value for positional use.
        [arg,argc] var flag = arg(argc-2);
        [optionMode,argc,len,flag,command,last,cliFlags,preview] option =
            optionMode(argc,len(flag)>4096 ? "" : flag,command=="run" && last=="--",last=="--strict",
                last,preview,cliFlags);
        [option] if (option==-2) { [] return 2; }
        [option] if (option>0) { [cliFlags,option,last] cliFlags[option-1] = last; }
        [argc,option] argc = argc-(option>1)-(option!=0);
    }
    [cliFlags] if (cliFlags[1]) {
        [warn] warn("cache unavailable, full compilation\n");
    }
    [command,arg,argc] var links = command=="context" && argc>3 && arg(argc-1)=="--links";
    [argc,links] argc = argc-links;
    // Keep the original length check for a three-word report request.
    [commandMode,argc,len,command,links] var mode = commandMode(argc!=3 && len(command)>4096 ? "" : command,argc,links);
    [mode] if (mode<0) { [] return 2; }
    [diagnostics,mode] diagnostics[0] = mode==5;
    [loadProgram,arg] loadProgram(arg(2));
    [enforce,cliFlags,preview] enforce(cliFlags[0]!=0,cliFlags[2],cliFlags[3],preview);
    [preview] if (preview) { [warn] warn("candidate only: project baselines not compared\n"); }
    [] var status = 0;
    [diagnostics] if (diagnostics[0]) { [showEffects] status = showEffects(-1); }
    else {
        [mode] if (mode<5) {
            [mode] if (mode==4) { [contracts] contracts(); }
            else { [reportProcs,mode] reportProcs(mode); }
            [mode] if (mode>=3) { [put] status = put("\n"); }
        } else {
            [arg] var ownerId = arg(3);
            // The original argv[3] also exists for a batch --links query.
            // Mode 3 here means an executable entry, outside the context cases.
            [mode,contextMode,argc,links,arg,ownerId] var query = mode==6 ?
                contextMode(argc,links,ownerId,argc==5 ? arg(4) : 0,"--locals","--links") : 3;
            [query] if (query<0) { [] return 2; }
            [query] if (!query) { [context,ownerId] status = context(ownerId); }
            else {
                [query] if (query==2) {
                    [put,links] put(links ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[");
                    [] var i = 1;
                    [i,nf] while (i<=nf[0]) {
                        [i] if (i>1) { [put] put(","); }
                        [localGraph,i,links] localGraph(i,"--locals",links);
                        [i] i = i+1;
                    }
                    [put] status = put("]}\n");
                } else {
                    [fnIndex,ownerId] var f = fnIndex[ownerId];
                    [f] if (!f) { [issue,mode,ownerId] issue(1,mode==6 ? "unknown-symbol" : "unknown-entry",ownerId); }
                    [mode] if (mode==6) {
                        [localGraph,f,argc,arg,links] localGraph(f,argc==5 ? arg(4) : "--locals",links);
                        [put] status = put("\n");
                    } else {
                        [mode,emitModule,f,refCReal,runPure,argc] status = mode==7 ? runPure(f,argc) :
                            refCReal[0] ? 0 : emitModule(f,mode-9);
                    }
                }
            }
        }
    }
    [refCReal] if (!refCReal[0]) { [status] return status; }

    // Baselines have been compared against the original checked graph.
    // This command emits one translation unit. Reuse the argument edges,
    // slots and signed integer printer, including precondition operands.
    [eTop] var e=eTop[0];
    [e] while (e) {
        [op,e] var kind=op[e];
        [realOperator,realCast,kind] var code=realOperator(kind,1)+realCast(kind);
        [code] if (code) {
            [op,e] op[e]="call";
            [target,e] target[e]=0;
            [val,e,refCOperation,code] val[e]=refCOperation("0123456789",code);
        }
        [kind] if (kind=="num") { [realText,e] realText[e]=0; }
        [e] e=e-1;
    }
    // A real literal has already been rounded by the source reader.
    // Never parse its spelling again in the C compiler.
    // The C implementation below is a trust boundary. Keep every
    // arithmetic step separate and canonicalize both zeros on encoding.
    [put] put("#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n#include <stdint.h>\n#include <string.h>\n#include <float.h>\n#include <math.h>\n#if defined(__FAST_MATH__) || FLT_EVAL_METHOD != 0 || FLT_RADIX != 2 || DBL_MANT_DIG != 53 || FLT_MANT_DIG != 24 || DBL_MAX_EXP != 1024 || FLT_MAX_EXP != 128\n");
    [put] put("#error Codelang requires binary32 and binary64 with round-to-nearest\n#endif\n_Static_assert(sizeof(double)==8 && sizeof(float)==4 && sizeof(long long)==8, \"unsupported numeric layout\");\n\ntypedef long long cl_key;\n");
    [put] put("static inline double cl_value(cl_key key) {\n    uint64_t bits = key<0 ? (uint64_t)(-key) | (UINT64_C(1)<<63) : (uint64_t)key;\n    double x;\n    memcpy(&x,&bits,8);\n    return x;\n}\n");
    [put] put("static inline cl_key cl_encode(double x) {\n    volatile double rounded = x;\n    double y = rounded;\n    uint64_t bits;\n    memcpy(&bits,&y,8);\n    cl_key mag = (cl_key)(bits & INT64_MAX);\n    if (mag >= INT64_C(9218868437227405312)) exit(2);\n");
    [put] put("    return bits>>63 ? -mag : mag;\n}\n");
    [put] put("static inline cl_key cl_single(double x) {\n    if (!(x<0x1.ffffffp127 && x> -0x1.ffffffp127)) exit(2);\n    if (x > FLT_MAX) return cl_encode(FLT_MAX);\n    if (x < -FLT_MAX) return cl_encode(-FLT_MAX);\n    volatile float y = (float)x;\n    return cl_encode(y);\n}\n");
    [put] put("static inline cl_key f_0r1(cl_key x, cl_key y) { return cl_encode(cl_value(x)+cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r2(cl_key x, cl_key y) { return cl_encode(cl_value(x)-cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r3(cl_key x, cl_key y) { return cl_encode(cl_value(x)*cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r4(cl_key x, cl_key y) { return cl_encode(cl_value(x)/cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r5(cl_key x) { return -x; }\n");
    [put] put("static inline cl_key f_0r6(cl_key x) { return cl_encode((double)x); }\n");
    [put] put("static inline cl_key f_0r7(cl_key x) {\n    double y = cl_value(x);\n    if (y >= 0x1p63 || y < -0x1p63) exit(2);\n    return (cl_key)y;\n}\n");
    [put] put("static inline cl_key f_0r8(cl_key x) { return cl_single(cl_value(x)); }\n");
    [put] put("static inline cl_key f_0r9(cl_key x) { volatile float y = (float)x; return cl_encode(y); }\n");
    [put] put("static inline cl_key f_0r10(cl_key x) { return x; }\n");
    [put] put("static inline cl_key f_0r11(cl_key x, cl_key y) { return cl_single(cl_value(x)+cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r12(cl_key x, cl_key y) { return cl_single(cl_value(x)-cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r13(cl_key x, cl_key y) { return cl_single(cl_value(x)*cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r14(cl_key x, cl_key y) { return cl_single(cl_value(x)/cl_value(y)); }\n");
    [put] put("static inline cl_key f_0r15(cl_key x) { return -x; }\n");
    [put] put("static inline cl_key f_0r17(cl_key x) { return cl_encode(sqrt(cl_value(x))); }\n");
    [put] put("static inline cl_key f_0r18(cl_key x) { return cl_single(sqrt(cl_value(x))); }\n");
    [put] put("static inline cl_key f_0r19(cl_key x) {\n    float y = (float)cl_value(x);\n    uint32_t bits;\n    memcpy(&bits,&y,4);\n    return bits;\n}\n");
    [put] put("static inline cl_key f_0r20(cl_key x) {\n    uint32_t bits = (uint32_t)x;\n    float y;\n    memcpy(&y,&bits,4);\n    return cl_encode(y);\n}\n");
    // Enforce the source decimal grammar before calling strtod.
    [put] put("static int cl_read_real(const char *arg, int single, cl_key *out) {\n    const unsigned char *p=(const unsigned char *)arg;\n    while (*p==' ' || (*p>=9 && *p<=13)) ++p;\n    if (*p=='-' || *p=='+') ++p;\n");
    [put] put("    int significant=0;\n    for (int pass=0; pass<2; ++pass) {\n        if (*p<'0' || *p>'9') return 0;\n        do {\n            if (significant>=18) { if (*p!='0') return 0; }\n            else if (significant || *p!='0') ++significant;\n");
    [put] put("            ++p;\n        } while (*p>='0' && *p<='9');\n        if (pass || *p!='.') break;\n        ++p;\n    }\n    if (*p=='e' || *p=='E') {\n        ++p;\n        if (*p=='-' || *p=='+') ++p;\n        if (*p<'0' || *p>'9') return 0;\n");
    [put] put("        do { ++p; } while (*p>='0' && *p<='9');\n    }\n    if (*p) return 0;\n    char *end;\n    double x=strtod(arg,&end);\n    if (*end || !isfinite(x) || (x==0 && significant)) return 0;\n    *out=single ? cl_single(x) : cl_encode(x);\n");
    [put] put("    return 1;\n}\n");
    [put] put("static int cl_number(const char *text, cl_key *out, int type, cl_key low, cl_key high) {\n    if (type) {\n        if (!cl_read_real(text,type==2,out)) return 0;\n    } else {\n        char *end;\n");
    [put] put("        errno=0;\n        *out=strtoll(text,&end,10);\n        if (errno || end==text || *end) return 0;\n    }\n    return *out>=low && *out<=high;\n}\n");
    // Match refWrite's two integer endpoints and lower middle selection.
    [put] put("/* Midpoints in units of 2^(biased exponent - 1077). Keep the first\n   17 decimal digits and whether the discarded tail is nonzero. */\n");
    [put] put("static cl_key cl_edge(cl_key mag, int right, int *order) {\n    int biased=(int)(mag>>52);\n    cl_key hidden=INT64_C(1)<<52;\n    cl_key m=mag%hidden+(biased ? hidden : 0);\n    cl_key n=4*m+(right ? 2 : biased>1 && m==hidden ? -1 : -2);\n");
    [put] put("    int power=(biased ? biased : 1)-1077;\n    int scale=power<0 ? power : 0;\n    cl_key a[86]={n%1000000000,n/1000000000};\n    int used=1+(a[1]!=0);\n    while (power) {\n        int factor;\n        if (power>=29) { factor=536870912; power-=29; }\n");
    [put] put("        else if (power<=-12) { factor=244140625; power+=12; }\n        else if (power>0) { factor=2; --power; }\n        else { factor=5; ++power; }\n        cl_key carry=0;\n        for (int j=0; j<used; ++j) {\n");
    [put] put("            cl_key t=a[j]*factor+carry;\n            a[j]=t%1000000000;\n            carry=t/1000000000;\n        }\n        if (carry) {\n            if (used==86) exit(2);\n            a[used++]=carry;\n");
    [put] put("        }\n    }\n    char digits[780];\n    int len=snprintf(digits,sizeof digits,\"%lld\",a[--used]);\n    if (len<1 || len>9) exit(2);\n    while (used) {\n        if (snprintf(digits+len,sizeof digits-(size_t)len,\"%09lld\",a[--used])!=9) exit(2);\n");
    [put] put("        len+=9;\n    }\n    *order=len-1+scale;\n    cl_key head=0;\n    int tail=0;\n    for (int i=0;i<17;++i) head=10*head+(i<len ? digits[i]-'0' : 0);\n    for (int i=17;i<len;++i) tail |= digits[i]!='0';\n");
    [put] put("    return right ? head-(!tail && (mag&1)) : head+(tail || (mag&1));\n}\n");
    [put] put("static int cl_write_real(cl_key key) {\n    if (!key) return fputs(\"0.0\",stdout)==EOF;\n    if (key<0) {\n        if (putchar('-')==EOF) return 1;\n        key=-key;\n    }\n    int low_order, order;\n");
    [put] put("    cl_key low=cl_edge(key,0,&low_order);\n    cl_key high=cl_edge(key,1,&order);\n    if (high<INT64_C(10000000000000000)) {\n        high=INT64_C(99999999999999999);\n        --order;\n    } else if (low_order<order) low=INT64_C(10000000000000000);\n");
    [put] put("    while ((low+9)/10<=high/10) {\n        low=(low+9)/10;\n        high/=10;\n    }\n    char digits[20];\n    int len=snprintf(digits,sizeof digits,\"%lld\",(low+high)/2);\n    if (len<1 || len>17) exit(2);\n");
    [put] put("    int scientific=order < -5 || order>15, point=scientific ? 1 : order+1;\n    if (point<=0) {\n        if (fputs(\"0.\",stdout)==EOF) return 1;\n        for (int i=point;i<0;++i) if (putchar('0')==EOF) return 1;\n");
    [put] put("    }\n    for (int i=0;i<len;++i) {\n        if (i==point && i && putchar('.')==EOF) return 1;\n        if (putchar(digits[i])==EOF) return 1;\n    }\n    if (point>=len) {\n        for (int i=len;i<point;++i) if (putchar('0')==EOF) return 1;\n");
    [put] put("        if (fputs(\".0\",stdout)==EOF) return 1;\n    }\n    return scientific && printf(\"e%d\",order)<0;\n}\n");
    [strings] if (strings[0]) {
        [put] put("#include <string.h>\n#define cl_text_different strcmp\n#define cl_text_length strlen\n#ifdef _WIN32\n#define WIN32_LEAN_AND_MEAN\n#include <windows.h>\n#include <shellapi.h>\n#ifdef _MSC_VER\n#pragma comment(lib,\"shell32.lib\")\n#endif\nstatic inline const char *cl_text_arg(int n, int i, char *out) {\n    int count = 0;\n    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);\n    if (!args) return NULL;\n    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, args[i], -1, out, 4097, NULL, NULL);\n    LocalFree(args);\n    return ok ? out : NULL;\n}\n#endif\n");
    }
    [put,emitJoin,ownedText] put(emitJoin(ownedText[0],0));
    [put,emitSpan,strings] put(emitSpan(strings[2]));
    [] var seq=0;
    [seq,pureCount] while (seq<pureCount[0]) {
        [emitUnit,schedule,seq] emitUnit(schedule[seq]);
        [seq] seq=seq+1;
    }
    [fnIndex,arg] var entryId=fnIndex[arg(3)];
    [spec,entryId] var s=spec[entryId];
    [arity,entryId] var args=arity[entryId];
    [put] put("int main(int argc,char **argv) {\n    if (argc!=");
    [parameterRow,num,entryOffset,args,extent,s] num(entryOffset(1,args,extent[parameterRow(s*8),8]));
    [put] put(" || FLT_ROUNDS!=1) return 2;\n    (void)argv;\n");
    [] var j=0;
    [j,args] while (j<args) {
        [s,j] var p=s*8+j;
        [parameterRow,p] var cell=parameterRow(p);
        [entryOffset,j,extent,parameterRow,s] var offset=entryOffset(1,j,extent[parameterRow(s*8),8]);
        [paramUnit,p] if (paramUnit[p]=="$string") {
            [put,textInput,j] stream put(textInput("0123456789",j,1));
            [num,offset] num(offset);
            [put,textInput,j] stream put(textInput("0123456789",j,4));
            [num,offset] num(offset);
            [put,textInput,j] stream put(textInput("0123456789",j,5));
        } else {
            [put,refCRead,j,extent,cell,offset,realVar] stream put(
                refCRead("0123456789",j,extent[cell],offset-1-j,realVar[cell]));
            [put,showNumber,lower,p] stream put(showNumber(lower[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put] put(",");
            [put,showNumber,upper,p] stream put(showNumber(upper[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put] put(")) return 2;\n");
        }
        [j] j=j+1;
    }
    [pre,s] if (pre[s]) {
        [put] put("    if (!(");
        [showExpr,pre,s] showExpr(pre[s],2);
        [put] put(")) return 2;\n");
    }
    [put,refCCall,fnName,entryId,args,outUnit,s,realOutLow] stream put(
        refCCall(fnName[entryId],"v0,v1,v2,v3,v4,v5,v6,v7",args,outUnit[s]=="$string",realOutLow[s]!=0));
    [] j=0;
    [j,args] while (j<args) {
        [s,j] var p=s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [parameterRow,p] var cell=parameterRow(p);
            [put,refCWrite,j,extent,cell,realVar] stream put(refCWrite("0123456789",j,extent[cell],realVar[cell]!=0));
        }
        [j] j=j+1;
    }
    [put] return put("    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n");
}

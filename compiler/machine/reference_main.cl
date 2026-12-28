// Native reference build. One checked input shares the AMD64 parser,
// proof schedule and lane expansion. The interpreter visits the entry
// and its callees. Only reachable definitions must be representable in C.

intent BackendScope(mode:0..11) -> 0..3 {
    uses [];
    ensures result==(mode==7 ? 1 : mode==8 ? 3 : mode>=9 ? 2 : 0);
}
fn backendScope implements BackendScope {
    return [mode] = mode<7 ? 0 : mode==7 ? 1 : mode==8 ? 3 : 2;
}

// summarize marks the entry closure and fills a zero-based queue.
// Consume the mark and queue cell before the common printer walks again.
// The pointer printer handles owned storage and borrowed windows.
intent BackendRoute(scope:2..3, mark[1]:0..1, queued[1]:0..1024,
        storage:0..1, guarded:0..2, floating:0..1, realUnit[1]:0..1, printer[1]:-1..2) -> 0..3 {
    uses [];
    updates mark[0]=0;
    updates queued[0]=0;
    updates printer[0]=mark[0]==0 ? -1 : storage==0 ? 0 : guarded==2 ? 2 : 1;
    updates realUnit[0]=mark[0]==1 && floating==1 ? 1 : realUnit[0];
    ensures result==(mark[0]==1 ? scope : 0);
}
proc backendRoute implements BackendRoute {
    [mark] var selected = mark[0];
    [mark] mark[0]=0;
    [queued] queued[0]=0;
    [printer,selected,storage,guarded] printer[0]=selected==0 ? -1 : storage>0 ? (guarded==2 ? 2 : 1) : 0;
    [realUnit,selected,floating] realUnit[0]=
        selected==1 && floating==1 ? 1 : realUnit[0];
    [scope,selected] return selected==0 ? 0 : scope;
}

// After HeapExtent, the cell holds the proved capacity. Preserve a
// guarded reservation across the whole body. 0 none, 1 heap, 2 guarded.
intent RefStorage<i64>(prior:0..2,maxCells:0..1048576,layout:-9223372036854775808..9223372036854775807) -> 0..2 {
    uses [];
    ensures result==(maxCells==0 ? prior : prior==2 || layout%2!=0 ? 2 : 1)
        && result>=prior;
}
fn refStorage implements RefStorage {
    return [prior,maxCells,layout] = maxCells==0 ? prior : prior==2 || layout%2!=0 ? 2 : 1;
}

// 0 fixed, 1 direct integer loans, 2 conversion or owned storage.
// Only the selected entry can request storage for a public boundary.
intent RefViewKind(prior:0..2, loan:0..65535, real:0..2, owned:0..11271) -> 0..2 {
    uses [];
    ensures result==(owned!=0 || prior==2 || loan!=0 && real!=0 ? 2 :
        loan!=0 || prior==1 ? 1 : 0);
}
fn refViewKind implements RefViewKind {
    return [owned,loan,real,prior] = owned!=0 || loan!=0 && real>0 ? 2 :
        prior>0 ? prior : loan==0 ? 0 : 1;
}

// Library calls borrow host storage. A hosted command instead
// creates private views from argv, using the numeric entry printer.
// Only libraries require a checked closure without file-wide --strict.
intent BackendUse(scope:0..3, atEntry:0..1, dynamic:0..2, skipped:0..1,
        heap:0..2, flags[3]:0..3) -> string {
    uses [];
    updates flags[0]=scope>=2 && (heap>0 || scope==2 && atEntry==1 && dynamic==2) ? scope : flags[0];
    updates flags[1]=scope>=2 && heap==2 ? 1 : flags[1];
    updates flags[2]=scope==2 && atEntry==1 ? dynamic :
        scope==3 && atEntry==1 && dynamic!=0 ? 3 : flags[2];
    ensures result==(scope==2 && skipped==1 ? "unverified-forbidden" : "");
}
proc backendUse implements BackendUse {
    [scope,atEntry] var exporting=scope==2 && atEntry==1 ? 1 : 0;
    [flags,scope,heap,exporting,dynamic] flags[0]=scope>1 && heap>0 || exporting==1 && dynamic==2 ? scope : flags[0];
    [flags,scope,heap] flags[1]=scope>1 && heap==2 ? 1 : flags[1];
    [flags,exporting,dynamic,scope,atEntry] flags[2]=exporting==1 ? dynamic :
        scope==3 && atEntry==1 && dynamic>0 ? 3 : flags[2];
    [scope,skipped] return skipped==1 && scope==2 ? "unverified-forbidden" : "";
}

// The shared parallel printer schedules dataflow nodes only. An entry
// that owns storage must use the lifetime walk, as must its callees.
intent RefCExport(mode:8..11, printer:0..2) -> -1..2 {
    uses [];
    ensures result==(mode==11 && printer!=0 ? 0 : mode-9);
}
fn refCExport implements RefCExport {
    return [mode,printer] = printer>0 && mode==11 ? 0 : mode-9;
}

// Real values cross all internal calls as signed, ordered binary64
// keys. A generated helper starts with a digit after the shared f_
// prefix, which no checked Codelang function name can start with.
intent RefCOperation(digits:string, code:1..20) -> string {
    uses [];
    requires digits=="0123456789" && code!=16;
    ensures result=="0r"+digits[code/10:code/10+(code+1014)/1024]+digits[code%10:code%10+1] &&
        #result>=3 && #result<=4;
}
proc refCOperation implements RefCOperation {
    [digits,code] return "0r"+digits[code/10:code/10+(code+1014)/1024]+digits[code%10:code%10+1];
}

// A command consumes flattened parameters from left to right. The same
// cursor handles scalars, strings, fixed arrays and empty loans.
intent RefCRead(digits:string, pos:0..7, width:0..1024, precision:0..2, module:0..1) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    cl_key v"+digits[pos:pos+1]+(width==0 ? ";\n    " :
        "["+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+
        "];\n    for (int j=0; j<"+(digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1])+"; ++j)\n        ")+
        (module==0 ? "if (at>=argc || !cl_number(argv[at++],&v"+digits[pos:pos+1]+(width==0 ? "," : "[j],")+digits[precision:precision+1]+"," :
        "if (!cl_accept(&v"+digits[pos:pos+1]+(width==0 ? "," : "[j],")+
        (precision==0 ? "" : "cl_encode(")+"input"+digits[pos:pos+1]+(width==0 ? "" : ".data[j]")+
        (precision==0 ? "," : "),"));
}
proc refCRead implements RefCRead {
    [digits,pos] var index:string=digits[pos:pos+1];
    [widthText,digits,width] var amount:string=widthText(digits,width);
    [width] var suffix:string=width==0 ? "," : "[j],";
    [module,index,suffix,digits,precision,width] var inputCode:string=module==0 ?
        "if (at>=argc || !cl_number(argv[at++],&v"+index+suffix+digits[precision:precision+1]+"," :
        "if (!cl_accept(&v"+index+suffix+(precision==0 ? "" : "cl_encode(")+
        "input"+index+(width==0 ? "" : ".data[j]")+(precision==0 ? "," : "),");
    [index,width,amount,inputCode] return "    cl_key v"+index+(width==0 ? ";\n    " :
        "["+amount+"];\n    for (int j=0; j<"+amount+"; ++j)\n        ")+inputCode;
}

intent RefCText(digits:string, pos:0..7) -> string {
    uses [];
    requires digits=="0123456789";
    ensures result=="    if (at>=argc) return 2;\n#ifdef _WIN32\n    char utf8"+digits[pos:pos+1]+
        "[4097];\n    const char *v"+digits[pos:pos+1]+"=cl_text_arg(argc,at++,utf8"+digits[pos:pos+1]+
        ");\n#else\n    const char *v"+digits[pos:pos+1]+"=argv[at++];\n#endif\n    if (!v"+digits[pos:pos+1]+
        " || strlen(v"+digits[pos:pos+1]+")>4096) return 2;\n";
}
proc refCText implements RefCText {
    [digits,pos] var id:string=digits[pos:pos+1];
    [id] return "    if (at>=argc) return 2;\n#ifdef _WIN32\n    char utf8"+id+
        "[4097];\n    const char *v"+id+"=cl_text_arg(argc,at++,utf8"+id+
        ");\n#else\n    const char *v"+id+"=argv[at++];\n#endif\n    if (!v"+id+
        " || strlen(v"+id+")>4096) return 2;\n";
}

// Each command view has a private zeroed buffer. Even an empty slice
// needs a valid address. A named output never consumes argv elements.
intent RefCView(digits:string, pos:1..7, sizeArg:0..6, precision:0..2, owned:0..1) -> string {
    uses [];
    requires digits=="0123456789" && sizeArg<pos;
    ensures result=="    if (v"+digits[sizeArg:sizeArg+1]+"<0 || v"+digits[sizeArg:sizeArg+1]+">1048576"+
        (owned==1 ? "" : " || v"+digits[sizeArg:sizeArg+1]+">argc-at")+") return 2;\n    cl_key *v"+
        digits[pos:pos+1]+"=views["+digits[pos:pos+1]+"]=calloc((size_t)(v"+digits[sizeArg:sizeArg+1]+
        " ? v"+digits[sizeArg:sizeArg+1]+" : 1),sizeof(cl_key));\n    if (!v"+digits[pos:pos+1]+") return 2;\n"+
        (owned==1 ? "" : "    for (cl_key j=0; j<v"+digits[sizeArg:sizeArg+1]+
        "; ++j)\n        if (!cl_number(argv[at++],&v"+digits[pos:pos+1]+"[j],"+digits[precision:precision+1]+",");
}
proc refCView implements RefCView {
    [digits,pos] var id:string=digits[pos:pos+1];
    [digits,sizeArg] var n:string=digits[sizeArg:sizeArg+1];
    [n,owned,id] var declaration:string="    if (v"+n+"<0 || v"+n+">1048576"+
        (owned==0 ? " || v"+n+">argc-at" : "")+") return 2;\n    cl_key *v"+
        id+"=views["+id+"]=calloc((size_t)(v"+n+" ? v"+n+" : 1),sizeof(cl_key));\n    if (!v"+id+") return 2;\n";
    [owned] if (owned==1) { [declaration] return declaration; }
    [declaration,n,id,digits,precision] return declaration+("    for (cl_key j=0; j<v"+n+
        "; ++j)\n        if (!cl_number(argv[at++],&v"+id+"[j],"+digits[precision:precision+1]+",");
}

// The outer main owns all argument storage. Returning early from
// cl_command on decode, precondition or output failure always drops it.
intent RefCCommand(views:0..1) -> string {
    uses [];
    ensures result==(views==0 ? "int main(int argc,char **argv)" :
        "static int cl_command(int,char **,cl_key **);\nint main(int argc,char **argv) {\n    cl_key *views[8]={0};\n    int status=cl_command(argc,argv,views);\n    for (int i=7; i>=0; --i) if (views[i]) free(views[i]);\n    return status;\n}\nstatic int cl_command(int argc,char **argv,cl_key **views)")+
        " {\n#ifdef _WIN32\n    if (_setmode(_fileno(stdout),_O_BINARY)<0) return 2;\n#endif\n    if (FLT_ROUNDS!=1) return 2;\n    int at=1;\n    (void)argv;\n";
}
proc refCCommand implements RefCCommand {
    [views] var head:string=views==1 ?
        "static int cl_command(int,char **,cl_key **);\nint main(int argc,char **argv) {\n    cl_key *views[8]={0};\n    int status=cl_command(argc,argv,views);\n    for (int i=7; i>=0; --i) if (views[i]) free(views[i]);\n    return status;\n}\nstatic int cl_command(int argc,char **argv,cl_key **views)" :
        "int main(int argc,char **argv)";
    [head] return head+" {\n#ifdef _WIN32\n    if (_setmode(_fileno(stdout),_O_BINARY)<0) return 2;\n#endif\n    if (FLT_ROUNDS!=1) return 2;\n    int at=1;\n    (void)argv;\n";
}

// A library stores its result in r.value. A command prints it immediately.
intent RefCCall(name:string, fields:string, args:0..8, kind:0..3, module:0..1) -> string {
    uses [];
    requires #name>0 && #name<=63 && fields=="v0,v1,v2,v3,v4,v5,v6,v7";
    ensures result==(module==1 ? "    r.value = "+(kind==1 || kind==2 ? "cl_value(" : "")+"f_"+name+
        "("+fields[0:args==0 ? 0 : args*3-1]+(kind==1 || kind==2 ? "));\n" : ");\n") :
        (kind==3 ? "    struct cl_string" : "    cl_key")+" result=f_"+name+
        "("+fields[0:args==0 ? 0 : args*3-1]+");\n    if ("+
        (kind==3 ? "fputs(result.data,stdout)==EOF" : kind==0 ? "printf(\"%lld\",result)<0" :
        "cl_write_real(result)")+") return 2;\n");
}
proc refCCall implements RefCCall {
    [args] var end=args==0 ? 0 : args*3-1;
    [module] if (module==1) {
        [kind] var floating=kind==1 || kind==2 ? 1 : 0;
        [floating,name,fields,end] return "    r.value = "+(floating==1 ? "cl_value(" : "")+
            "f_"+name+"("+fields[0:end]+(floating==1 ? "));\n" : ");\n");
    }
    [kind,name,fields,end] return (kind==3 ? "    struct cl_string" : "    cl_key")+
        " result=f_"+name+"("+fields[0:end]+");\n    if ("+
        (kind==3 ? "fputs(result.data,stdout)==EOF" : kind==0 ? "printf(\"%lld\",result)<0" :
        "cl_write_real(result)")+") return 2;\n";
}

intent RefCWrite(digits:string, pos:0..7, width:1..1024, floating:0..1, lengthArg:0..7) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="    for (int j=0; j<"+(lengthArg==0 ? (digits[1:1+width/1000]+digits[width/100%10:width/100%10+(width+924)/1024]+
        digits[width/10%10:width/10%10+(width+1014)/1024]+digits[width%10:width%10+1]) : "v"+digits[lengthArg-1:lengthArg])+
        "; ++j) if ("+(floating==1 ? "putchar(' ')==EOF || cl_write_real(v" : "printf(\" %lld\",v")+
        digits[pos:pos+1]+(floating==1 ? "[j])) return 2;\n" : "[j])<0) return 2;\n");
}
proc refCWrite implements RefCWrite {
    [lengthArg,widthText,digits,width] var amount:string=lengthArg>0 ? "v"+digits[lengthArg-1:lengthArg] : widthText(digits,width);
    [amount,floating,pos,digits] return "    for (int j=0; j<"+amount+
        "; ++j) if ("+(floating==1 ? "putchar(' ')==EOF || cl_write_real(v" : "printf(\" %lld\",v")+
        digits[pos:pos+1]+(floating==1 ? "[j])) return 2;\n" : "[j])<0) return 2;\n");
}

// Requested flags in OptionMode order. Strict uses the nonzero spelling
// of --strict. The three paired options keep the original path handles.
buffer cliFlags[4];
// Real arithmetic, allocation provider, fallible reservation and public loans.
buffer refFeatures[4];
buffer mFlags[22];
unverified proc main() uses [nargs,warn,arg,optionMode,len,cliFlags,commandMode,diagnostics,loadProgram,backendScope,enforce,showEffects,contracts,reportProcs,put,contextMode,context,nf,localGraph,fnIndex,issue,emitModule,refFeatures,refCImports,refCExport,refCBody,runPure,eTop,op,realOperator,realCast,target,val,refCOperation,realText,strings,emitJoin,ownedText,emitSpan,pureCount,emitUnit,schedule,spec,arity,parameterRow,extent,paramUnit,textInput,refCText,refCCommand,refCView,refCRead,realVar,showNumber,lower,upper,pre,showExpr,refCCall,fnName,outUnit,realOutLow,updateCount,refCWrite,writeCount,realResultKind,capture,finish,refCArithmetic,refABIStart,refABIField,lengthName,lengthSlot,refViewField,refViewRead,heapResult,refViewOpen,refViewWrite,refViewScope,refABIHeader,showC,resultDeclaration,refABIWrite,summarize,stTop,body,heapCells,memOffset,refStorage,refViewKind,realUse,backendRoute,reached,pending,backendUse,exempt,fnLine] {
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
    [backendScope,mode] var scope=backendScope(mode);
    [scope,fnIndex,arg] var entryId = scope ? fnIndex[arg(3)] : 0;
    [scope,entryId] if (scope && !entryId) { [issue,arg] issue(1,"unknown-entry",arg(3)); }
    [scope] if (scope>=2) {
        [nf] var f=nf[0];
        [summarize,entryId] summarize(entryId);
        // The parser allocates each body and its nested blocks contiguously,
        // in definition order. Walk every statement once, including branches.
        [stTop] var point = stTop[0];
        [f] while (f) {
            [spec,f] var s = spec[f];
            [] var heap = 0;
            [point,body,f] while (body[f] && point>=body[f]) {
                [heap,refStorage,heapCells,point,memOffset] heap=refStorage(heap,heapCells[point],memOffset[point]);
                [point] point = point-1;
            }
            [] var dynamic = 0;
            [arity,f] var j = arity[f];
            [j] while (j) {
                [j] j = j-1;
                [parameterRow,s,j] var formal=parameterRow(s*8+j);
                [refViewKind,dynamic,lengthName,formal,realVar,heapResult,s] dynamic =
                    refViewKind(dynamic,lengthName[formal],realVar[formal],heapResult[s]);
            }
            [backendRoute,scope,reached,f,pending,body,heap,dynamic,realUse,realOutLow,s,refFeatures,refCBody] var route =
                backendRoute(scope,reached[f,1],pending[f-1,1],body[f] && (heap || dynamic),
                    heap,realUse[f] || realOutLow[s],refFeatures[0,1],refCBody[f,1]);
            [backendUse,route,entryId,f,dynamic,exempt,heap,refFeatures] var fault =
                backendUse(route,entryId==f,dynamic,exempt[f],heap,refFeatures[1,3]);
            [fault] if (fault) { [issue,fnLine,f,fnName,fault] issue(fnLine[f],fault,fnName[f]); }
            [f] f = f-1;
        }
    }
    [enforce,cliFlags,preview] enforce(cliFlags[0]!=0,cliFlags[2],cliFlags[3],preview);
    [preview] if (preview) { [warn] warn("candidate only: project baselines not compared\n"); }
    [mode] if (mode<5) {
        [mode] if (mode==4) { [contracts] contracts(); }
        else { [reportProcs,mode] reportProcs(mode); }
        [mode,put] return mode>=3 ? put("\n") : 0;
    }
    [mode] if (mode==5) { [showEffects] return showEffects(-1); }
    [mode] if (mode==6) {
        [arg] var ownerId=arg(3);
        [argc,arg] var variableName=argc==5 ? arg(4) : 0;
        [contextMode,argc,links,ownerId,variableName] var query=contextMode(argc,links,ownerId,variableName,"--locals","--links");
        [query] if (query<0) { [] return 2; }
        [query] if (!query) { [context,ownerId] return context(ownerId); }
        [query] if (query==2) {
            [put,links] put(links ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[");
            [] var i=1;
            [i,nf] while (i<=nf[0]) {
                [i] if (i>1) { [put] put(","); }
                [localGraph,i,links] localGraph(i,"--locals",links);
                [i] i=i+1;
            }
            [put] return put("]}\n");
        }
        [fnIndex,ownerId] var f=fnIndex[ownerId];
        [f] if (!f) { [issue,ownerId] issue(1,"unknown-symbol",ownerId); }
        [localGraph,f,argc,variableName,links] localGraph(f,argc==5 ? variableName : "--locals",links);
        [put] return put("\n");
    }
    [mode] if (mode==7) { [runPure,entryId,argc] return runPure(entryId,argc); }
    [put,refCImports,refFeatures] stream put(refCImports(refFeatures[1],
        "#ifndef CL_HEAP_API_V1\n#define CL_HEAP_API_V1\n/* Supply disjoint writable cells or return null. Never return from\n   cl_heap_failure. A failed reserve is handled by the checked caller. */\nlong long *cl_heap_acquire(unsigned long long cells);\nvoid cl_heap_release(long long *data);\n_Noreturn void cl_heap_failure(void);\n#endif\n"));
    [refFeatures] if (!refFeatures[0] && !refFeatures[3]) {
        [emitModule,entryId,refCExport,mode,refCBody] return emitModule(entryId,refCExport(mode,refCBody[entryId]));
    }
    [spec,entryId] var s=spec[entryId];
    [arity,entryId] var args=arity[entryId];
    [mode] var module=mode>=9;
    [writeCount,s] var writes=writeCount[s];
    [heapResult,s] var owned=heapResult[s];
    [refFeatures] var staged=refFeatures[3]==2;
    [outUnit,realResultKind,realOutLow,s] var resultKind=outUnit[s]=="$string" ? 3 : realResultKind(realOutLow[s]);
    [] var signature=0;
    [fnName,entryId] var ident=fnName[entryId];
    [module] if (module) {
        [strings] if (strings[0]) {
            [put] put("#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n");
        }
        // Emit layout, input structs, result fields, then the signature.
        // The two captures are bounded by eight arguments, never the program size.
        [] var phase=0;
        [phase] while (phase<4) {
            [phase] if (phase==0 || phase==3) { [capture] capture(); }
            [put,refABIStart,ident,args,resultKind,phase] stream put(refABIStart(ident,args,resultKind,phase));
            [] var col=0;
            [col,args] while (col<args) {
                [s,col] var key=s*8+col;
                [parameterRow,key] var rowId=parameterRow(key);
                [paramUnit,key,realVar,rowId] var precision=paramUnit[key]=="$string" ? 3 : realVar[rowId];
                [phase,col,owned,key] if (phase==3 && col && key!=owned) { [put] put(", "); }
                [lengthName,rowId] if (lengthName[rowId]) {
                    [put,refViewField,ident,col,lengthSlot,rowId,owned,key,updateCount,phase,precision] stream put(
                        refViewField("0123456789",ident,col,lengthSlot[rowId],key==owned ? 2 : updateCount[key]!=0,phase,precision));
                } else {
                    [put,refABIField,ident,col,precision,extent,rowId,updateCount,key,writes,phase] stream put(
                        refABIField("0123456789",ident,col,precision,extent[rowId],updateCount[key]!=0,writes,phase));
                }
                [col] col=col+1;
            }
            [phase] if (phase==0) {
                [finish] var layout=finish();
                [put,refABIHeader,ident,resultKind,args,layout] stream put(refABIHeader("0123456789",ident,resultKind,args,layout));
            }
            [phase] if (phase==2) { [put] put(" };\n"); }
            [phase] phase=phase+1;
        }
        [put] put(")");
        [finish] signature=finish();
        [put,signature] put(signature);
        [put] put(";\n#endif\n");
        [mode] if (mode==10) { [] return 0; }
    }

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
    [module] if (module) {
        [put] put("#ifndef CL_REF_KEYS\n#define CL_REF_KEYS\n_Static_assert(sizeof(long long)==8 && (unsigned char)-1==255, \"unsupported integer layout\");\ntypedef long long cl_key;\nstatic inline int cl_accept(cl_key *out, cl_key x, cl_key low, cl_key high) {\n    *out=x;\n    return x>=low && x<=high;\n}\n#endif\n");
        // AMD64 hosts use flat, 64-bit addresses. Compare byte ranges,
        // including partial overlaps between different element sizes.
        [refFeatures] if (refFeatures[3]) {
            [put] put("#ifndef CL_REF_LOANS\n#define CL_REF_LOANS\n_Static_assert(sizeof(void*)==8, \"unsupported pointer layout\");\nstruct cl_loan { unsigned long long base,bytes; int writes; };\nstatic inline int cl_in_range(cl_key x, cl_key low, cl_key high) { return low<=x && x<=high; }\nstatic inline int cl_view_check(struct cl_loan *loans, int *used, const void *data,\n        cl_key n, unsigned long long length, unsigned long long width, int writes) {\n    if (n<0 || n>1048576 || (unsigned long long)n!=length || *used>=8) return 0;\n    if (!n) return 1;\n    if (!data || (width!=4 && width!=8)) return 0;\n    const unsigned long long base=(unsigned long long)data, bytes=length*width;\n    if (bytes-1>~base) return 0;\n    for (int i=0; i<*used; ++i) {\n        const struct cl_loan old=loans[i];\n        if (!writes && !old.writes) continue;\n        if (base>=old.base ? base-old.base<old.bytes : old.base-base<bytes) return 0;\n    }\n    loans[(*used)++]=(struct cl_loan){base,bytes,writes};\n    return 1;\n}\n#endif\n");
        }
    }
    [refFeatures,module] if (module && refFeatures[0]) {
        // No standard headers, decimal I/O or process termination in a
        // linked module. The integer root mirrors RealRootDigit/RealRootRound.
        [put] put("#ifndef CL_REF_ARITHMETIC\n#define CL_REF_ARITHMETIC\n#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__) || (defined(__FLT_EVAL_METHOD__) && __FLT_EVAL_METHOD__ != 0)\n#error Codelang requires strict floating-point evaluation\n#endif\n_Static_assert(sizeof(double)==8 && sizeof(float)==4 && sizeof(long long)==8 && sizeof(unsigned)==4 && (unsigned char)-1==255, \"unsupported numeric layout\");\nstatic inline void cl_copy_bits(void *dest, const void *src, int n) {\n    unsigned char *d = dest;\n    const unsigned char *s = src;\n    for (int i=0; i<n; ++i) d[i]=s[i];\n}\nstatic inline double cl_value(cl_key key) {\n    unsigned long long bits = key<0 ? (unsigned long long)(-key) | (1ULL<<63) : (unsigned long long)key;\n    double x;\n    cl_copy_bits(&x,&bits,8);\n    return x;\n}\nstatic inline cl_key cl_encode(double x) {\n    volatile double rounded = x;\n    double y = rounded;\n    unsigned long long bits;\n    cl_copy_bits(&bits,&y,8);\n    cl_key mag = (cl_key)(bits & 0x7fffffffffffffffULL);\n    return bits>>63 ? -mag : mag;\n}\nstatic inline int cl_rounding(void) {\n    volatile double one=1.0, half=0x1p-53, sub=0x1p-1022;\n    volatile float fone=1.0f, fhalf=0x1p-24f, fsub=0x1p-126f;\n    return one+half==1.0 && one+3*half==0x1.0000000000002p0 &&\n        fone+fhalf==1.0f && fone+3*fhalf==0x1.000004p0f &&\n        cl_encode(sub*0.5)==0x8000000000000LL && fsub*0.5f>0.0f;\n}\nstatic inline cl_key cl_single(double x) {\n    if (x > 0x1.fffffep127) x=0x1.fffffep127;\n    if (x < -0x1.fffffep127) x=-0x1.fffffep127;\n    volatile float y=(float)x;\n    return cl_encode(y);\n}\nstatic inline cl_key f_0r7(cl_key x) { return (cl_key)cl_value(x); }\nstatic inline cl_key f_0r17(cl_key x) {\n    if (!x) return 0;\n    const cl_key unit=1LL<<52;\n    int power=(int)(x/unit);\n    cl_key mant=x%unit;\n    if (power) mant+=unit;\n    else {\n        power=1;\n        while (mant<unit) { mant*=2; --power; }\n    }\n    if (power%2==0) mant*=2;\n    cl_key q=0, r=0, w=unit;\n    for (int i=0; i<53; ++i) {\n        r=r*4+(w ? mant/w : 0);\n        if (w) { mant%=w; w/=4; }\n        int take=(r>4*q);\n        if (take) r-=4*q+1;\n        q=q*2+take;\n    }\n    return ((power+1023)/2-1)*unit+q+(r>q);\n}\nstatic inline cl_key f_0r18(cl_key x) { return cl_single(cl_value(f_0r17(x))); }\nstatic inline cl_key f_0r19(cl_key x) {\n    float y=(float)cl_value(x);\n    unsigned bits;\n    cl_copy_bits(&bits,&y,4);\n    return bits;\n}\nstatic inline cl_key f_0r20(cl_key x) {\n    unsigned bits=(unsigned)x;\n    float y;\n    cl_copy_bits(&y,&bits,4);\n    return cl_encode(y);\n}\n");
    }
    [module] if (!module) {
        [put] put("#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n#include <stdint.h>\n#include <string.h>\n#include <float.h>\n#include <math.h>\n#ifdef _WIN32\n#include <io.h>\n#include <fcntl.h>\n#endif\n#if defined(__FAST_MATH__) || FLT_EVAL_METHOD != 0 || FLT_RADIX != 2 || DBL_MANT_DIG != 53 || FLT_MANT_DIG != 24 || DBL_MAX_EXP != 1024 || FLT_MAX_EXP != 128\n#error Codelang requires binary32 and binary64 with round-to-nearest\n#endif\n_Static_assert(sizeof(double)==8 && sizeof(float)==4 && sizeof(long long)==8, \"unsupported numeric layout\");\n\ntypedef long long cl_key;\nstatic inline double cl_value(cl_key key) {\n    uint64_t bits = key<0 ? (uint64_t)(-key) | (UINT64_C(1)<<63) : (uint64_t)key;\n    double x;\n    memcpy(&x,&bits,8);\n    return x;\n}\nstatic inline cl_key cl_encode(double x) {\n    volatile double rounded = x;\n    double y = rounded;\n    uint64_t bits;\n    memcpy(&bits,&y,8);\n    cl_key mag = (cl_key)(bits & INT64_MAX);\n    if (mag >= INT64_C(9218868437227405312)) exit(2);\n    return bits>>63 ? -mag : mag;\n}\nstatic inline cl_key cl_single(double x) {\n    if (!(x<0x1.ffffffp127 && x> -0x1.ffffffp127)) exit(2);\n    if (x > FLT_MAX) return cl_encode(FLT_MAX);\n    if (x < -FLT_MAX) return cl_encode(-FLT_MAX);\n    volatile float y = (float)x;\n    return cl_encode(y);\n}\nstatic inline cl_key f_0r7(cl_key x) {\n    double y = cl_value(x);\n    if (y >= 0x1p63 || y < -0x1p63) exit(2);\n    return (cl_key)y;\n}\nstatic inline cl_key f_0r17(cl_key x) { return cl_encode(sqrt(cl_value(x))); }\nstatic inline cl_key f_0r18(cl_key x) { return cl_single(sqrt(cl_value(x))); }\nstatic inline cl_key f_0r19(cl_key x) {\n    float y = (float)cl_value(x);\n    uint32_t bits;\n    memcpy(&bits,&y,4);\n    return bits;\n}\nstatic inline cl_key f_0r20(cl_key x) {\n    uint32_t bits = (uint32_t)x;\n    float y;\n    memcpy(&y,&bits,4);\n    return cl_encode(y);\n}\n");
    }
    [refFeatures] var opcode=refFeatures[0] ? 1 : 16;
    [opcode] while (opcode<=15) {
        [put,refCArithmetic,opcode] stream put(refCArithmetic("0123456789",opcode));
        [opcode] opcode=opcode+1;
    }
    [module] if (module) {
        [refFeatures] if (refFeatures[0]) { [put] put("#endif\n"); }
        [strings] if (strings[0]) {
            [put] put("#ifndef CL_TEXT_HELPERS\n#define CL_TEXT_HELPERS\nstatic inline int cl_text_different(const char *a, const char *b) {\n    for (int i=0; i<=4096; ++i) {\n        if (a[i]!=b[i]) return (int)(unsigned char)a[i]-(int)(unsigned char)b[i];\n        if (!a[i]) return 0;\n    }\n    return 1;\n}\nstatic inline int cl_text_length(const char *s) {\n    for (int i=0; i<=4096; ++i) if (!s[i]) return i;\n    return -1;\n}\n#endif\n");
        }
    } else {
        // Enforce the source decimal grammar before calling strtod.
        [put] put("static int cl_read_real(const char *arg, int single, cl_key *out) {\n    const unsigned char *p=(const unsigned char *)arg;\n    while (*p==' ' || (*p>=9 && *p<=13)) ++p;\n    if (*p=='-' || *p=='+') ++p;\n    int significant=0;\n    for (int pass=0; pass<2; ++pass) {\n        if (*p<'0' || *p>'9') return 0;\n        do {\n            if (significant>=18) { if (*p!='0') return 0; }\n            else if (significant || *p!='0') ++significant;\n            ++p;\n        } while (*p>='0' && *p<='9');\n        if (pass || *p!='.') break;\n        ++p;\n    }\n    if (*p=='e' || *p=='E') {\n        ++p;\n        if (*p=='-' || *p=='+') ++p;\n        if (*p<'0' || *p>'9') return 0;\n        do { ++p; } while (*p>='0' && *p<='9');\n    }\n    if (*p) return 0;\n    char *end;\n    double x=strtod(arg,&end);\n    if (*end || !isfinite(x) || (x==0 && significant) || (single && !(x<0x1.ffffffp127 && x> -0x1.ffffffp127))) return 0;\n    *out=single ? cl_single(x) : cl_encode(x);\n    return 1;\n}\nstatic int cl_number(const char *text, cl_key *out, int type, cl_key low, cl_key high) {\n    if (type) {\n        if (!cl_read_real(text,type==2,out)) return 0;\n    } else {\n        char *end;\n        errno=0;\n        *out=strtoll(text,&end,10);\n        if (errno || end==text || *end) return 0;\n    }\n    return *out>=low && *out<=high;\n}\n");
        // Match refWrite's two integer endpoints and lower middle selection.
        [put] put("/* Midpoints in units of 2^(biased exponent - 1077). Keep the first\n   17 decimal digits and whether the discarded tail is nonzero. */\nstatic cl_key cl_edge(cl_key mag, int right, int *order) {\n    int biased=(int)(mag>>52);\n    cl_key hidden=INT64_C(1)<<52;\n    cl_key m=mag%hidden+(biased ? hidden : 0);\n    cl_key n=4*m+(right ? 2 : biased>1 && m==hidden ? -1 : -2);\n    int power=(biased ? biased : 1)-1077;\n    int scale=power<0 ? power : 0;\n    cl_key a[86]={n%1000000000,n/1000000000};\n    int used=1+(a[1]!=0);\n    while (power) {\n        int factor;\n        if (power>=29) { factor=536870912; power-=29; }\n        else if (power<=-12) { factor=244140625; power+=12; }\n        else if (power>0) { factor=2; --power; }\n        else { factor=5; ++power; }\n        cl_key carry=0;\n        for (int j=0; j<used; ++j) {\n            cl_key t=a[j]*factor+carry;\n            a[j]=t%1000000000;\n            carry=t/1000000000;\n        }\n        if (carry) {\n            if (used==86) exit(2);\n            a[used++]=carry;\n        }\n    }\n    char digits[780];\n    int len=snprintf(digits,sizeof digits,\"%lld\",a[--used]);\n    if (len<1 || len>9) exit(2);\n    while (used) {\n        if (snprintf(digits+len,sizeof digits-(size_t)len,\"%09lld\",a[--used])!=9) exit(2);\n        len+=9;\n    }\n    *order=len-1+scale;\n    cl_key head=0;\n    int tail=0;\n    for (int i=0;i<17;++i) head=10*head+(i<len ? digits[i]-'0' : 0);\n    for (int i=17;i<len;++i) tail |= digits[i]!='0';\n    return right ? head-(!tail && (mag&1)) : head+(tail || (mag&1));\n}\nstatic int cl_write_real(cl_key key) {\n    if (!key) return fputs(\"0.0\",stdout)==EOF;\n    if (key<0) {\n        if (putchar('-')==EOF) return 1;\n        key=-key;\n    }\n    int low_order, order;\n    cl_key low=cl_edge(key,0,&low_order);\n    cl_key high=cl_edge(key,1,&order);\n    if (high<INT64_C(10000000000000000)) {\n        high=INT64_C(99999999999999999);\n        --order;\n    } else if (low_order<order) low=INT64_C(10000000000000000);\n    while ((low+9)/10<=high/10) {\n        low=(low+9)/10;\n        high/=10;\n    }\n    char digits[20];\n    int len=snprintf(digits,sizeof digits,\"%lld\",(low+high)/2);\n    if (len<1 || len>17) exit(2);\n    int scientific=order < -5 || order>15, point=scientific ? 1 : order+1;\n    if (point<=0) {\n        if (fputs(\"0.\",stdout)==EOF) return 1;\n        for (int i=point;i<0;++i) if (putchar('0')==EOF) return 1;\n    }\n    for (int i=0;i<len;++i) {\n        if (i==point && i && putchar('.')==EOF) return 1;\n        if (putchar(digits[i])==EOF) return 1;\n    }\n    if (point>=len) {\n        for (int i=len;i<point;++i) if (putchar('0')==EOF) return 1;\n        if (fputs(\".0\",stdout)==EOF) return 1;\n    }\n    return scientific && printf(\"e%d\",order)<0;\n}\n");
        [strings] if (strings[0]) {
            [put] put("#include <string.h>\n#define cl_text_different strcmp\n#define cl_text_length strlen\n#ifdef _WIN32\n#define WIN32_LEAN_AND_MEAN\n#include <windows.h>\n#include <shellapi.h>\n#ifdef _MSC_VER\n#pragma comment(lib,\"shell32.lib\")\n#endif\nstatic inline const char *cl_text_arg(int n, int i, char *out) {\n    int count = 0;\n    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);\n    if (!args) return NULL;\n    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, args[i], -1, out, 4097, NULL, NULL);\n    LocalFree(args);\n    return ok ? out : NULL;\n}\n#endif\n");
        }
    }
    [put,emitJoin,ownedText,module] put(emitJoin(ownedText[0],module));
    [put,emitSpan,strings] put(emitSpan(strings[2]));
    [] var seq=0;
    [seq,pureCount] while (seq<pureCount[0]) {
        [mode,schedule,seq,entryId,refCBody,refCExport] if (schedule[seq]==entryId && refCExport(mode,refCBody[entryId])==2) { [showC,entryId] showC(entryId,1); }
        else { [emitUnit,schedule,seq] emitUnit(schedule[seq]); }
        [seq] seq=seq+1;
    }
    [module] if (module) {
        [put,signature] put(signature);
        [refFeatures] if (refFeatures[3]) {
            [put,refViewScope,ident,staged] stream put(refViewScope(ident,0,staged));
        } else {
            [put,resultDeclaration,ident,resultKind,writes] stream put(
                resultDeclaration(ident,resultKind==3,writes,", {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}"));
        }
        [refFeatures] if (refFeatures[0]) { [put] put("    if (!cl_rounding()) return r;\n"); }
    } else {
        [put,refCCommand,refFeatures] stream put(refCCommand(refFeatures[3]==3));
    }
    [] var j=0;
    [j,args,owned] while (j<args-(owned!=0)) {
        [s,j] var p=s*8+j;
        [parameterRow,p] var cell=parameterRow(p);
        [paramUnit,p] if (paramUnit[p]=="$string") {
            [module] if (module) { [put,textInput,j] stream put(textInput("0123456789",j,0)); }
            else { [put,refCText,j] stream put(refCText("0123456789",j)); }
        } else {
            [lengthName,cell] if (lengthName[cell]) {
                [module] if (module) {
                    [put,refViewRead,j,lengthSlot,cell,updateCount,p,realVar] stream put(
                        refViewRead("0123456789",j,lengthSlot[cell],updateCount[p]!=0,realVar[cell]!=0));
                } else {
                    [put,refCView,j,lengthSlot,cell,realVar] stream put(
                        refCView("0123456789",j,lengthSlot[cell],realVar[cell],0));
                }
            } else {
                [put,refCRead,j,extent,cell,realVar,module] stream put(refCRead("0123456789",j,extent[cell],realVar[cell],module));
            }
            [put,showNumber,lower,p] stream put(showNumber(lower[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put] put(",");
            [put,showNumber,upper,p] stream put(showNumber(upper[p],2,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
            [put,module] put(module ? ")) return r;\n" : ")) return 2;\n");
        }
        [j] j=j+1;
    }
    [module] if (!module) {
        [put] put("    if (at!=argc) return 2;\n");
        [owned] if (owned) {
            [put,refCView,owned,lengthSlot,parameterRow] stream put(
                refCView("0123456789",owned%8,lengthSlot[parameterRow(owned)],0,1));
        }
    }
    [module,refFeatures] if (module && refFeatures[3]) {
        [put,refViewScope,ident,staged] stream put(refViewScope(ident,1,staged));
        [] j=0;
        [j,args] while (j<args) {
            [s,j] var p=s*8+j;
            [parameterRow,p] var cell=parameterRow(p);
            [lengthName,cell] if (lengthName[cell]) {
                [put,refViewOpen,j,lengthSlot,cell,p,owned,updateCount,realVar] stream put(
                    refViewOpen("0123456789",j,lengthSlot[cell],p==owned ? 2 : updateCount[p]!=0,realVar[cell]!=0));
            }
            [j] j=j+1;
        }
    }
    [pre,s] if (pre[s]) {
        [put,module] put(module ? "    r.status = 2;\n    if (!(" : "    if (!(");
        [showExpr,pre,s] showExpr(pre[s],2);
        [module] if (module) { [put,refViewScope,ident,staged] stream put(refViewScope(ident,2,staged)); }
        else { [put] put(")) return 2;\n"); }
    }
    [put,refCCall,ident,args,resultKind,module] stream put(
        refCCall(ident,"v0,v1,v2,v3,v4,v5,v6,v7",args,resultKind,module));
    [] j=0;
    [j,args] while (j<args) {
        [s,j] var p=s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [parameterRow,p] var cell=parameterRow(p);
            [module] if (module) {
                [lengthName,cell] if (lengthName[cell]) {
                    [put,refViewWrite,j,lengthSlot,cell,p,owned,realVar] stream put(
                        refViewWrite("0123456789",j,lengthSlot[cell],p==owned,realVar[cell]));
                } else {
                    [put,refABIWrite,j,extent,cell,realVar,writes] stream put(
                        refABIWrite("0123456789",j,extent[cell],realVar[cell]!=0,writes));
                }
            } else {
                [put,refCWrite,j,extent,cell,realVar,lengthName,lengthSlot] stream put(
                    refCWrite("0123456789",j,extent[cell],realVar[cell]!=0,lengthName[cell] ? lengthSlot[cell]+1 : 0));
            }
        }
        [j] j=j+1;
    }
    [module] if (module) { [put,refViewScope,ident,staged] stream put(refViewScope(ident,3,staged)); [] return 0; }
    [put] return put("    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n");
}

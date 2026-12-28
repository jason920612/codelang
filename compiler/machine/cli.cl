// Options are unique. Values 4..7, 10..11, 13, 16..17 and 19 take an argument.
intent MachineOption(key: string) -> 0..21 {
    uses [];
    ensures result == (key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 :
        key=="--events" ? 9 : key=="--module" ? 10 : key=="--require-modules" ? 11 : key=="--separate" ? 12 :
        key=="--require-events" ? 13 : key=="--locals" ? 14 : key=="--links" ? 15 : key=="--require-enums" ? 16 : key=="--require-records" ? 17 :
        key=="--proof-costs" ? 18 : key=="--proof-steps" ? 19 : key=="--symbols" ? 20 : key=="--library" ? 21 : 0);
}
fn mOption implements MachineOption {
    return [key] = key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 :
        key=="--events" ? 9 : key=="--module" ? 10 : key=="--require-modules" ? 11 : key=="--separate" ? 12 :
        key=="--require-events" ? 13 : key=="--locals" ? 14 : key=="--links" ? 15 : key=="--require-enums" ? 16 : key=="--require-records" ? 17 :
        key=="--proof-costs" ? 18 : key=="--proof-steps" ? 19 : key=="--symbols" ? 20 : key=="--library" ? 21 : 0;
}

// A rejected or duplicate option must not consume a following argument.
// Only commands whose output survives body reclamation can use --separate.
// Dispatch by option first. This isolates the command list for flag 12
// from unrelated flags and covers each flag exactly once.
intent MachineOptionUse(flagId:0..21, present:0..1, command:string) -> 0..2 {
    uses [];
    ensures result==(present==1 || flagId==0 ? 0 :
        flagId==12 ? (command=="build" || command=="check" || command=="diagnose" ||
            command=="contracts" || command=="effects" || command=="modules" ||
            command=="events" || command=="enums" || command=="preview-enums" || command=="records" ||
            command=="preview-contracts" || command=="preview-effects" || command=="preview-modules" ? 1 : 0) :
        flagId==8 ? (command=="build" || command=="check" ? 1 : 0) :
        flagId>=14 && flagId<=15 ? (command=="context" ? 1 : 0) :
        flagId>=18 && flagId<=19 ? (command=="build" || command=="check" || command=="diagnose" ? (flagId==19 ? 2 : 1) : 0) :
        flagId==1 ? 1 :
        (flagId>=5 && flagId<=6) || (flagId>=10 && flagId<=17) ? 2 :
        command!="build" ? 0 : flagId>=4 && flagId<=7 ? 2 : 1);
}
match mOptionUse implements MachineOptionUse {
    [flagId]
    0 { [] return 0; }
    1 { [present] return present==1 ? 0 : 1; }
    2..3 { [present,command] return present==0 && command=="build" ? 1 : 0; }
    4 { [present,command] return present==0 && command=="build" ? 2 : 0; }
    5..6 { [present] return present==1 ? 0 : 2; }
    7 { [present,command] return present==0 && command=="build" ? 2 : 0; }
    8 { [present,command] return present==0 && (command=="build" || command=="check") ? 1 : 0; }
    9 { [present,command] return present==0 && command=="build" ? 1 : 0; }
    10..11 { [present] return present==1 ? 0 : 2; }
    12 {
        [present,command] return present==0 && (command=="build" || command=="check" || command=="diagnose" ||
            command=="contracts" || command=="effects" || command=="modules" ||
            command=="events" || command=="enums" || command=="preview-enums" ||
            command=="records" || command=="preview-contracts" || command=="preview-effects" ||
            command=="preview-modules") ? 1 : 0;
    }
    13 { [present] return present==1 ? 0 : 2; }
    14..15 { [present,command] return present==0 && command=="context" ? 1 : 0; }
    16..17 { [present] return present==1 ? 0 : 2; }
    18..19 {
        [present,command,flagId] return present==1 || command!="build" && command!="check" && command!="diagnose" ?
            0 : flagId==19 ? 2 : 1;
    }
    20..21 { [present,command] return present==0 && command=="build" ? 1 : 0; }
    // A duplicate option never consumes an argument, for any command.
    proof { split present at 1; }
}

// Module selection, separate compilation, events and library exports all
// require strict verification. Only an explicit raw build may bootstrap.
// Return -1 for conflicting options, 1 for strict mode, 0 otherwise.
intent MachineVerificationMode(strictFlag:0..1, raw:0..1, self:0..1, events:0..1,
        selected:0..1, separate:0..1, library:0..1) -> -1..1 {
    uses [];
    ensures result==(self==1 && raw==0 ? -1 :
        strictFlag==1 || events==1 || selected==1 || separate==1 || library==1 ? (raw==1 ? -1 : 1) : 0);
}
proc mVerificationMode implements MachineVerificationMode {
    [self,raw] if (self==1 && raw==0) { [] return -1; }
    [strictFlag,events,selected,separate,library] if (strictFlag==1 || events==1 || selected==1 ||
            separate==1 || library==1) {
        [raw] return raw==1 ? -1 : 1;
    }
    [] return 0;
}

// Resolve the output target once. The same code selects the verification
// policy and the emitter. Preserve native platform IDs 0 (ELF) and 1 (PE).
intent MachineOutputTarget(name:string) -> -1..4 {
    uses [];
    ensures result==(name=="linux-amd64" ? 0 : name=="windows-amd64" ? 1 :
        name=="spirv-compute" ? 2 : name=="metal-compute" ? 3 : name=="hlsl-compute" ? 4 : -1);
}
fn mOutputTarget implements MachineOutputTarget {
    return [name] = name=="linux-amd64" ? 0 : name=="windows-amd64" ? 1 :
        name=="spirv-compute" ? 2 : name=="metal-compute" ? 3 : name=="hlsl-compute" ? 4 : -1;
}

// Each compute target accepts a single strict module closure. It has
// no event loop, native symbol table, ABI export or unchecked mode.
intent MachineShaderMode(platform:-1..4, mode:-1..1, raw:0..1, separate:0..1, events:0..1,
        symbols:0..1, library:0..1) -> -1..1 {
    uses [];
    ensures result==(platform<0 ? -1 : platform<2 ? mode : mode<0 || raw==1 || separate==1 || events==1 ||
        symbols==1 || library==1 ? -1 : 1);
}
fn mShaderMode implements MachineShaderMode {
    return [platform,mode,raw,separate,events,symbols,library] = platform<0 ? -1 : platform<2 ? mode :
        mode<0 || raw==1 || separate==1 ||
        events==1 || symbols==1 || library==1 ? -1 : 1;
    proof { split platform at 2; }
}

// Context requests carry at most a function and a binding before the
// options. Only one output format can be selected. Return 0 for a
// symbol, 1 for one function, 2 for a project and -1 on misuse.
intent MachineQueryMode(names:0..2, allLocals:0..1, links:0..1) -> -1..2 {
    uses [];
    ensures result==(allLocals==1 && (links==1 || names==2) ? -1 :
        names==0 ? (links==1 || allLocals==1 ? 2 : -1) :
        names==1 && links==0 && allLocals==0 ? 0 : 1);
}
proc mQueryMode implements MachineQueryMode {
    [allLocals,links,names] if (allLocals==1 && (links==1 || names==2)) { [] return -1; }
    [names] if (names==0) { [links,allLocals] return links==1 || allLocals==1 ? 2 : -1; }
    [names,links,allLocals] return names==1 && links==0 && allLocals==0 ? 0 : 1;
}

// A direct link from the project graph to the same binding ID emitted
// by localGraph. The ordinal is zero-based, the binding is one-based.
intent RecordReport(owner:string, instance:string, schema:string, binding:1..8,
        ordinal:1..8, qualified:string, digits:string, trail:string) -> string {
    uses [];
    requires #owner>0 && #owner<=63 && #instance>0 && #instance<=63 && #schema>0 && #schema<=63 &&
        #qualified>0 && #qualified<=63 && digits=="0123456789" && #trail<=1980;
    ensures result=="{\"function\":\""+owner+"\",\"binding\":"+digits[binding:binding+1]+
        ",\"record\":\""+instance+"\",\"type\":\""+schema+"\",\"name\":\""+qualified+"\",\"position\":"+digits[ordinal-1:ordinal]+
        (trail=="" ? "" : ",\"nested\":["+trail+"]")+"}";
}
fn mRecordReport implements RecordReport {
    return [owner,digits,binding,instance,schema,ordinal,qualified,trail] = "{\"function\":\""+owner+"\",\"binding\":"+digits[binding:binding+1]+
        ",\"record\":\""+instance+"\",\"type\":\""+schema+"\",\"name\":\""+qualified+"\",\"position\":"+digits[ordinal-1:ordinal]+
        (trail=="" ? "" : ",\"nested\":["+trail+"]")+"}";
}

// A record function uses binding 1 for exactly one field. Its
// ordered result layout includes the nested nominal types of every leaf.
intent RecordMapReport(owner:string, schema:string, member:string, whole:0..1) -> string {
    uses [];
    requires #owner>0 && #owner<=63 && #schema>0 && #schema<=63 && #member>0 && #member<=63;
    ensures result=="{\"function\":\""+owner+(whole==1 ? "\",\"record\":\"" : "\",\"map\":\"")+schema+"\",\"returns\":\""+schema+
        "\",\"binding\":1,\"field\":\""+member+"\",\"fields\":[";
}
fn mRecordMapReport implements RecordMapReport {
    return [owner,whole,schema,member] = "{\"function\":\""+owner+(whole==1 ? "\",\"record\":\"" : "\",\"map\":\"")+schema+"\",\"returns\":\""+schema+
        "\",\"binding\":1,\"field\":\""+member+"\",\"fields\":[";
}

intent RecordMapEntry(name:string, member:string, trail:string) -> string {
    uses [];
    requires #name>0 && #name<=63 && #member>0 && #member<=63 && #trail<=2046;
    ensures result=="{\"name\":\""+name+"\",\"preserved\":"+(name==member ? "false" : "true")+
        (trail=="" ? "" : ",\"nested\":["+trail+"]")+"}";
}
fn mRecordMapEntry implements RecordMapEntry {
    return [name,member,trail] = "{\"name\":\""+name+"\",\"preserved\":"+(name==member ? "false" : "true")+
        (trail=="" ? "" : ",\"nested\":["+trail+"]")+"}";
}

// Cursor zero starts the query. A single-function request is rejected
// before output if no binding exists. A batch visits each ID exactly
// once in declaration order without walking any callee recursively.
intent MachineQueryNext(mode:1..2, ownerId:0..1408, total:0..1408, prior:0..1408) -> -1..1408 {
    uses [];
    requires prior<=total;
    ensures result==(mode==1 ? (ownerId==0 || ownerId>total ? -1 : prior==0 ? ownerId : 0) :
        prior==total ? 0 : prior+1)
        && (result<=0 || (result>prior && result<=total))
        && (mode==1 || result>=0);
}
proc mQueryNext implements MachineQueryNext {
    [mode] if (mode==1) {
        [ownerId,total] if (ownerId==0 || ownerId>total) { [] return -1; }
        [prior,ownerId] return prior==0 ? ownerId : 0;
    }
    [prior,total] return prior<total ? prior+1 : 0;
}

intent MachineUsage() -> string {
    uses [];
    ensures result == "clself build FILE ENTRY -o NEW_FILE [--library] [--symbols] [--target windows-amd64|linux-amd64|spirv-compute|metal-compute|hlsl-compute] [--strict [--events]|--allow-procedures [--self]]\n--events implies --strict and supplies the last scalar argument from each stdin line\nclself context FILE SYMBOL | FUNCTION VARIABLE\nclself context FILE [FUNCTION] --locals\nclself context FILE [FUNCTION [VARIABLE]] --links\nclself check|diagnose|source|graph|contracts|effects|modules|events|enums|records|exemptions FILE [--strict]\n--proof-costs reports function costs on stderr for check, build or diagnose\n--proof-steps N sets 1..10000000 steps per request, per module with --separate\n--incremental for check or build: one further request per input line\n--module NAME selects one module and its declared dependencies in a modular project\n--require-modules FILE checks the public module graph\n--require-enums FILE checks names and wire order of project enums\n--require-records FILE checks record names, fields and parameter order\n--require-events FILE checks the declared event resources and handler contract\n--separate processes a modular project one module at a time for build, check, diagnose and baseline reports\n";
}
fn mUsage implements MachineUsage {
    return [] = "clself build FILE ENTRY -o NEW_FILE [--library] [--symbols] [--target windows-amd64|linux-amd64|spirv-compute|metal-compute|hlsl-compute] [--strict [--events]|--allow-procedures [--self]]\n--events implies --strict and supplies the last scalar argument from each stdin line\nclself context FILE SYMBOL | FUNCTION VARIABLE\nclself context FILE [FUNCTION] --locals\nclself context FILE [FUNCTION [VARIABLE]] --links\nclself check|diagnose|source|graph|contracts|effects|modules|events|enums|records|exemptions FILE [--strict]\n--proof-costs reports function costs on stderr for check, build or diagnose\n--proof-steps N sets 1..10000000 steps per request, per module with --separate\n--incremental for check or build: one further request per input line\n--module NAME selects one module and its declared dependencies in a modular project\n--require-modules FILE checks the public module graph\n--require-enums FILE checks names and wire order of project enums\n--require-records FILE checks record names, fields and parameter order\n--require-events FILE checks the declared event resources and handler contract\n--separate processes a modular project one module at a time for build, check, diagnose and baseline reports\n";
}

unverified proc machine() uses [effectList,mVerificationMode,mOutputTarget,mShaderMode,read,mPackageRow,mGenericKey,mGenericReport,mVariantOutput,mVariantHeader,mVariantMember,mRecordMapEntry,part,mRecordMapName,mRecordTrail,tokenText,tokens,mRecordMapReport,mSavedField,mCatalog,mCatalogName,mSavedEffect,mSavedContract,mBudgetDigit,mRecordSymbol,mRecords,spec,parameter,mRecordReport,eTop,op,target,val,edge,mEnumMember,mEnumName,num,baselinePath,mEnums,mEnumIndex,byte,mQueryMode,mQueryNext,context,nf,localGraph,mEventId,mEventPolicy,effectRecord,showSource,installNames,builtinNames,nargs,warn,mUsage,arg,mOption,len,mOptionUse,mFlags,cacheOpen,mError,incremental,mNextOutput,mOutput,diagnostics,mHost,mInit,mNext,mWindows,mPos,mBias,mCacheStart,mHistory,loadProgram,enforce,mFileModule,issue,fileCount,mModuleLeft,mModuleLine,mModuleName,mModuleRow,mModuleImports,mModuleUse,mProjectLocks,capture,put,quote,mModuleFile,pureCount,mModulePublic,fnName,finish,matchFile,projectPolicy,mExemptions,showEffects,contracts,commandMode,reportProcs,fnIndex,mModuleEntry,mSourcePages,mSourceOwner,fnLine,mModuleIndex,arity,exempt,mMark,mApplication,mLink,mCompile] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [warn,mUsage] warn(mUsage()); [] return 2;
    }
    [arg] var cmd = arg(1);
    [cmd] var building = cmd=="build";
    [building] var i = 3+building;
    [cmd] var inspecting = cmd=="context";
    [inspecting,i,argc,len,arg,byte] while (inspecting && i<5 && i<argc && len(arg(i)) && byte(arg(i),0)!=45) {
        [i] i = i+1;
    }
    [i] var names = i-3;
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = mOption(len(flag)>4096 ? "" : flag);
        [mOptionUse,choice,mFlags,len,cmd] var optionUse = mOptionUse(choice,mFlags[choice]!=0,len(cmd)>4096 ? "" : cmd);
        [optionUse] if (!optionUse) {
            [warn,mUsage] warn(mUsage()); [] return 2;
        }
        [i] i = i+1;
        [optionUse] if (optionUse==2) {
            [i,argc,arg] if (i>=argc || !arg(i)) {
                [warn,mUsage] warn(mUsage()); [] return 2;
            }
            [mFlags,choice,arg,i] mFlags[choice] = arg(i);
            [i] i = i+1;
        } else {
            [mFlags,choice] mFlags[choice] = 1;
        }
    }
    [mFlags] if (mFlags[19]) {
        [mFlags] var amount = mFlags[19];
        [] var used = 0;
        [] var pos = 0;
        [used,pos,len,amount] while (used>=0 && pos<len(amount)) {
            [mBudgetDigit,used,byte,amount,pos] used = mBudgetDigit(used,byte(amount,pos));
            [pos] pos = pos+1;
        }
        [used] if (used<=0) { [warn] warn("--proof-steps expects 1..10000000\n"); [] return 2; }
        [mFlags,used] mFlags[19] = used;
    }
    [inspecting,mQueryMode,names,mFlags] var query = inspecting ? mQueryMode(names,mFlags[14],mFlags[15]) : 0;
    [query] var q2 = query==2;
    [mFlags] var separate = mFlags[12];
    [mFlags] var raw = mFlags[2];
    [mFlags] var self = mFlags[3];
    [mVerificationMode,mFlags,raw,self,separate] var strict = mVerificationMode(
        mFlags[1],raw,self,mFlags[9],mFlags[10]!=0,separate,mFlags[21]);
    [mFlags,mOutputTarget,len,mHost] var platform = mFlags[4] ?
        mOutputTarget(len(mFlags[4])>4096 ? "" : mFlags[4]) : mHost[0];
    [strict,platform,raw,separate,mFlags,mShaderMode] strict=mShaderMode(platform,strict,raw,separate,mFlags[9],mFlags[20],mFlags[21]);
    [query,building,mFlags,strict,i,argc,mNextOutput] if (query<0 || building && !mFlags[7] ||
            !building && mNextOutput[0] || strict<0 || i>argc) {
        [warn,mUsage] warn(mUsage()); [] return 2;
    }
    // Keep the resolved selector for every emitter, including separate builds.
    [mFlags,platform] mFlags[4]=platform;
    [mFlags] if (mFlags[8]) {
        [cacheOpen] if (!cacheOpen(0)) {
            [mError] return mError("rebuild --self to enable incremental sessions");
        }
        [incremental] incremental[0] = 1;
        [mNextOutput] if (mNextOutput[0]) {
            [mFlags,mNextOutput] mFlags[7] = mNextOutput[0];
        }
    }
    [mOutput,mFlags] mOutput[0] = mFlags[7]=="-" ? 0 : mFlags[7];
    [mFlags] if (mFlags[21]) {
        [mFlags,arg] mFlags[21]=arg(3);
        [mFlags,len] if (!mFlags[21] || len(mFlags[21])>63) { [mError] return mError("invalid export name"); }
    }
    [cmd] var preview = cmd=="preview-effects" || cmd=="preview-contracts" || cmd=="preview-modules" || cmd=="preview-enums";
    [diagnostics,cmd] diagnostics[0] = cmd=="diagnose";
    // A separate build can emit functions inside loadProgram. Start the
    // image once here, before either path can write its first byte.
    [building,platform] if (building && platform<2) {
        [mInit,mNext,mWindows,mPos,mBias,platform] var failed=mInit(mNext[0,1],mWindows,mPos,mBias,platform);
        [failed] if (failed) { [mError] return mError("invalid initialization"); }
        [incremental,mFlags] if (incremental[0] && !mFlags[20]) { [mCacheStart,mHistory] mCacheStart(mHistory[0,2]); }
    }
    [loadProgram,arg,building,separate,preview] var seq = loadProgram(arg(2),building ? arg(3) : 0,separate,preview);
    [mCatalog] var rolling = mCatalog[0]>1024;
    [rolling] if (rolling) {
        // Strictness was checked for each local definition. Compare the
        // requested whole-project snapshots only after the last batch.
        [] var pos = 0;
        [pos] while (pos<4) {
            [baselinePath,pos,preview,projectPolicy,mFlags] var path =
                baselinePath(pos,preview,projectPolicy[1,2],mFlags[5],mFlags[6]);
            [path] if (path) {
                [capture] capture();
                [reportProcs,pos] reportProcs(pos%2 ? 3 : 8);
                [matchFile,path] if (!matchFile(path)) {
                    [issue,pos,path] issue(1,pos%2 ? "effect-mismatch" : "contract-mismatch",path);
                }
            }
            [pos] pos = pos+1;
        }
    } else {
        [enforce,strict,mFlags,preview] enforce(strict,mFlags[5],mFlags[6],preview);
    }
    // Per-function access was checked before proof reuse. Discharge the
    // remaining obligations on this request even if every cache key hit.
    [mFileModule] var modular = mFileModule[1]!=0;
    [cmd] var mapRequest = cmd=="modules" || cmd=="preview-modules";
    [modular,mFlags,mapRequest] if (!modular && (mFlags[10] || mFlags[11] || mapRequest)) {
        [issue,arg] return issue(1,"expected-modules",arg(2));
    }
    [modular] if (modular) {
        [] var fileId = 1;
        [fileId,fileCount] while (fileId<=fileCount[0]) {
            [mFileModule,fileId] var member = mFileModule[fileId];
            [mModuleLeft,member] if (mModuleLeft[member]) {
                [issue,mModuleLine,member,mModuleName] return issue(mModuleLine[member],"missing-export",mModuleName[member]);
            }
            [mModuleRow,member] var d = mModuleRow(member,0);
            [mModuleImports,d] while (mModuleImports[d]) {
                [mModuleUse,d] if (mModuleUse[d]!=2) {
                    [issue,mModuleLine,member,mModuleName,mModuleImports,d] return issue(mModuleLine[member],"unused-import",mModuleName[mModuleImports[d]]);
                }
                [d] d = d+1;
            }
            [fileId] fileId = fileId+1;
        }
    }
    [preview] if (preview) {
        [warn] warn("candidate only: project baselines not compared\n");
    }
    [cmd] var enumRequest = cmd=="enums" || cmd=="preview-enums";
    [] var domains = 0;
    [enumRequest,mFlags,preview,mProjectLocks] if (mProjectLocks[2] || enumRequest || mFlags[16] || !preview && mProjectLocks[1]) {
        [capture] capture();
        [put] put("{\"enums\":[");
        [] var rowId = 1;
        [rowId,mEnums] while (rowId<=mEnums[0]) {
            [rowId,put] if (rowId>1 && put(",")) {}
            [put] put("{\"name\":"); [quote,mEnums,rowId] quote(mEnums[rowId]);
            [put] put(",\"members\":"); [effectRecord,mEnumIndex,mEnums,rowId] effectRecord(mEnumIndex[mEnums[rowId]]%65536,1);
            [put] put("}");
            [rowId] rowId = rowId+1;
        }
        [put] put("]}");
        [finish] domains = finish();
    }
    // Capture exactly the same binding rows for a lock or a project graph.
    [] var records = 0;
    [cmd,mFlags,mRecords,q2,mProjectLocks] if (mProjectLocks[2] || cmd=="records" || mFlags[17] || q2 && mFlags[15] && mRecords[0]) {
        [capture] capture();
        [put] put("[");
        [] var owner = 1;
        [] var emittedField = 0;
        [owner,pureCount] while (owner<=pureCount[0]) {
            [rolling,mCatalog,fnName,owner] var name=rolling ? mCatalog[owner] : fnName[owner];
            [mRecords] if (mRecords["@variant"]) {
                [mRecords,mVariantMember,name] var schema=mRecords[mVariantMember(name,"$")];
                [schema] if (schema) {
                    [emittedField,put] if (emittedField && put(",")) {}
                    [put] put("{\"function\":"); [quote,name] quote(name);
                    [put] put(",\"output\":[");
                    [put,mVariantOutput,schema,mRecords,mVariantMember] stream put(
                        mVariantOutput(schema,mRecords[mVariantMember(schema,"#")]));
                    [num,mRecords,mVariantMember,schema] num(mRecords[mVariantMember(schema,":")]);
                    [put] put(",\"cases\":[");
                    [put,mRecords,mVariantMember,schema] put(mRecords[mVariantMember(schema,"@")]);
                    [put] put("]}");
                    [] emittedField=1;
                }
            }
            [mRecords] if (mRecords["@map"]) {
                [mRecords,mRecordMapName,name] var mapping=mRecords[mRecordMapName(name)];
                [mapping] if (mapping) {
                    [emittedField,put] if (emittedField && put(",")) {}
                    [mRecords,mapping] var layout=mRecords[mapping/65536];
                    [layout] var pos=layout/16/1048576;
                    [layout] var stop=layout/16%1048576;
                    [put,mRecordMapReport,name,mapping,mRecords,mRecordSymbol] stream put(mRecordMapReport(
                        name,mapping/65536,mapping%65536,mRecords["@result"] && mRecords[mRecordSymbol(name,"@whole",0)]));
                    [pos,stop] while (pos<stop) {
                        [pos,layout] if (pos!=layout/16/1048576) { [put] put(","); }
                        [tokenText,tokens,pos] var leaf=tokenText(tokens[pos]);
                        [mapping] var parent=mapping/65536;
                        [] var start=0;
                        [] var k=0;
                        [] var trail=0;
                        [byte,leaf,k] while (byte(leaf,k)) {
                            [byte,leaf,k] if (byte(leaf,k)==46) {
                                [mRecords,mRecordSymbol,parent,part,leaf,start,k] parent=
                                    mRecords[mRecordSymbol(parent,part(leaf,start,k-start),2)]-1;
                                [mRecordTrail,trail,parent] trail=mRecordTrail(trail,parent);
                                [k] start=k+1;
                            }
                            [k] k=k+1;
                        }
                        [put,mRecordMapEntry,leaf,mapping,trail] stream put(mRecordMapEntry(leaf,mapping%65536,trail));
                        [pos,stop,tokenText,tokens] while (pos<stop && tokenText(tokens[pos])!=",") { [pos] pos=pos+1; }
                        [pos] pos=pos+1;
                    }
                    [put] put("]}");
                    [] emittedField=1;
                }
            }
            [] var n = 0;
            [n,arity,owner,rolling] while (n<(rolling ? 8 : arity[owner])) {
                [rolling,mSavedField,owner,n] var saved = rolling ? mSavedField[owner*8+n] : 0;
                [rolling,spec,owner,n] var p = rolling ? 0 : spec[owner]*8+n;
                [rolling,saved,mRecords,p] var shape = rolling ? saved/65536 : mRecords[65536+p];
                [shape] if (shape) {
                    [emittedField,put] if (emittedField && put(",")) {}
                    [rolling,saved,parameter,p] var qualified = rolling ? saved%65536 : parameter[p];
                    [put,mRecordReport,name,mRecords,qualified,shape,n,mRecordSymbol] stream put(
                        mRecordReport(name,mRecords[qualified],shape/16,n+1,shape%16,qualified,"0123456789",
                            mRecords[mRecordSymbol(shape/16,qualified,3)]));
                    [shape,mRecords,mVariantMember] var cases=shape%16==1 && mRecords["@variant"] ?
                        mRecords[mVariantMember(shape/16,"@")] : 0;
                    [cases] if (cases) {
                        [put] put(",{\"function\":"); [quote,name] quote(name);
                        [put,mVariantHeader,mRecords,qualified,shape,n] stream put(
                            mVariantHeader(mRecords[qualified],shape/16,n+1,"0123456789"));
                        [put,cases] put(cases); [put] put("}");
                    }
                    [] emittedField = 1;
                }
                [n] n = n+1;
            }
            [owner] owner = owner+1;
        }
        [put] put("]");
        [finish] records = finish();
    }
    [] var listing = 0;
    [mapRequest,mProjectLocks,preview,mFlags] if (mapRequest || mFlags[11] || !preview && mProjectLocks[0]) {
        [capture] capture();
        [mProjectLocks] if (mProjectLocks[2]) {
            [put] put("{\"format\":\"packages-v1\",\"bytes\":"); [num,mProjectLocks] num(mProjectLocks[5]);
            [put] put(",\"rolling62\":\""); [num,mProjectLocks] num(mProjectLocks[4]);
            [put] put("\",\"exemptions\":[],\"modules\":[");
        } else { [put] put("{\"modules\":["); }
        [] var fileNo = 1;
        [fileNo,fileCount] while (fileNo<=fileCount[0]) {
            [fileNo,put] if (fileNo!=1 && put(",")) {}
            [mProjectLocks] if (mProjectLocks[2]) { [put] put("\n"); }
            [mFileModule,fileNo] var unit = mFileModule[fileNo];
            [put] put("{\"name\":"); [quote,mModuleName,unit] quote(mModuleName[unit]);
            [put] put(",\"file\":"); [quote,mModuleFile,unit] quote(mModuleFile[unit]);
            [mProjectLocks] if (mProjectLocks[2]) {
                [mPackageRow,unit] var base=mPackageRow(unit);
                [put] put(",\"version\":"); [quote,mProjectLocks,base] quote(mProjectLocks[base]);
                [put] put(",\"bytes\":"); [num,mProjectLocks,base] num(mProjectLocks[base+2]);
                [put] put(",\"rolling62\":\""); [num,mProjectLocks,base] num(mProjectLocks[base+1]);
                [put] put("\"");
            }
            [mRecords] if (mRecords["@generic"]) {
                [mModuleName,unit] var instance=mModuleName[unit];
                [instance,mRecords,mGenericKey] var descriptor=instance ? mRecords[mGenericKey(instance)] : 0;
                [descriptor] if (descriptor) {
                    [put,mGenericReport,instance,descriptor] stream put(mGenericReport(instance,descriptor%65536,descriptor/65536,1));
                }
            }
            [put] put(",\"uses\":[");
            [mModuleRow,unit] var first = mModuleRow(unit,0);
            [first] var scan = first;
            [mModuleImports,scan] while (mModuleImports[scan]) {
                [scan,first,put] if (scan!=first && put(",")) {}
                [quote,mModuleName,mModuleImports,scan] quote(mModuleName[mModuleImports[scan]]);
                [scan] scan = scan+1;
            }
            [put] put("],\"exports\":[");
            [] var comma = 0;
            [] var j = 1;
            [j,pureCount] while (j<=pureCount[0]) {
                [rolling,mCatalog,fnName,j] var key = rolling ? mCatalog[j] : fnName[j];
                [mModulePublic,key,unit] if (mModulePublic[key]==unit) {
                    [comma,put] if (comma && put(",")) {}
                    [mProjectLocks] if (mProjectLocks[2]) {
                        [put] put("{\"contract\":");
                        [rolling] if (rolling) { [put,mSavedContract,j] put(mSavedContract[j]); }
                        else { [showSource,j] showSource(j,2); }
                        [put] put(",\"effects\":");
                        [rolling] if (rolling) { [put,mSavedEffect,j] put(mSavedEffect[j]); }
                        else { [effectRecord,j] effectRecord(j,2); }
                        [put] put("}");
                    } else { [quote,key] quote(key); }
                    [] comma = 1;
                }
                [j] j = j+1;
            }
            [put] put("]}");
            [fileNo] fileNo = fileNo+1;
        }
        [mProjectLocks] if (mProjectLocks[2]) {
            [put] put("],\n\"types\":"); [put,records] put(records);
            [put] put(",\"domains\":"); [put,domains] put(domains);
            [put] put(",\"declarations\":"); [put,mProjectLocks] put(mProjectLocks[3]);
            [put] put("}");
        } else { [put] put("]}"); }
        [finish] listing = finish();
    }
    // Use the same checked rule as contract/effect locks. Preview can
    // skip manifest paths, but cannot skip an explicit request.
    [] var step = 0;
    [step] while (step<4) {
        [baselinePath,step,preview,mProjectLocks,mFlags] var wanted =
            baselinePath(step,preview,mProjectLocks[0,2],mFlags[11],mFlags[16]);
        [wanted] if (wanted) {
            [step] var odd = step%2;
            [capture] capture();
            [put,odd,domains,listing] put(odd ? domains : listing);
            [matchFile,wanted] if (!matchFile(wanted)) {
                [mProjectLocks,odd] if (mProjectLocks[2] && !odd) {
                    // A lock may be larger than the source reader. Keep
                    // the full streaming comparison authoritative.
                    [len,listing] if (len(listing)>=2097152) {
                        [issue,wanted] return issue(1,"package-lock-mismatch",wanted);
                    }
                    [read,wanted] var expected=read(wanted);
                    [] var atByte=0;
                    [] var fileId=0;
                    [atByte,len,listing,expected,byte] while (atByte<len(listing) && atByte<len(expected) &&
                            byte(listing,atByte)==byte(expected,atByte)) {
                        [byte,listing,atByte] if (byte(listing,atByte)==10) { [fileId] fileId=fileId+1; }
                        [atByte] atByte=atByte+1;
                    }
                    [fileId,fileCount] if (fileId && fileId<=fileCount[0]) {
                        [mFileModule,fileId] var bad=mFileModule[fileId];
                        [issue,mModuleLine,bad,mModuleName] return issue(mModuleLine[bad],"package-mismatch",mModuleName[bad]);
                    }
                    [issue,wanted] return issue(1,"package-manifest-mismatch",wanted);
                }
                [issue,odd,wanted] return issue(1,odd ? "enum-mismatch" : "module-mismatch",wanted);
            }
        }
        [step] step = step+1;
    }
    [mFlags] if (mFlags[17]) {
        [capture] capture();
        [put,records] put(records);
        [matchFile,mFlags] if (!matchFile(mFlags[17])) {
            [issue,mFlags] return issue(1,"record-mismatch",mFlags[17]);
        }
    }
    [cmd,mFlags] if (cmd=="events" || mFlags[13]) {
        [rolling,mCatalogName,mEventPolicy,mEventId] var handler = rolling ? mCatalogName[mEventPolicy[1]] : mEventId[0];
        [handler] if (!handler) { [issue,arg] return issue(1,"expected-events",arg(2)); }
        [capture] capture();
        [put] put("{\"handler\":"); [quote,mEventPolicy] quote(mEventPolicy[1]);
        [mEventPolicy] if (mEventPolicy[13]) {
            [put] put(",\"input\":{\"source\":\"foreign\",\"abi\":2,\"symbol\":");
            [quote,mEventPolicy] quote(mEventPolicy[13]);
            [put] put(",\"trust\":\"host\",\"reads\":\"preceding-arguments\",\"writes\":\"reply-only\",\"ownership\":\"borrowed\",\"parameter\":");
        } else {
            [put,mEventPolicy] put(mEventPolicy[10] ? ",\"input\":{\"source\":\"file\",\"parameter\":" :
                ",\"input\":{\"source\":\"stdin\",\"parameter\":");
        }
        [quote,mEventPolicy] quote(mEventPolicy[2]);
        [mEventPolicy] if (mEventPolicy[4]) {
            [put] put(",\"status\":"); [quote,mEventPolicy] quote(mEventPolicy[4]);
            [mEventPolicy] if (mEventPolicy[10]) {
                [put] put(",\"arguments\":[\"offset\",\"path\"],\"capacity\":");
                [num,mEventPolicy] num(mEventPolicy[11]);
                [put] put(",\"zeroTail\":true,\"outcomes\":{\"end\":0,\"open\":-1,\"seek\":-2,\"read\":-3,\"close\":-4");
                [mEventPolicy] if (mEventPolicy[12]) {
                    [put] put(",\"create\":-5,\"write\":-6,\"finish\":-7,\"cancel\":-8");
                }
                [put] put("}");
            } else {
                [put] put(",\"outcomes\":[\"line\",\"end\",\"partial\",\"invalid\",\"too-long\",\"read-error\"]");
            }
        }
        [put,mEventPolicy] put(mEventPolicy[13] ? "},\"output\":{\"sink\":\"caller\",\"value\":\"result\"" :
            "},\"output\":{\"sink\":\"stdout\",\"value\":\"result\"");
        [mEventPolicy] if (mEventPolicy[12]) {
            [put] put(",\"newfile\":{\"argument\":\"destination\",\"length\":\"result\",\"written\":");
            [quote,mEventPolicy] quote(mEventPolicy[12]);
            [put] put(",\"exclusive\":true,\"on\":\"positive-count\",\"negative\":\"cancel\",\"progress\":\"previous-write\"}");
        }
        [put] put("},\"invariant\":");
        [effectRecord,mEventPolicy] effectRecord(mEventPolicy[3],1);
        [mEventPolicy] if (mEventPolicy[6]) {
            [put] put(",\"reserve\":{\"view\":"); [quote,mEventPolicy] quote(mEventPolicy[6]);
            [put] put(",\"capacity\":"); [quote,mEventPolicy] quote(mEventPolicy[7]);
            [put] put(",\"request\":"); [quote,mEventPolicy] quote(mEventPolicy[8]);
            [put] put("}");
        }
        [put] put(",\"effects\":");
        [rolling] if (rolling) { [put,mSavedEffect,handler] put(mSavedEffect[handler]); }
        else { [effectRecord,handler] effectRecord(handler,2); }
        [put] put(",\"contract\":");
        [rolling] if (rolling) { [put,mSavedContract,handler] put(mSavedContract[handler]); }
        else { [showSource,handler] showSource(handler,2); }
        [put] put("}");
        [finish] var service = finish();
        [mFlags] if (mFlags[13]) {
            [capture] capture();
            [put,service] put(service);
            [matchFile,mFlags] if (!matchFile(mFlags[13])) {
                [issue,mFlags] return issue(1,"event-mismatch",mFlags[13]);
            }
        }
        [cmd] if (cmd=="events") {
            [put,service] put(service);
            [put] return put("\n");
        }
    }
    [cmd] if (cmd=="records") { [put,records] put(records); [put] return put("\n"); }
    [mapRequest,enumRequest] if (mapRequest || enumRequest) {
        [put,listing,domains,enumRequest] put(enumRequest ? domains : listing);
        [put] return put("\n");
    }
    [self] if (self) {
        [projectPolicy] if (!projectPolicy[1] || !projectPolicy[2]) {
            [mError] return mError("self build requires contract and effect baselines");
        }
        [capture] capture();
        [put,arg] put(arg(2));
        [put] put(".limits.json");
        [finish] var baseline = finish();
        [capture] capture();
        [mExemptions] mExemptions();
        [matchFile,baseline] if (!matchFile(baseline)) {
            [issue,baseline] return issue(1,"exemption-mismatch",baseline);
        }
    }
    [building] if (!building) {
        [cmd,mEventId,mRecords,mEnums] if ((cmd=="source" || cmd=="graph") && (mEventId[0] || mRecords[0] || mEnums[0])) {
            [issue,arg,mEventId,mRecords] return issue(1,mEventId[0] ? "event-manifest-required" :
                mRecords[0] ? "record-manifest-required" : "enum-manifest-required",arg(2));
        }
        // All checks, including module, enum and event locks, precede output.
        [inspecting] if (inspecting) {
            [query] if (!query) { [context,arg] return context(arg(3)); }
            [q2,fnIndex,arg] var ownerId = q2 ? 0 : fnIndex[arg(3)];
            [mQueryNext,query,ownerId,nf] i = mQueryNext(query,ownerId,nf[0],0);
            [i] if (i<0) { [issue,arg] return issue(1,"unknown-symbol",arg(3)); }
            [q2] if (q2) {
                [put,mFlags] put(mFlags[15] ? "{\"version\":2" : "{\"version\":1");
                [mFlags,mRecords] if (mFlags[15] && mRecords[0]) {
                    [put] put(",\"recordFields\":");
                    [put,records] put(records);
                }
                [mFlags,mEventPolicy] if (mFlags[15] && mEventPolicy[13]) {
                    [put] put(",\"foreign\":{\"handler\":"); [quote,mEventPolicy] quote(mEventPolicy[1]);
                    [put] put(",\"symbol\":"); [quote,mEventPolicy] quote(mEventPolicy[13]);
                    [put] put(",\"reads\":[");
                    [] var binding=1;
                    [binding,mEventPolicy] while (binding<=mEventPolicy[5]) {
                        [binding] if (binding>1) { [put] put(","); }
                        [num,binding] num(binding);
                        [binding] binding=binding+1;
                    }
                    [put] put("],\"writes\":["); [num,binding] num(binding); [put] put("]}");
                }
                // Only the complete graph owns the global expression IDs.
                // A literal contributes a name, never a variable read.
                [mFlags,mEnums] if (mFlags[15] && mEnums[0]) {
                    [put] put(",\"enumConstants\":[");
                    [] var expr = 1;
                    [] var emittedName = 0;
                    [expr,eTop] while (expr<=eTop[0]) {
                        [op,expr,target] if (op[expr]=="num" && target[expr]) {
                            [target,expr] var tag = target[expr];
                            [mEnumIndex,tag] var layout = mEnumIndex[tag];
                            [mEnumMember,layout,val,expr] var pos = mEnumMember(layout%65536,layout/65536,val[expr]);
                            [emittedName] if (emittedName) { [put] put(","); }
                            [put] put("{\"id\":"); [num,expr] num(expr);
                            [put] put(",\"name\":"); [quote,mEnumName,tag,edge,pos] quote(mEnumName(tag,edge[pos]));
                            [put] put("}");
                            [] emittedName = 1;
                        }
                        [expr] expr = expr+1;
                    }
                    [put] put("]");
                }
                [put] put(",\"functions\":[");
            }
            [i] while (i>0) {
                [q2,i] if (q2 && i>1) { [put] put(","); }
                [localGraph,i,names,arg,mFlags] localGraph(i,names==2 ? arg(4) : "--locals",mFlags[15]);
                [mQueryNext,query,ownerId,nf,i] i = mQueryNext(query,ownerId,nf[0],i);
            }
            [put,q2] return put(q2 ? "]}\n" : "\n");
        }
        [cmd] if (cmd=="exemptions") {
            [mExemptions] mExemptions();
            [put] return put("\n");
        }
        [diagnostics] if (diagnostics[0]) {
            [rolling] if (rolling) {
                [put] put("{\"ok\":true,\"contracted\":");
                [num,pureCount] num(pureCount[0]);
                [put] return put(",\"exemptions\":[]}\n");
            }
            [showEffects] return showEffects(-1);
        }
        [cmd] if (cmd=="contracts" || cmd=="preview-contracts") {
            [rolling] if (rolling) { [reportProcs] reportProcs(8); } else { [contracts] contracts(); }
            [put] return put("\n");
        }
        [commandMode,len,cmd] var mode = commandMode(len(cmd)>4096 ? "" : cmd,3,0);
        [mode] if (mode<0 || mode>3) {
            [warn,mUsage] warn(mUsage()); [] return 2;
        }
        [reportProcs,mode] reportProcs(mode);
        [mode,put] return mode==3 ? put("\n") : 0;
    }
    [rolling] if (rolling) { [mLink] return mLink(); }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [modular,mModuleEntry,mFileModule,mSourcePages,mSourceOwner,fnLine,f,mModulePublic,fnName,mModuleIndex,mFlags] if (modular &&
        !mModuleEntry(mFileModule[mSourceOwner(fnLine[f],mSourcePages[fnLine[f]/32768])],mModulePublic[fnName[f]],mModuleIndex[mFlags[10]])) {
        [issue,fnLine,f,fnName] return issue(fnLine[f],"module-entry",fnName[f]);
    }
    [raw,seq,f,pureCount,arity,effectList,spec] if (raw!=seq || raw!=(f>pureCount[0]) || (raw || effectList[spec[f]]) && arity[f]) {
        [mError] return mError("expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [exempt,i] if (exempt[i]) {
            [issue,fnLine,i,fnName] return issue(fnLine[i],"unverified-forbidden",fnName[i]);
        }
        [i] i = i+1;
    }
    [separate] if (separate) {
        [mMark] mMark("module:entry");
        [mApplication,f] mApplication(f);
        [mLink] return mLink();
    }
    [mCompile,f,platform,self] return mCompile(f,platform,self);
}

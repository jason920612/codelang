// Native reference build. One checked input shares the AMD64 parser,
// proof schedule and lane expansion. The interpreter visits the entry
// and its callees. Only reachable definitions must be representable in C.

intent BackendScope(command:string) -> 0..3 {
    uses [CommandMode];
    ensures result==(command=="run" ? 1 : command=="emit-c" ? 3 : command=="emit-header" ||
        command=="emit-module" || command=="emit-parallel" ? 2 : 0);
}
proc backendScope implements BackendScope {
    [commandMode,command] var mode = commandMode(command,4,0);
    [mode] return mode<7 ? 0 : mode==7 ? 1 : mode==8 ? 3 : 2;
}

// summarize marks the entry closure and fills a zero-based queue.
// Consume the mark and queue cell before the common printer walks again.
// The pointer printer handles owned storage and borrowed windows.
intent BackendRoute(scope:1..3, mark[1]:0..1, queued[1]:0..1024,
        storage:0..1, guarded:0..1, floating:0..1, realUnit[1]:0..1, printer[1]:-1..2) -> 0..3 {
    uses [];
    updates mark[0]=0;
    updates queued[0]=0;
    updates printer[0]=scope==1 ? 0 : mark[0]==0 ? -1 : storage==0 ? 0 : 1+guarded;
    updates realUnit[0]=scope!=1 && mark[0]==1 && floating==1 ? 1 : realUnit[0];
    ensures result==(scope==1 || mark[0]==1 ? scope : 0);
}
proc backendRoute implements BackendRoute {
    [mark] var selected = mark[0];
    [mark] mark[0]=0;
    [queued] queued[0]=0;
    [printer,scope,selected,storage,guarded] printer[0]=scope==1 ? 0 :
        selected==0 ? -1 : storage>0 ? 1+guarded : 0;
    [realUnit,scope,selected,floating] realUnit[0]=
        scope!=1 && selected==1 && floating==1 ? 1 : realUnit[0];
    [scope,selected] return scope!=1 && selected==0 ? 0 : scope;
}

// 0 fixed, 1 direct integer loans, 2 conversion or owned storage.
// Only the selected entry can request storage for a public boundary.
intent RefViewKind(prior:0..2, loan:0..1, real:0..2, owned:0..1) -> 0..2 {
    uses [];
    ensures result==(owned==1 || prior==2 || loan==1 && real!=0 ? 2 :
        loan==1 || prior==1 ? 1 : 0);
}
fn refViewKind implements RefViewKind {
    return [owned,loan,real,prior] = owned==1 || loan!=0 && real>0 ? 2 :
        prior>0 ? prior : loan;
}

// Only libraries may accept a loan at the public boundary. They
// require a checked closure even without file-wide --strict.
intent BackendUse(scope:0..3, atEntry:0..1, dynamic:0..2, skipped:0..1,
        heap:0..1, guarded:0..1, flags[3]:0..3) -> string {
    uses [];
    updates flags[0]=scope>=2 && (heap==1 || scope==2 && atEntry==1 && dynamic==2) ? scope : flags[0];
    updates flags[1]=scope>=2 && guarded==1 ? 1 : flags[1];
    updates flags[2]=scope==2 && atEntry==1 ? dynamic : flags[2];
    ensures result==(scope==0 ? "" : scope==2 && skipped==1 ? "unverified-forbidden" :
        atEntry==1 && dynamic!=0 && scope!=2 ? "reference-view" : "");
}
proc backendUse implements BackendUse {
    [scope,atEntry] var exporting=scope==2 && atEntry==1 ? 1 : 0;
    [flags,scope,heap,exporting,dynamic] flags[0]=scope>1 && heap==1 || exporting==1 && dynamic==2 ? scope : flags[0];
    [flags,scope,guarded] flags[1]=scope>1 && guarded==1 ? 1 : flags[1];
    [flags,exporting,dynamic] flags[2]=exporting==1 ? dynamic : flags[2];
    [scope] if (scope==0) { [] return ""; }
    [scope,skipped] if (scope==2 && skipped==1) { [] return "unverified-forbidden"; }
    [atEntry,dynamic,scope] return atEntry==1 && dynamic!=0 && scope!=2 ? "reference-view" : "";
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

// Real arithmetic, allocation provider, fallible reservation and public loans.
buffer refFeatures[4];
buffer mFlags[22];
unverified proc loadProgram(root) uses [files,read,len,mSourceAdvance,mSourceWindow,byte,issue,lex,setToken,cursor,currentToken,tokens,readWord,error,field,wire,integer,need,readPure,peek,ns,pureCount,nf,link,resolve,mProofRange,scheduled,mProofProgress,backendScope,arg,fnIndex,summarize,stTop,spec,body,heapCells,memOffset,arity,lengthName,parameterRow,refViewKind,realVar,heapResult,realUse,realOutLow,backendRoute,reached,pending,refFeatures,refCBody,backendUse,exempt,fnLine,fnName] {
    [files,root] files[0] = root;
    [read,root] var src = read(root);
    [len,src] var bytes = len(src);
    [mSourceAdvance,mSourceWindow,bytes] var scan = mSourceAdvance(mSourceWindow,bytes,-1);
    [scan] while (scan>0) {
        [mSourceAdvance,mSourceWindow,bytes,byte,src,scan] scan = mSourceAdvance(mSourceWindow,bytes,byte(src,scan-1));
    }
    [scan] if (scan<0) { [issue] issue(1,"limit","source lines"); }
    [lex,src] lex(src,0,0,0);
    [setToken,cursor,currentToken,tokens] setToken(cursor,currentToken,0,tokens[0]);
    [readWord] if (readWord("project")) { [error] error("reference-single-file"); }
    [readWord] if (readWord("{")) {
        [field] field("version",0);
        [wire,integer] wire[0] = integer(3);
        [wire] if (wire[0]!=1) { [error] error("graph-version"); }
        [need] need(",");
    }
    [readPure] readPure();
    [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("reference-checked-only"); }
    [ns] if (!ns[0]) { [error] error("missing-intent"); }
    [pureCount,nf] pureCount[0] = nf[0];
    [link] link();
    [resolve,nf] resolve(0,nf[0],0,0,0,0);
    [mProofRange,nf,scheduled,mProofProgress] if (!mProofRange(nf[0],nf[0],nf[0],scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    [backendScope,arg] var scope = backendScope(arg(1));
    [scope] if (!scope) { [] return 0; }
    [fnIndex,arg] var entryId = fnIndex[arg(3)];
    [entryId] if (!entryId) { [issue,arg] issue(1,"unknown-entry",arg(3)); }
    [scope] if (scope!=1) { [summarize,entryId] summarize(entryId); }
    // readPure allocates each body and its nested blocks contiguously,
    // in definition order. Walk every statement once, including branches.
    // The interpreter only needs to check the CLI signature here.
    [scope,stTop] var point = scope==1 ? 0 : stTop[0];
    [scope,entryId,nf] var f = scope==1 ? entryId : nf[0];
    [f] while (f) {
        [spec,f] var s = spec[f];
        [] var heap = 0;
        [] var guarded=0;
        [point,body,f] while (body[f] && point>=body[f]) {
            [heap,heapCells,point] heap = heap || heapCells[point];
            [guarded,heapCells,point,memOffset] guarded=guarded || (heapCells[point] && memOffset[point]%2);
            [point] point = point-1;
        }
        [] var dynamic = 0;
        [arity,f] var j = arity[f];
        [j] while (j) {
            [j] j = j-1;
            [parameterRow,s,j] var formal=parameterRow(s*8+j);
            [refViewKind,dynamic,lengthName,formal,realVar,heapResult,s] dynamic =
                refViewKind(dynamic,lengthName[formal]!=0,realVar[formal],heapResult[s]!=0);
        }
        [realUse,f,realOutLow,s] var floating = realUse[f] || realOutLow[s];
        [backendRoute,scope,reached,f,pending,body,heap,dynamic,guarded,floating,refFeatures,refCBody] var route =
            backendRoute(scope,reached[f,1],pending[f-1,1],body[f] && (heap || dynamic),
                guarded,floating,refFeatures[0,1],refCBody[f,1]);
        [backendUse,route,entryId,f,dynamic,exempt,heap,guarded,refFeatures] var fault =
            backendUse(route,entryId==f,dynamic,exempt[f],heap,guarded,refFeatures[1,3]);
        [fault] if (fault) { [issue,fnLine,f,fnName,fault] issue(fnLine[f],fault,fnName[f]); }
        [scope,f] f = scope==1 ? 0 : f-1;
    }
    [] return 0;
}

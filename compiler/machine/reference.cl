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
intent RefViewKind(prior:0..2, loan:0..65535, real:0..2, owned:0..8199) -> 0..2 {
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

// A single input has no manifest. The shared command checks only read
// this zero-initialized policy and the explicit command-line baselines.
buffer projectPolicy[3];
// Real arithmetic, allocation provider, fallible reservation and public loans.
buffer refFeatures[4];
buffer mFlags[22];
unverified proc loadProgram(end,scope) uses [cursor,sourceSection,currentToken,tokens,nextToken,error,readWord,readDeclaration,need,contract,nodeCount,mModuleHeader,mBodyForm,mBodyStart,mBodyEnd,mMatchOpening,mModuleBrace,setToken,graphFn,issue,ns,pureCount,nf,link,resolve,mProofRange,scheduled,mProofProgress,arg,fnIndex,summarize,stTop,spec,body,heapCells,memOffset,refStorage,arity,lengthName,parameterRow,refViewKind,realVar,heapResult,realUse,realOutLow,backendRoute,reached,pending,refFeatures,refCBody,backendUse,exempt,fnLine,fnName] {
    // Only match needs the linked selector domain. Defer subsequent
    // procedures too, so all statement rows stay in declaration order.
    [] var deferred=0;
    [cursor,end] while (cursor[0]<end) {
        [sourceSection,currentToken,tokens,nextToken,cursor] if (!sourceSection(
            currentToken,tokens[nextToken(cursor,currentToken)],"buffer","unverified","proc")) {
            [error] error("reference-checked-only");
        }
        [readWord,deferred] var form=readWord("match") ? 2 : deferred && readWord("proc");
        [form] if (form) {
            [] deferred=1;
            [readDeclaration] var id=readDeclaration(0);
            [need] need("implements");
            [contract,id,readWord] contract[id]=readWord(-2);
            [nodeCount,id] nodeCount[id]=1;
            [need] need("{");
            [mModuleHeader,mBodyForm,id,mBodyStart,mBodyEnd,form,cursor] var depth=mModuleHeader(
                mBodyForm[id,1],mBodyStart[id,1],mBodyEnd[id,1],form,cursor[0]);
            [depth] while (depth) {
                [mBodyEnd,id,end] if (mBodyEnd[id]>=end) { [error] error("unterminated-body"); }
                [form] if (form==2) {
                    [mMatchOpening,mBodyForm,id,depth,tokens,mBodyEnd] mMatchOpening(
                        mBodyForm[id,1],depth,tokens[mBodyEnd[id]],"{","proof",tokens[mBodyEnd[id]-1]);
                }
                [mModuleBrace,depth,tokens,mBodyEnd,id,end] depth=
                    mModuleBrace(depth,tokens[mBodyEnd[id]],"{","}",mBodyEnd[id,1],end);
            }
            [setToken,cursor,currentToken,mBodyEnd,id,tokens] setToken(cursor,currentToken,mBodyEnd[id],tokens[mBodyEnd[id]]);
        } else { [graphFn] graphFn(0); }
    }
    [ns] if (!ns[0]) { [error] error("missing-intent"); }
    [nf] var f=nf[0];
    [pureCount,f] pureCount[0] = f;
    [link] link();
    [resolve,f] resolve(0,f,0,0,0,0);
    [mProofRange,f,scheduled,mProofProgress] if (!mProofRange(f,f,f,scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    [scope,fnIndex,arg] var entryId = scope ? fnIndex[arg(3)] : 0;
    [scope,entryId] if (scope && !entryId) { [issue,arg] issue(1,"unknown-entry",arg(3)); }
    [scope] if (scope<2) { [entryId] return entryId; }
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
    [entryId] return entryId;
}

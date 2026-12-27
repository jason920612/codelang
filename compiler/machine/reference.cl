// The verified graph still carries source widths. Translate only for
// native emission. Guarded declarations encode three frame references:
// an optional prior owner (slot+1), the length and the reserved capacity.
intent StandaloneRow<i64>(cells[1]:-1052738..1024,maxCells:0..1048576,
        layout:-9223372036854775808..9223372036854775807, form:string,
        pos:0..7, srcSlot:-1..65535, unsupported:0..1, rowId:1..16383) -> -1..16382 {
    uses [];
    requires maxCells==0 || layout>=0 && layout<=15 && (form!="id" || srcSlot>=0 && srcSlot<=63);
    updates cells[0]=maxCells==0 || unsupported==1 ? cells[0] :
        layout%2!=0 ? -1048579-(form=="id" ? 64*(srcSlot+1) : 0)-8*pos-layout/2 :
        form=="id" ? -1048577 : form=="call" ? -1048578 : -maxCells;
    ensures result==(unsupported==1 ? -1 : rowId-1) && result<rowId;
}
proc standaloneRow implements StandaloneRow {
    [maxCells,layout] var guarded = maxCells>0 && layout%2!=0 ? 1 : 0;
    [cells,unsupported,maxCells,guarded,form,srcSlot,pos,layout] cells[0]=
        maxCells==0 || unsupported==1 ? cells[0] :
        guarded==1 ? -1048579-(form=="id" ? 64*(srcSlot+1) : 0)-8*pos-layout/2 :
        form=="call" ? -1048578 : form=="id" ? -1048577 : -maxCells;
    [unsupported,rowId] return unsupported==0 ? rowId-1 : -1;
}

// Both standalone consumers admit only a checked source or version-one graph.
// A single input has no manifest. The shared command checks only read
// this zero-initialized policy and the explicit command-line baselines.
buffer projectPolicy[3];
unverified proc loadProgram(root) uses [cursor,sourceSection,currentToken,tokens,nextToken,error,readWord,readDeclaration,need,contract,nodeCount,mModuleHeader,mBodyForm,mBodyStart,mBodyEnd,mMatchOpening,mModuleBrace,setToken,graphFn,issue,ns,pureCount,nf,link,resolve,mProofRange,scheduled,mProofProgress,len,files,read,mSourceAdvance,mSourceWindow,byte,lex,field,wire,integer,readPure,arg,max,stTop,standaloneRow,extent,heapCells,memOffset,op,rhs,realUse,realOutLow,spec,slot,lengthSlot] {
    [files,root] files[0] = root;
    [read,root] var src = read(root);
    [mSourceAdvance,mSourceWindow,len,src] var scan = mSourceAdvance(mSourceWindow,len(src),-1);
    [scan] while (scan>0) {
        [mSourceAdvance,mSourceWindow,len,byte,src,scan] scan = mSourceAdvance(mSourceWindow,len(src),byte(src,scan-1));
    }
    [scan] if (scan<0) { [issue] issue(1,"limit","source lines"); }
    [lex,src] var end=lex(src,0,0,0);
    [setToken,cursor,currentToken,tokens] setToken(cursor,currentToken,0,tokens[0]);
    [readWord] if (readWord("project")) { [error] error("reference-single-file"); }
    [readWord] if (readWord("{")) {
        [field] field("version",0);
        [wire,integer] wire[0] = integer(3);
        [wire] if (wire[0]!=1) { [error] error("graph-version"); }
        [need] need(",");
        [readPure] readPure();
    }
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
    // Only the standalone ARM64 build consumes this layout. Other
    // commands retain the original graph for reporting and interpretation.
    [arg,max,f,stTop] var i=arg(1)=="build" ? max(f,stTop[0]) : 0;
    [i] while (i>0) {
        [standaloneRow,extent,i,heapCells,memOffset,op,rhs,lengthSlot,slot,f,realUse,realOutLow,spec] i = standaloneRow(
                extent[i,1],heapCells[i],memOffset[i],op[rhs[i]],lengthSlot[i],slot[rhs[i]],
                i<=f && (realUse[i] || realOutLow[spec[i]]),i);
    }
    [i] if (i) { [issue] issue(1,"macos-arm64","unsupported real arithmetic"); }
    [] return 0;
}

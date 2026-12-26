// Native reference build. One checked input shares the AMD64 parser,
// proof schedule and lane expansion. The interpreter visits the entry
// and its callees. C output requires a representable translation unit.

intent BackendScope(command:string) -> 0..2 {
    uses [CommandMode];
    ensures result==(command=="run" ? 1 : command=="emit-c" || command=="emit-header" ||
        command=="emit-module" || command=="emit-parallel" ? 2 : 0);
}
proc backendScope implements BackendScope {
    [commandMode,command] var mode = commandMode(command,4,0);
    [mode] return mode<7 ? 0 : mode==7 ? 1 : 2;
}

// Only the interpreter can evaluate real keys. Both entry conventions
// still require a fixed argument layout and stack-backed arrays.
intent BackendUse(scope:0..2, live:0..1, heap:0..1, dynamic:0..1, floating:0..1) -> string {
    uses [];
    ensures result==(scope==0 || scope==1 && live==0 ? "" :
        heap==1 ? "reference-heap" : dynamic==1 ? "reference-view" :
        scope==2 && floating==1 ? "reference-float" : "");
}
proc backendUse implements BackendUse {
    [scope,live] if (scope==0 || scope==1 && live==0) { [] return ""; }
    [heap] if (heap==1) { [] return "reference-heap"; }
    [dynamic] if (dynamic==1) { [] return "reference-view"; }
    [scope,floating] return scope==2 && floating==1 ? "reference-float" : "";
}

buffer mFlags[22];
unverified proc loadProgram(root) uses [files,read,len,mSourceAdvance,mSourceWindow,byte,issue,lex,setToken,cursor,currentToken,tokens,readWord,field,wire,integer,need,readPure,peek,error,ns,nf,pureCount,link,resolve,mProofRange,scheduled,mProofProgress,backendScope,arg,fnIndex,summarize,stTop,heapCells,body,heapResult,spec,arity,lengthName,parameterRow,backendUse,reached,realUse,realOutLow,fnName,fnLine] {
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
    [scope] if (scope==1) {
        [fnIndex,arg] var entryId = fnIndex[arg(3)];
        [entryId] if (!entryId) { [issue,arg] issue(1,"unknown-entry",arg(3)); }
        [summarize,entryId] summarize(entryId);
    }
    // readPure allocates each body and its nested blocks contiguously,
    // in definition order. Walk every statement once, including branches.
    [stTop] var point = stTop[0];
    [nf] var f = nf[0];
    [f] while (f) {
        [spec,f] var s = spec[f];
        [heapResult,s] var heap = heapResult[s]!=0;
        [point,body,f] while (body[f] && point>=body[f]) {
            [heap,heapCells,point] heap = heap || heapCells[point];
            [point] point = point-1;
        }
        [] var dynamic = 0;
        [arity,f] var j = arity[f];
        [j] while (j) {
            [j] j = j-1;
            [dynamic,lengthName,parameterRow,s,j] dynamic = dynamic || lengthName[parameterRow(s*8+j)];
        }
        [backendUse,scope,reached,f,heap,dynamic,realUse,realOutLow,s] var fault =
            backendUse(scope,reached[f]!=0,heap,dynamic,realUse[f] || realOutLow[s]);
        [fault] if (fault) { [issue,fnLine,f,fnName,fault] issue(fnLine[f],fault,fnName[f]); }
        [f] f = f-1;
    }
    [] return 0;
}

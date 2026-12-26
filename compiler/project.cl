// Keep a distinct EOF per file. All pure definitions precede the procedure
// index, even when the first file contains only an entry point or buffers.
unverified proc loadProgram(root) uses [files,lex,read,readWord,manifest,fileCount,len,issue,sourcePosition,cursor,setToken,tokens,peek,error,readPure,tails,field,wire,integer,need,ns,nf,pureCount,resolve,verify,graphProcs,checkProcs,currentToken] {
    [files,root] files[0] = root;
    [lex,read,root] lex(read(root),0,0);
    [setToken,cursor,currentToken,tokens] setToken(cursor,currentToken,0,tokens[0]);
    [] var seq = 0;
    [readWord] if (readWord("project")) {
        [manifest,root] manifest(root);
    } else {
        [readWord] if (readWord("{")) {
            [field] field("version",0);
            [wire,integer] wire[0] = integer(3);
            [wire] if (wire[0]!=1 && wire[0]!=2) { [error] error("graph-version"); }
            [need] need(",");
        }
    }
    // File 0 already holds a single input. Project members start at 1.
    // Save the unparsed tail of each file before resolving the contracts.
    [] var next = 0;
    [] var total = 0;
    [fileCount] var i = fileCount[0]!=0;
    [i,fileCount] while (i<=fileCount[0]) {
        [i] if (i) {
            [read,files,i] var src = read(files[i]);
            [total,len,src] total = total+len(src);
            [total] if (total>1048576) { [issue,sourcePosition,i] issue(sourcePosition(i,1),"limit","project bytes"); }
            [lex,src,next,i] var end = lex(src,next,i);
            [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
            [end] next = end+1;
            [peek,currentToken] if (peek(currentToken,"$string")=="project" || peek(currentToken,"$string")=="{") { [error] error("expected-source"); }
        }
        [readPure] readPure();
        [tails,i,cursor] tails[i] = cursor[0];
        [seq,wire,peek,currentToken] seq = seq || wire[0]==2 || peek(currentToken,"$string");
        [i] i = i+1;
    }
    [ns,nf,seq] if (!ns[0] && (nf[0] || !seq)) { [error] error("missing-intent"); }
    [pureCount,nf] pureCount[0] = nf[0];
    [resolve] resolve();
    [verify] verify();
    [seq] if (seq) {
        [fileCount] var j = fileCount[0]!=0;
        [j,fileCount] while (j<=fileCount[0]) {
            [setToken,cursor,currentToken,tails,j,tokens] setToken(cursor,currentToken,tails[j],tokens[tails[j]]);
            [graphProcs,wire] graphProcs(wire[0]);
            [j] j = j+1;
        }
        [wire] if (wire[0]) {
            [need] need("}");
            [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
        }
        [nf,pureCount] if (nf[0]==pureCount[0]) { [error] error("missing-procedure"); }
        [checkProcs] checkProcs();
    }
    [seq] return seq;
}

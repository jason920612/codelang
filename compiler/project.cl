// A project lists the entire source set. Resolve paths from the manifest,
// without searching directories or following transitive source imports.
// Extra project requirements apply even to a direct invocation of clc.
// Slots: strict mode, reviewed contract file, reviewed effects file.
buffer projectPolicy[3];
unverified proc memberPath(root,name,baseline) uses [len,part,issue,row,byte,capture,put,finish] {
    [len,name] var n = len(name);
    [baseline] var suffix = baseline ? ".json" : ".cl";
    [len,suffix] var width = len(suffix);
    [n,width,part,name,suffix] if (n<=width || part(name,n-width,width)!=suffix) { [issue,row,name] issue(row(),"source-path",name); }
    [] var i = 0;
    [] var start = 0;
    [i,n] while (i<n) {
        [byte,name,i] var c = byte(name,i);
        [c,i,start] if (c<32 || c==58 || c==92 || (i==start && (c==47 || c==46))) {
            [issue,row,name] issue(row(),"source-path",name);
        }
        [c] if (c==47) { [i] start = i+1; }
        [i] i = i+1;
    }
    [len,root] var prefix = len(root);
    [prefix,byte,root] while (prefix && byte(root,prefix-1)!=47 && byte(root,prefix-1)!=92) { [prefix] prefix = prefix-1; }
    [capture] capture(); [put,part,root,prefix] put(part(root,0,prefix)); [put,name] put(name);
    [finish] return finish();
}
unverified proc manifest(root) uses [projectPolicy,need,fileCount,error,memberPath,quoted,files,issue,row,take,peek] {
    [need] need("[");
    [] var more = 1;
    [more] while (more) {
        [fileCount] var i = fileCount[0]+1;
        [i] if (i>64) { [error] error("limit"); }
        [memberPath,root,quoted] var path = memberPath(root,quoted(),0);
        [] var j = 1;
        [j,i] while (j<i) {
            [files,j,path] if (files[j]==path) { [issue,row,path] issue(row(),"duplicate-source",path); }
            [j] j = j+1;
        }
        [files,i,path] files[i] = path;
        [fileCount,i] fileCount[0] = i;
        [take] more = take(",");
    }
    [need] need("]"); [need] need(";");
    [peek] while (peek()) {
        [] var fieldIndex = 0;
        [take] if (!take("strict")) {
            [take] if (take("contracts")) { [] fieldIndex = 1; }
            else {
                [take] if (!take("effects")) { [error] error("trailing-data"); }
                [] fieldIndex = 2;
            }
        }
        [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
        [projectPolicy,fieldIndex,memberPath,root,quoted] projectPolicy[fieldIndex] = fieldIndex ? memberPath(root,quoted(),1) : 1;
        [need] need(";");
    }
    [] return 0;
}

// Keep a distinct EOF per file. All pure definitions precede the procedure
// index, even when the first file contains only an entry point or buffers.
unverified proc loadProgram(root) uses [files,lex,read,take,manifest,fileCount,len,issue,sourcePosition,cursor,peek,error,readPure,tails,field,wire,natural,need,ns,nf,pureCount,resolve,verify,graphProcs,readProcs,checkProcs] {
    [files,root] files[0] = root;
    [read,root] var input = read(root);
    [lex,input] lex(input,0,0);
    [] var seq = 0;
    [take] if (take("project")) {
        [manifest,root] manifest(root);
        [] var next = 0;
        [] var total = 0;
        [] var i = 1;
        [i,fileCount] while (i<=fileCount[0]) {
            [read,files,i] var src = read(files[i]);
            [total,len,src] total = total+len(src);
            [total] if (total>1048576) { [issue,sourcePosition,i] issue(sourcePosition(i,1),"limit","project bytes"); }
            [cursor,next] cursor[0] = next;
            [lex,src,next,i] next = lex(src,next,i)+1;
            [peek] if (peek()=="project" || peek()=="{") { [error] error("expected-source"); }
            [readPure] readPure();
            [tails,i,cursor] tails[i] = cursor[0];
            [peek] if (peek()) { [] seq = 1; }
            [i] i = i+1;
        }
    } else {
        [take] if (take("{")) {
            [field] field("version");
            [wire,natural] wire[0] = natural();
            [wire] if (wire[0]!=1 && wire[0]!=2) { [error] error("graph-version"); }
            [need] need(",");
        }
        [readPure] readPure();
        [wire,peek] seq = wire[0]==2 || peek()!=0;
        [tails,cursor] tails[0] = cursor[0];
    }
    [ns,nf,seq] if (!ns[0] && (nf[0] || !seq)) { [error] error("missing-intent"); }
    [pureCount,nf] pureCount[0] = nf[0];
    [resolve] resolve();
    [verify] verify();
    [seq] if (seq) {
        [wire] if (wire[0]==2) { [graphProcs] graphProcs(); }
        else {
            [fileCount] var j = fileCount[0]!=0;
            [j,fileCount] while (j<=fileCount[0]) {
                [cursor,tails,j] cursor[0] = tails[j];
                [readProcs] readProcs();
                [j] j = j+1;
            }
        }
        [nf,pureCount] if (nf[0]==pureCount[0]) { [error] error("missing-procedure"); }
        [checkProcs] checkProcs();
    }
    [seq] return seq;
}

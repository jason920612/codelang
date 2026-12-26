// A project lists the entire source set. Resolve paths from the manifest,
// without searching directories or following transitive source imports.
// Extra project requirements apply even to a direct invocation of clc.
// Slots: strict mode, reviewed contract file, reviewed effects file.
buffer projectPolicy[3];
unverified proc memberPath(directory,name,baseline) uses [memberLength,memberStep,issue,row,byte,capture,put,finish,currentToken] {
    [memberLength,name,baseline] var n = memberLength(name,baseline);
    [] var i = 0;
    [] var first = 1;
    [i,n,first] while (i<n && first>=0) {
        [memberStep,first,byte,name,i] first = memberStep(first,byte(name,i));
        [i] i = i+1;
    }
    // An invalid extension leaves first at 1. A bad component sets -1.
    [first] if (first) { [issue,row,name,currentToken] issue(row(currentToken),"source-path",name); }
    [capture] capture(); [put,directory] put(directory); [put,name] put(name);
    [finish] return finish();
}

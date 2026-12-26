unverified proc manifest(root) uses [projectPolicy,need,len,byte,part,fileCount,error,memberPath,readWord,files,issue,row,peek,currentToken] {
    [need] need("[");
    // The caller's directory can be longer than a source string.
    // Compute it once and preserve the native path capacity.
    [len,root] var prefix = len(root);
    [prefix,byte,root] while (prefix && byte(root,prefix-1)!=47 && byte(root,prefix-1)!=92) { [prefix] prefix = prefix-1; }
    [part,root,prefix] var directory = part(root,0,prefix);
    [] var more = 1;
    [more] while (more) {
        [fileCount] var i = fileCount[0]+1;
        [i] if (i>64) { [error] error("limit"); }
        [memberPath,directory,readWord] var path = memberPath(directory,readWord(-1),0);
        [] var j = 1;
        [j,i] while (j<i) {
            [files,j,path] if (files[j]==path) { [issue,row,path,currentToken] issue(row(currentToken),"duplicate-source",path); }
            [j] j = j+1;
        }
        [files,i,path] files[i] = path;
        [fileCount,i] fileCount[0] = i;
        [readWord] more = readWord(",");
    }
    [need] need("]"); [need] need(";");
    [peek,currentToken] while (peek(currentToken,"$string")) {
        [] var fieldIndex = 0;
        [readWord] if (!readWord("strict")) {
            [readWord] if (readWord("contracts")) { [] fieldIndex = 1; }
            else {
                [readWord] if (!readWord("effects")) { [error] error("trailing-data"); }
                [] fieldIndex = 2;
            }
        }
        [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
        [projectPolicy,fieldIndex,memberPath,directory,readWord] projectPolicy[fieldIndex] = fieldIndex ? memberPath(directory,readWord(-1),1) : 1;
        [need] need(";");
    }
    [] return 0;
}

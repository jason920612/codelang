// Normalize the product once for both frontends. The type checker uses
// sorted numerator factors followed by divisors. No conversion runs at runtime.
unverified proc parseFactors(text,scaleBy,at) uses [beginFactor,factorState,factorSign,scanFactor,nameStep,byte,issue,part,insertFactor,atoms,exponent,precedes] {
    [beginFactor,factorState,factorSign,text,scaleBy] var k = beginFactor(factorState,scaleBy,factorSign(text,0,scaleBy));
    [k] while (k) {
        [scanFactor,factorState,nameStep,byte,text,k] var status = scanFactor(factorState,
            k == 2 ? -2 : nameStep(factorState[2],byte(text,factorState[3]),0));
        [status] if (status<0) {
            [issue,at,status,text] issue(at,status==-2?"unit":"unit-limit",status==-2?text:"unit");
        }
        [status] if (status) {
            [part,text,factorState] var carry = part(text,factorState[1],factorState[2]);
            [] var j = 0;
            [carry] while (carry) {
                [insertFactor,factorState,atoms,j,exponent,carry,precedes] carry = insertFactor(
                    factorState,atoms[j,1],exponent[j,1],j,carry,precedes(atoms[j],carry));
                [j] j = j+1;
            }
            [beginFactor,factorState,factorSign,text,scaleBy] k = beginFactor(factorState,0,factorSign(text,factorState[3],scaleBy));
        }
    }
    [] return 0;
}
unverified proc canonicalUnit(at) uses [factorState,countFactors,exponent,issue,capture,put,atoms,finish,factorCopies,factorPiece] {
    [] var j = 0;
    [] var total = 0;
    [j,factorState] while (j<factorState[0]) {
        [countFactors,total,exponent,j] total = countFactors(total,exponent[j]);
        [total] if (total<0) { [issue,at] issue(at,"unit-limit","unit"); }
        [j] j = j+1;
    }
    [total] if (!total) { [] return 0; }
    [capture] capture();
    [] var side = 1;
    [] var written = 0;
    [side] while (side>=-1) {
        [] j = 0;
        [j,factorState] while (j<factorState[0]) {
            [factorCopies,side,exponent,j] var times = factorCopies(exponent[j],side);
            [times] while (times>0) {
                [put,factorPiece,atoms,j,side,written] stream put(factorPiece(atoms[j],side,written));
                [] written = 1;
                [times] times = times-1;
            }
            [j] j = j+1;
        }
        [side] side = side-2;
    }
    [finish] return finish();
}
// A required graph string starts directly at the name. Optional units
// have a separator. Missing units must not clear a pending factor list.
unverified proc dimension(optional) uses [row,factorState,wire,parseFactors,readWord,need,issue,canonicalUnit,currentToken] {
    [optional,readWord,wire] if (optional && !readWord(wire[0] ? "," : "@")) { [] return 0; }
    [row,currentToken] var at = row(currentToken);
    [factorState] factorState[0] = 0;
    [wire] if (wire[0]) { [parseFactors,readWord,at] parseFactors(readWord(-1),1,at); }
    else {
        [readWord] var k = readWord("1") ? -1 : 1;
        [k] if (k<0) { [need] need("/"); }
        [] var n = 0;
        [k] while (k) {
            [n] n = n+1;
            [n] if (n>16) { [issue,at] issue(at,"unit-limit","unit"); }
            [parseFactors,readWord,k,at] parseFactors(readWord(-2),k,at);
            [readWord] k = readWord("*") ? 1 : readWord("/") ? -1 : 0;
        }
    }
    [canonicalUnit,at] var u = canonicalUnit(at);
    [u] if (!u) { [issue,at] issue(at,"unit","reduces to scalar"); }
    [u] return u;
}

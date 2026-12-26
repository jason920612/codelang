// All six outcomes are explicit. A complete empty line is not EOF.
intent InputResult(line:string, status:0..5 @InputStatus) -> string {
    uses [];
    ensures result==(status==0 ? (line=="" ? "empty" : line) :
        status==1 ? "end" : status==2 ? "partial" : status==3 ? "invalid" :
        status==4 ? "too-long" : "read-error");
}
match inputResult implements InputResult {
    [status]
    0 { [line] return line=="" ? "empty" : line; }
    1 { [] return "end"; }
    2 { [] return "partial"; }
    3 { [] return "invalid"; }
    4 { [] return "too-long"; }
    5 { [] return "read-error"; }
}

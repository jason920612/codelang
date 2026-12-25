// The checked formatter has no I/O. Only main writes the result.
intent FieldLine(key: string, value: string) -> string {
    uses [];
    requires #key <= 63 && #value <= 4031;
    ensures result == key + "=" + value + "\n" && #result == #key + 1 + #value + 1;
}

fn fieldLine implements FieldLine {
    return [key,value] = key + "=" + value + "\n";
}

unverified proc main() uses [put,fieldLine,nargs,arg] {
    [put,fieldLine,nargs,arg] stream put(fieldLine("name",nargs()>1 ? arg(1) : ""));
    [] return 0;
}

// Cut at two byte offsets. Any of the three parts can be empty.
intent Reassemble(text: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires begin <= end && end <= #text;
    ensures result == text && #result == #text && result >= text[0:begin];
}

fn reassemble implements Reassemble {
    let left [text,begin] = text[0:begin];
    let middle [text,begin,end] = text[begin:end];
    let right [text,end] = text[end:#text];
    return [left,middle,right] = left + middle + right;
}

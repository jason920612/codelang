// Both the contract and the implementation preserve byte order.
intent Join(a: string, b: string) -> string {
    uses [];
    requires #a + #b <= 4096;
    ensures result == a + b && #result == #a + #b &&
        result[0:#a] == a && result[#a:#result] == b;
}

fn join implements Join {
    return [a,b] = a + b;
}

// The byte at the join boundary belongs to the right operand.
intent AtBoundary(a: string, b: string) -> 1..255 {
    uses [Join];
    requires #a + #b <= 4096 && #b > 0;
    ensures result == b[0];
}

fn atBoundary implements AtBoundary {
    let text [a,b,join] = join(a,b);
    return [text,a] = text[#a];
}

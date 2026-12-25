// The prefix and suffix each occupy one byte. Check both intermediate
// joins before using the sum of their widths in the public contract.
intent Label(name: string) -> string {
    uses [];
    requires #name <= 4094;
    ensures result == "[" + name + "]" &&
        #result == #name + 2 && #result > #name + 1 &&
        result[0] == 91 && result[#result-1] == 93 &&
        result[1:#result-1] == name;
}

fn label implements Label {
    return [name] = "[" + name + "]";
}

// Recover the original bytes using only the public contract of label.
intent RoundTrip(name: string) -> string {
    uses [Label];
    requires #name <= 4094;
    ensures result == name;
}

fn roundTrip implements RoundTrip {
    let wrapped [label,name] = label(name);
    return [wrapped] = wrapped[1:#wrapped-1];
}

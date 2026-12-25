// The prefix and suffix each occupy one byte. Check both intermediate
// joins before using the sum of their widths in the public contract.
intent Label(name: string) -> string {
    uses [];
    requires #name <= 4094;
    ensures result == "[" + name + "]" &&
        #result == #name + 2 && #result > #name + 1;
}

fn label implements Label {
    return [name] = "[" + name + "]";
}

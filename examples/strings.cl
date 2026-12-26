intent Welcome(name: string) -> string {
    uses [];
    ensures result == (name == "" ? "Guest" : name);
}

fn welcome implements Welcome {
    return [name] = name == "" ? "Guest" : name;
}

intent Display(name: string, fallback: string) -> string {
    uses [];
    requires fallback != "";
    ensures result == (name == "" ? fallback : name);
}

proc display implements Display {
    [name] var label: string = name;
    [label] if (label == "") {
        [fallback] label = fallback;
    }
    [label] return label;
}

intent Matches(left: string, right: string) -> 0..1 {
    uses [];
    ensures result == (left == right ? 1 : 0);
}

fn matches implements Matches {
    return [left, right] = left != right ? 0 : 1;
}

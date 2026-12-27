// Function and binding names have passed the identifier checks. A selector
// other than --locals must have matched a binding before we emit the header.
intent TraceHeader(name: string, selector: string, skipped: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #selector > 0 && #selector <= 63;
    ensures result == "{\"function\":\"" + name + "\",\"variable\":" +
        (selector == "--locals" ? "null" : "\"" + selector + "\"") +
        ",\"unverified\":" + (skipped == 1 ? "true" : "false") + ",\"bindings\":[";
}
proc traceHeader implements TraceHeader {
    [name,selector,skipped] return "{\"function\":\"" + name + "\",\"variable\":" +
        (selector == "--locals" ? "null" : "\"" + selector + "\"") +
        ",\"unverified\":" + (skipped == 1 ? "true" : "false") + ",\"bindings\":[";
}

// TraceKind returns a fixed label. File paths still use showLocation.
intent TraceFields(name: string, kind: string) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #kind > 0 && #kind <= 16;
    ensures result == ",\"name\":\"" + name + "\",\"kind\":\"" + kind + "\",\"location\":";
}
proc traceFields implements TraceFields {
    [name,kind] return ",\"name\":\"" + name + "\",\"kind\":\"" + kind + "\",\"location\":";
}

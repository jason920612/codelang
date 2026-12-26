// Keep the choice of label independent of numeric formatting. An
// explicit exemption takes precedence over a relational result.
intent ReportHead(name: string, rule: string, skipped: 0..1, relationOnly: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #rule > 0 && #rule <= 63;
    ensures result == (skipped == 1 ? "EXEMPT " : relationOnly == 1 ? "RELATION " : "VERIFIED ") +
        name + " implements " + rule + " (";
}
proc reportHead implements ReportHead {
    [skipped,relationOnly,name,rule] return
        (skipped == 1 ? "EXEMPT " : relationOnly == 1 ? "RELATION " : "VERIFIED ") +
        name + " implements " + rule + " (";
}

// Start a direct-effect record with the function's declared identity.
// A raw record opens its argument list. Contracted views report the
// total input cells before any writable names.
intent EffectHead(name: string, mode: 2..3, rule: 0..1024, skipped: 0..1, cells: 0..1024) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (mode == 3 ? ",\"directEffects\":" : "") + "{\"name\":\"" + name +
        "\",\"unverified\":" + (rule == 0 || skipped == 1 ? "true" : "false") +
        (rule == 0 ? ",\"args\":[" : cells == 0 ? "" : ",\"inputCells\":");
}
proc effectHead implements EffectHead {
    [mode,name,rule,skipped,cells] return (mode == 3 ? ",\"directEffects\":" : "") + "{\"name\":\"" + name +
        "\",\"unverified\":" + (rule == 0 || skipped == 1 ? "true" : "false") +
        (rule == 0 ? ",\"args\":[" : cells == 0 ? "" : ",\"inputCells\":");
}

intent ReportPaths<i64>(digits: string, pathsDone: 1..1024, divided: 0..65535) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (digits[1:1+pathsDone/1000] + digits[pathsDone/100%10:pathsDone/100%10+(pathsDone+924)/1024] +
        digits[pathsDone/10%10:pathsDone/10%10+(pathsDone+1014)/1024] + digits[pathsDone%10:pathsDone%10+1]) +
        (pathsDone == 1 ? " symbolic path" : " symbolic paths") +
        (divided != 0 ? ", checked split" : "") + ")\n";
}
proc reportPaths implements ReportPaths {
    [pathsDone] var word: string = pathsDone == 1 ? " symbolic path" : " symbolic paths";
    [widthText,digits,pathsDone,word,divided] return widthText(digits,pathsDone) + word +
        (divided != 0 ? ", checked split" : "") + ")\n";
}

// A program with a raw tail always has a procedure, but may have no buffers.
intent RawSummary<i64>(digits: string, raw: 0..1024, buffers: 0..512, mode: 0..3) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (mode == 3 ? "]}" : mode == 1 ? "\n]}\n" : mode != 2 || raw == 0 ? "" :
        "EXEMPT " + (digits[1:1+raw/1000] + digits[raw/100%10:raw/100%10+(raw+924)/1024] +
        digits[raw/10%10:raw/10%10+(raw+1014)/1024] + digits[raw%10:raw%10+1]) +
        " procedures, " + (digits[buffers/100:buffers/100+(buffers+924)/1024] +
        digits[buffers/10%10:buffers/10%10+(buffers+1014)/1024] + digits[buffers%10:buffers%10+1]) +
        " buffers; dependencies checked\n");
}
proc rawSummary implements RawSummary {
    [mode] if (mode == 3) { [] return "]}"; }
    [mode] if (mode == 1) { [] return "\n]}\n"; }
    [mode,raw] if (mode != 2 || raw == 0) { [] return ""; }
    [widthText,digits,raw,buffers] return "EXEMPT " + widthText(digits,raw) + " procedures, " +
        widthText(digits,buffers) + " buffers; dependencies checked\n";
}

// The parser accepts only identifier bytes in a buffer name.
intent BufferLabel(name: string, index: 1..512, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (json == 1 ? (index > 1 ? ",[\"" : "[\"") + name + "\"," :
        "buffer " + name + "[") && #result <= 71;
}
proc bufferLabel implements BufferLabel {
    [json] if (json == 0) { [name] return "buffer " + name + "["; }
    [index,name] return (index > 1 ? ",[\"" : "[\"") + name + "\",";
}

// These four words unconditionally start a statement in the source
// reader. A call or assignment to a name like this needs parentheses.
intent GroupHead(name: string) -> 0..1 {
    uses [];
    ensures result == (name == "if" || name == "while" || name == "var" || name == "return" ? 1 : 0);
}
proc groupHead implements GroupHead {
    [name] if (name == "var" || name == "return") { [] return 1; }
    [name] return name == "if" || name == "while" ? 1 : 0;
}

// Source uses spaces and grouping. Both JSON modes preserve the action
// tag and variable name. Identifiers have already passed the name check.
intent StatementHead(kind: string, name: string, mode: 0..2, grouped: 0..1) -> string {
    uses [];
    requires #kind > 0 && #kind <= 7 && #name <= 63;
    ensures result == (mode != 0 ? (kind == "var" ? ",\"var\",\"" + name + "\"," : ",\"" + kind + "\",") :
        kind == "set" || kind == "do" ? (grouped == 1 ? " (" : " ") :
        kind == "var" ? " var " + name :
        " " + kind + (kind == "if" || kind == "while" ? " (" : " "));
}
fn statementHead implements StatementHead {
    return [mode,kind,name,grouped] = mode != 0 ? (kind == "var" ? ",\"var\",\"" + name + "\"," : ",\"" + kind + "\",") :
        kind == "set" || kind == "do" ? (grouped == 1 ? " (" : " ") :
        kind == "var" ? " var " + name :
        " " + kind + (kind == "if" || kind == "while" ? " (" : " ");
}

intent ProofHead(json: 0..1, position: 0..1) -> string {
    uses [];
    ensures result == (json == 1 ? (position == 0 ? "[" : ",") :
        position == 0 ? "invariant " : "; decreases ");
}
proc proofHead implements ProofHead {
    [position] if (position == 0) { [json] return json == 1 ? "[" : "invariant "; }
    [json] return json == 1 ? "," : "; decreases ";
}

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

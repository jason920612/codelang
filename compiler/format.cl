// Accept only a non-exempt, single-result string contract. Zero is
// the missing-function sentinel. Raw procedures follow the checked set.
intent StreamTarget(callee: 0..1024, limit: 0..1024, skipped: 0..1,
                    relationOnly: 0..1, textResult: 0..1) -> 0..1 {
    uses [];
    ensures result == (callee > 0 && callee <= limit && skipped == 0 &&
        relationOnly == 0 && textResult == 1 ? 1 : 0);
}
proc streamTarget implements StreamTarget {
    [callee,limit] if (callee == 0 || callee > limit) { [] return 0; }
    [skipped,relationOnly,textResult] return skipped == 1 || relationOnly == 1 ? 0 : textResult;
}

// All fragments are compiler literals. The name has already passed
// the source or graph identifier check. Keep both components intact.
intent CName(prefix: string, name: string) -> string {
    uses [];
    requires #prefix <= 12 && #name > 0 && #name <= 63;
    ensures result == prefix + name && #result == #prefix + #name && #result <= 75 &&
        result[0:#prefix] == prefix && result[#prefix:#result] == name;
}
proc cname implements CName {
    [prefix,name] return prefix + name;
}

// Statement indentation covers the outer level plus at most 48
// nested blocks. Beyond eight levels add only one space per level.
intent Indent(depth: 0..49) -> 0..73 {
    uses [];
    ensures result == (depth <= 8 ? 4 * depth : 32 + (depth - 8));
}
proc indent implements Indent {
    [depth] if (depth > 8) { [depth] return depth + 24; }
    [depth] return depth * 4;
}

// A single module can expose up to eight array parameters. The
// spelling is shared by declarations, signatures and returned arrays.
intent ArgType(name: string, position: 0..7) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == "struct cl_arg_" + name +
        (position == 0 ? "_0" : position == 1 ? "_1" : position == 2 ? "_2" :
         position == 3 ? "_3" : position == 4 ? "_4" : position == 5 ? "_5" :
         position == 6 ? "_6" : "_7") && #result == 14 + #name + 2 && #result <= 79;
}
proc argType implements ArgType {
    [name,position] return "struct cl_arg_" + name + (position < 4 ?
        (position < 2 ? (position == 0 ? "_0" : "_1") : (position == 2 ? "_2" : "_3")) :
        (position < 6 ? (position == 4 ? "_4" : "_5") : (position == 6 ? "_6" : "_7")));
}

// -1 permits a direct source byte. All other bytes are escaped with
// exactly three octal digits so a following digit cannot extend them.
intent LiteralDigit(c: 1..255, place: 0..2) -> -1..7 {
    uses [];
    ensures result == (c < 32 || c >= 127 || c == 34 || c == 63 || c == 92 ?
        (place == 0 ? c / 64 : place == 1 ? c / 8 % 8 : c % 8) : -1);
}
proc literalDigit implements LiteralDigit {
    [c] if (c >= 32 && c <= 126 && c != 34 && c != 63 && c != 92) { [] return -1; }
    [place] if (place == 0) { [c] return c / 64; }
    [c,place] return place == 2 ? c % 8 : c / 8 % 8;
}

// Sixteen 63-byte names and their separators, with a leading 1 if
// all factors are in the denominator. Canonical names need no escaping.
intent ShowUnit(unit: string, json: 0..1) -> string {
    uses [];
    requires #unit <= 1025;
    ensures result == (#unit == 0 ? "" : json == 1 ? ",\"" + unit + "\"" : " @" + unit) &&
        #result == (#unit == 0 ? 0 : #unit + (json == 1 ? 3 : 2));
}
proc showUnit implements ShowUnit {
    [unit] if (#unit == 0) { [] return ""; }
    [json] if (json == 1) { [unit] return ",\"" + unit + "\""; }
    [unit] return " @" + unit;
}

// Canonical decimal width shared by C slice guards and array views.
intent WidthText<i64>(digits: string, width: 1..1024) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == (width < 1000 ? "" : digits[width/1000:width/1000+1]) +
        (width < 100 ? "" : digits[width/100%10:width/100%10+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1] &&
        #result >= 1 && #result <= 4;
}
proc widthText implements WidthText {
    [digits,width] return (width < 1000 ? "" : digits[width/1000:width/1000+1]) +
        (width < 100 ? "" : digits[width/100%10:width/100%10+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1];
}

// Source (0) and contract JSON (1) retain units. The C body key (2)
// needs only an array's width. Scalars have no suffix in any mode.
intent ShowView<i64>(digits: string, width: 0..1024, unit: string, mode: 0..2) -> string {
    uses [WidthText,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025;
    ensures result == (width == 0 ? "" :
        (mode == 0 ? "[" : ",[") + ((width < 1000 ? "" : digits[width/1000:width/1000+1]) +
        (width < 100 ? "" : digits[width/100%10:width/100%10+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1]) +
        (mode == 2 || #unit == 0 ? "" : mode == 1 ? ",\"" + unit + "\"" : " @" + unit) + "]") &&
        #result <= 1035;
}
proc showView implements ShowView {
    [width] if (width == 0) { [] return ""; }
    [width,mode,unit] if (width == 1 && (mode == 2 || #unit == 0)) {
        [mode] return mode == 0 ? "[1]" : ",[1]";
    }
    [digits,width,widthText] var decimal: string = widthText(digits,width);
    [mode] if (mode == 2) { [decimal] return ",[" + decimal + "]"; }
    [decimal,mode,showUnit,unit] return (mode == 0 ? "[" : ",[") + decimal + showUnit(unit,mode) + "]";
}

// The command has already passed option processing and preview expansion.
intent Listing(command: string) -> 0..1 {
    uses [];
    ensures result == (command == "check" || command == "diagnose" || command == "contracts" ||
        command == "effects" || command == "source" || command == "graph" ? 1 : 0);
}
proc listing implements Listing {
    [command] return command == "check" || command == "diagnose" || command == "contracts" ||
        command == "effects" || command == "source" || command == "graph" ? 1 : 0;
}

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

intent ReportPaths<i64>(digits: string, pathsDone: 1..1024, divided: 0..65535) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == ((pathsDone < 1000 ? "" : digits[pathsDone/1000:pathsDone/1000+1]) +
        (pathsDone < 100 ? "" : digits[pathsDone/100%10:pathsDone/100%10+1]) +
        (pathsDone < 10 ? "" : digits[pathsDone/10%10:pathsDone/10%10+1]) + digits[pathsDone%10:pathsDone%10+1]) +
        (pathsDone == 1 ? " symbolic path" : " symbolic paths") +
        (divided != 0 ? ", checked split" : "") + ")\n";
}
proc reportPaths implements ReportPaths {
    [pathsDone] var word: string = pathsDone == 1 ? " symbolic path" : " symbolic paths";
    [widthText,digits,pathsDone,word,divided] return widthText(digits,pathsDone) + word +
        (divided != 0 ? ", checked split" : "") + ")\n";
}

// A program with a raw tail always has a procedure, but may have no buffers.
intent RawSummary<i64>(digits: string, raw: 1..1024, buffers: 0..512) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == "EXEMPT " + ((raw < 1000 ? "" : digits[raw/1000:raw/1000+1]) +
        (raw < 100 ? "" : digits[raw/100%10:raw/100%10+1]) +
        (raw < 10 ? "" : digits[raw/10%10:raw/10%10+1]) + digits[raw%10:raw%10+1]) +
        " procedures, " + ((buffers < 1000 ? "" : digits[buffers/1000:buffers/1000+1]) +
        (buffers < 100 ? "" : digits[buffers/100%10:buffers/100%10+1]) +
        (buffers < 10 ? "" : digits[buffers/10%10:buffers/10%10+1]) + digits[buffers%10:buffers%10+1]) +
        " buffers; dependencies checked\n";
}
proc rawSummary implements RawSummary {
    [widthText,digits,raw] var countText: string = widthText(digits,raw);
    [widthText,digits,buffers] var amount: string = buffers == 0 ? "0" : widthText(digits,buffers);
    [countText,amount] return "EXEMPT " + countText + " procedures, " + amount + " buffers; dependencies checked\n";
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
    ensures result == (mode != 0 ? ",\"" + kind + "\"," + (kind == "var" ? "\"" + name + "\"," : "") :
        kind == "set" || kind == "do" ? (grouped == 1 ? " (" : " ") :
        kind == "var" ? " var " + name :
        " " + kind + (kind == "if" || kind == "while" ? " (" : " "));
}
fn statementHead implements StatementHead {
    return [mode,kind,name,grouped] = mode != 0 ? ",\"" + kind + "\"," + (kind == "var" ? "\"" + name + "\"," : "") :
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

intent SignatureHead(name: string, countArgs: 0..8, exported: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (exported == 1 ? "struct cl_result_" + name + " cl_api_" + name :
        "static V z_" + name) + (countArgs == 0 ? "(void" : "(");
}
proc signatureHead implements SignatureHead {
    [name,countArgs,exported] return (exported == 0 ? "static V z_" + name :
        "struct cl_result_" + name + " cl_api_" + name) + (countArgs == 0 ? "(void" : "(");
}

intent ModuleArgument(name: string, position: 0..7, width: 0..1024, asText: 0..1) -> string {
    uses [ArgType];
    requires #name > 0 && #name <= 63;
    ensures result == (width == 0 ? (asText == 1 ? "struct cl_string input" : "long long v") :
        "struct cl_arg_" + name +
        (position == 0 ? "_0" : position == 1 ? "_1" : position == 2 ? "_2" :
         position == 3 ? "_3" : position == 4 ? "_4" : position == 5 ? "_5" :
         position == 6 ? "_6" : "_7") + " input");
}
proc moduleArgument implements ModuleArgument {
    [width] if (width > 0) { [argType,name,position] return argType(name,position) + " input"; }
    [asText] return asText == 1 ? "struct cl_string input" : "long long v";
}

// Source, graph and proof records share one scheduled implementation.
intent ImplementationHead(name: string, rule: string, skipped: 0..1, block: 0..1, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #rule > 0 && #rule <= 63;
    ensures result == (json == 1 ? (block == 1 ? ",\"body\":" : ",\"nodes\":[") :
        (skipped == 1 ? "unverified " : "") + (block == 1 ? "proc " : "fn ") +
        name + " implements " + rule + (block == 1 ? " " : " {\n"));
}
proc implementationHead implements ImplementationHead {
    [json] if (json == 1) { [block] return block == 1 ? ",\"body\":" : ",\"nodes\":["; }
    [skipped,block,name,rule] return (skipped == 1 ? "unverified " : "") +
        (block == 1 ? "proc " : "fn ") + name + " implements " + rule + (block == 1 ? " " : " {\n");
}

// The scheduler places the result last. JSON preserves every node ID.
intent NodeHead(name: string, unit: string, position: 0..31, nodes: 1..32, json: 0..1) -> string {
    uses [ShowUnit];
    requires #name > 0 && #name <= 63 && #unit <= 1025 && position < nodes;
    ensures result == (json == 1 ?
        (position == 0 ? "{\"id\":\"" : ",{\"id\":\"") + name + "\"" +
        (#unit == 0 ? "" : ",\"unit\":\"" + unit + "\"") + ",\"depends\":" :
        position + 1 == nodes ? "    return " : "    let " + name + (#unit == 0 ? "" : " @" + unit) + " ");
}
proc nodeHead implements NodeHead {
    [json] if (json == 1) {
        [position,name,unit] return (position == 0 ? "{\"id\":\"" : ",{\"id\":\"") + name + "\"" +
            (#unit == 0 ? "" : ",\"unit\":\"" + unit + "\"") + ",\"depends\":";
    }
    [position,nodes] if (position + 1 == nodes) { [] return "    return "; }
    [name,showUnit,unit] return "    let " + name + showUnit(unit,0) + " ";
}

intent SplitHead(name: string, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (json == 1 ? ",\"split\":[\"" + name + "\"," : "    proof { split " + name + " at ");
}
proc splitHead implements SplitHead {
    [json] if (json == 0) { [name] return "    proof { split " + name + " at "; }
    [name] return ",\"split\":[\"" + name + "\",";
}

// Contract headings use validated identifiers and a fixed arithmetic tag.
intent ContractHead(name: string, rule: string, isWide: 0..1, skipped: 0..1, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #rule > 0 && #rule <= 63;
    ensures result == (json == 1 ?
        "{\"fn\":\"" + name + "\",\"intent\":\"" + rule + "\"" +
        (isWide == 1 ? ",\"arithmetic\":\"i64\"" : "") +
        ",\"unverified\":" + (skipped == 1 ? "true" : "false") :
        "intent " + rule + (isWide == 1 ? "<i64>(" : "("));
}
proc contractHead implements ContractHead {
    [json] if (json == 0) { [rule,isWide] return "intent " + rule + (isWide == 1 ? "<i64>(" : "("); }
    [name,rule,isWide,skipped] return "{\"fn\":\"" + name + "\",\"intent\":\"" + rule + "\"" +
        (isWide == 1 ? ",\"arithmetic\":\"i64\"" : "") +
        ",\"unverified\":" + (skipped == 1 ? "true" : "false");
}

intent RawHead(name: string, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (json == 1 ? "{\"unverified\":true,\"proc\":\"" + name + "\",\"args\":[" :
        "\nunverified proc " + name + "(");
}
proc rawHead implements RawHead {
    [json] if (json == 1) { [name] return "{\"unverified\":true,\"proc\":\"" + name + "\",\"args\":["; }
    [name] return "\nunverified proc " + name + "(";
}

intent ArgumentLabel(name: string, position: 0..7, hasType: 0..1, json: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (position == 0 ? "" : hasType == 1 && json == 0 ? ", " : ",") +
        (json == 0 ? name : hasType == 1 ? "[\"" + name + "\",[" : "\"" + name + "\"");
}
proc argumentLabel implements ArgumentLabel {
    [position,hasType,json] var prefix: string = position == 0 ? "" : hasType == 1 && json == 0 ? ", " : ",";
    [json] if (json == 0) { [prefix,name] return prefix + name; }
    [hasType,prefix,name] return prefix + (hasType == 1 ? "[\"" + name + "\",[" : "\"" + name + "\"");
}

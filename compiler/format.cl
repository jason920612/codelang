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
intent ArgType(name: string, position: 0..7, digits: string) -> string {
    uses [];
    requires digits == "0123456789" && #name > 0 && #name <= 63;
    ensures result == "struct cl_arg_" + name + "_" + digits[position:position+1] &&
        #result == 14 + #name + 2 && #result <= 79;
}
proc argType implements ArgType {
    [name,position,digits] return "struct cl_arg_" + name + "_" + digits[position:position+1];
}

// Keep printable ASCII except for C delimiters and possible trigraphs.
// A zero byte marks the end of the last literal span.
intent LiteralCode(c: 0..255) -> -1..255 {
    uses [];
    ensures result == (c < 32 || c >= 127 || c == 34 || c == 63 || c == 92 ? c : -1);
}
proc literalCode implements LiteralCode {
    [c] return c >= 32 && c <= 126 && c != 34 && c != 63 && c != 92 ? -1 : c;
}

// NUL closes the literal. Every other boundary takes exactly three
// octal digits so the next byte cannot extend the escape.
intent LiteralEnd(c: 0..255, digits: string) -> string {
    uses [];
    requires digits == "01234567";
    ensures result == (c == 0 ? "\"" : "\\" + digits[c/64:c/64+1] +
        digits[c/8%8:c/8%8+1] + digits[c%8:c%8+1]) && #result == (c == 0 ? 1 : 4);
}
proc literalEnd implements LiteralEnd {
    [c] if (c == 0) { [] return "\""; }
    [digits,c] return "\\" + digits[c/64:c/64+1] + digits[c/8%8:c/8%8+1] + digits[c%8:c%8+1];
}

// Stream the original bytes without allocating an interned substring.
intent LiteralRun(text: string, first: 0..4095, end: 1..4096) -> string {
    uses [];
    requires first < end && end <= #text;
    ensures result == text[first:end] && #result == end-first;
}
proc literalRun implements LiteralRun {
    [text,first,end] return text[first:end];
}

// Source and C calls share their argument list. Only C prefixes the name.
intent CallHead(name: string, native: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (native == 1 ? "f_" : "") + name + "(" && #result <= 66;
}
proc callHead implements CallHead {
    [native,name] return (native == 1 ? "f_" : "") + name + "(";
}

// Emit the infix operator, or compare the signed string-order result with zero.
intent OperatorText(kind: string, comparison: 0..1) -> string {
    uses [];
    requires #kind > 0 && #kind <= 2;
    ensures result == (comparison == 1 ? ")" + kind + "0)" :
        kind == "?:" ? " ? " : " " + kind + " ") && #result <= 5;
}
proc operatorText implements OperatorText {
    [comparison,kind] return comparison == 1 ? ")" + kind + "0)" :
        kind == "?:" ? " ? " : " " + kind + " ";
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

// For 0 <= n <= 1024, (n + 1024 - place) / 1024 is exactly n >= place.
// A zero-length slice drops a leading digit. The thousands digit, if
// present, is always 1. The implementation still branches on the width.
intent WidthText<i64>(digits: string, width: 0..1024) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1] &&
        #result >= 1 && #result <= 4;
}
proc widthText implements WidthText {
    [digits,width] return (width < 100 ? "" : width >= 1000 ? "10" : digits[width/100:width/100+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1];
}

// Source (0) and contract JSON (1) retain units for arrays.
intent ShowView<i64>(digits: string, width: 0..1024, unit: string, mode: 0..1) -> string {
    uses [WidthText,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025;
    ensures result == (width == 0 ? "" :
        (mode == 0 ? "[" : ",[") + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (#unit == 0 ? "" : mode == 1 ? ",\"" + unit + "\"" : " @" + unit) + "]") &&
        #result <= 1035;
}
proc showView implements ShowView {
    [width] if (width == 0) { [] return ""; }
    [width,unit] if (width == 1 && #unit == 0) {
        [mode] return mode == 0 ? "[1]" : ",[1]";
    }
    [digits,width,widthText] var decimal: string = widthText(digits,width);
    [decimal,mode,showUnit,unit] return (mode == 0 ? "[" : ",[") + decimal + showUnit(unit,mode) + "]";
}

// The C cache and the exported layout both ignore proof-only units.
// A module lists writable positions separately, ahead of the parameters.
intent LayoutKey<i64>(digits: string, width: 0..1024, asText: 0..1, writes: 0..16, exported: 0..1) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (exported == 1 ? "" :
        (asText == 1 ? "t" : "") + (writes > 0 ? "!" : "")) +
        (exported == 1 && asText == 1 ? "_t" :
        exported == 0 && width == 0 ? "" :
        (exported == 1 ? "_" : ",[") +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (exported == 1 ? "" : "]")) &&
        #result <= 9;
}
proc layoutKey implements LayoutKey {
    [exported] if (exported == 1) {
        [asText,digits,width,widthText] return asText == 1 ? "_t" : "_" + widthText(digits,width);
    }
    [asText,writes] var tags: string = (asText == 1 ? "t" : "") + (writes == 0 ? "" : "!");
    [width] if (width == 0) { [tags] return tags; }
    [tags,digits,width,widthText] return tags + (",[" + widthText(digits,width) + "]");
}

// Read suffixes from right to left. A run separator (-1) consumes
// one word and stops. Invalid options (-2) never reach the cache.
intent OptionMode(argc: 4..2147483647, flag: string, endRun: 0..1, strictFlag: 0..1,
                  value: 0..65535, preview: 0..1, flags[4]: 0..65535) -> -2..4 {
    uses [];
    ensures result == (endRun == 1 ? -1 : strictFlag == 1 ? 1 : argc < 5 ? 0 :
        flag == "--incremental" ? (value == 0 || flags[1] != 0 || preview == 1 ? -2 : 2) :
        flag == "--require-contracts" ? (value == 0 || flags[2] != 0 ? -2 : 3) :
        flag == "--require-effects" ? (value == 0 || flags[3] != 0 ? -2 : 4) : 0);
}
proc optionMode implements OptionMode {
    [endRun] if (endRun == 1) { [] return -1; }
    [strictFlag] if (strictFlag == 1) { [] return 1; }
    [argc] if (argc < 5) { [] return 0; }
    [flag] if (flag == "--incremental") { [value,flags,preview] return value != 0 && flags[1] == 0 && preview == 0 ? 2 : -2; }
    [flag] if (flag == "--require-contracts") { [value,flags] return value != 0 && flags[2] == 0 ? 3 : -2; }
    [flag] if (flag == "--require-effects") { [value,flags] return value != 0 && flags[3] == 0 ? 4 : -2; }
    [] return 0;
}

// Layouts 0 through 3 go directly to reportProcs, followed by contracts
// and diagnostics. Context is 6, run is 7, C and module outputs are 8..11.
intent CommandMode(command: string, argc: 3..2147483647, links: 0..1) -> -1..11 {
    uses [];
    ensures result == (command == "context" ?
        (argc == 4 || argc == 5 || (argc == 3 && links == 1) ? 6 : -1) :
        command == "run" ? (argc >= 4 ? 7 : -1) :
        argc == 4 ? (command == "emit-c" ? 8 : command == "emit-module" ? 9 :
            command == "emit-header" ? 10 : command == "emit-parallel" ? 11 : -1) :
        argc != 3 ? -1 : command == "source" ? 0 : command == "graph" ? 1 :
        command == "check" ? 2 : command == "effects" || command == "preview-effects" ? 3 :
        command == "contracts" || command == "preview-contracts" ? 4 : command == "diagnose" ? 5 : -1);
}
proc commandMode implements CommandMode {
    [command] if (command == "context") {
        [argc,links] return argc == 4 || argc == 5 || (links == 1 && argc == 3) ? 6 : -1;
    }
    [command] if (command == "run") { [argc] return argc < 4 ? -1 : 7; }
    [argc] if (argc == 4) {
        [command] return command == "emit-c" ? 8 : command == "emit-module" ? 9 :
            command == "emit-header" ? 10 : command == "emit-parallel" ? 11 : -1;
    }
    [argc] if (argc != 3) { [] return -1; }
    [command] if (command == "check") { [] return 2; }
    [command] if (command == "graph") { [] return 1; }
    [command] if (command == "source") { [] return 0; }
    [command] if (command == "diagnose") { [] return 5; }
    [command] if (command == "effects" || command == "preview-effects") { [] return 3; }
    [command] if (command == "contracts" || command == "preview-contracts") { [] return 4; }
    [] return -1;
}

// The last --links was removed from argc. Keep handles rather than
// copying positional words through the checked 4096-byte string boundary.
intent ContextMode(argc: 3..5, links: 0..1, owner: 0..65535, selectorId: 0..65535,
                   allNames: 1..65535, withLinks: 1..65535) -> -1..2 {
    uses [];
    ensures result == (links == 1 ? (argc == 3 ? 2 :
        owner == allNames || owner == withLinks || (argc == 5 && (selectorId == allNames || selectorId == withLinks)) ? -1 : 1) :
        argc == 5 ? 1 : argc == 4 ? (owner == allNames ? 2 : 0) : -1);
}
proc contextMode implements ContextMode {
    [links] if (links == 1) {
        [argc] if (argc == 3) { [] return 2; }
        [owner,allNames,withLinks] if (owner == allNames || owner == withLinks) { [] return -1; }
        [argc,selectorId,allNames,withLinks] return argc == 5 && (selectorId == allNames || selectorId == withLinks) ? -1 : 1;
    }
    [argc] if (argc == 4) { [owner,allNames] return owner == allNames ? 2 : 0; }
    [argc] return argc == 5 ? 1 : -1;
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

// The result starts with a failure status. Keep one zero initializer per
// writable parameter in addition to the returned value.
intent ResultDeclaration(name: string, asText: 0..1, writes: 0..8, fill: string) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && fill == ", {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}, {{0}}";
    ensures result == " {\n    struct cl_result_" + name +
        (asText == 1 ? " r = {1, {{0}}" : " r = {1, 0") + fill[0:writes*7] + "};\n";
}
proc resultDeclaration implements ResultDeclaration {
    [name,asText,fill,writes] return " {\n    struct cl_result_" + name +
        (asText == 1 ? " r = {1, {{0}}" : " r = {1, 0") + fill[0:7*writes] + "};\n";
}

intent RuntimeEntry(name: string) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == "int main(int n,char **a){cl_ac=n;cl_av=a;V r=z_" + name +
        "();return fflush(stdout)||ferror(stdout)?2:(int)r;}\n";
}
proc runtimeEntry implements RuntimeEntry {
    [name] return "int main(int n,char **a){cl_ac=n;cl_av=a;V r=z_" + name +
        "();return fflush(stdout)||ferror(stdout)?2:(int)r;}\n";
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

intent FunctionHead(name: string, skipped: 0..1, asText: 0..1, countArgs: 0..8) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (skipped == 1 ? "/* unverified */\n" : "") +
        (asText == 1 ? "static struct cl_string f_" : "static long long f_") +
        name + (countArgs == 0 ? "(void" : "(");
}
proc functionHead implements FunctionHead {
    [name,skipped,asText,countArgs] return (skipped == 1 ? "/* unverified */\n" : "") +
        (asText == 1 ? "static struct cl_string f_" : "static long long f_") +
        name + (countArgs == 0 ? "(void" : "(");
}

// Modes 0/1 start serial/parallel bindings. Modes 2/3 end the final/intermediate
// binding. Only an intermediate string needs a data alias. Mode 4 returns the result.
// Only the unpadded procedure alias has mode / 5 == 1. It requires
// a string and can use all 64 slots instead of 8 parameters + 32 nodes.
intent BindingText(digits: string, position: 0..63, asText: 0..1, mode: 0..5) -> string {
    uses [WidthText];
    requires digits == "0123456789" && position <= 39 + 24 * (mode / 5) && asText >= mode / 5;
    ensures result == (mode == 2 || (mode == 3 && asText == 0) ? ";\n" :
        (mode < 2 ? (asText == 1 ? "    struct cl_string s" : "    long long v") :
        mode == 4 ? (asText == 1 ? "    return s" : "    return v") :
        (mode == 5 ? ";\nconst char *v" : ";\n    const char *v") +
        (digits[position/10:position/10+(position+1014)/1024] + digits[position%10:position%10+1]) + (mode == 5 ? "=s" : " = s")) +
        (digits[position/10:position/10+(position+1014)/1024] + digits[position%10:position%10+1]) +
        (mode == 4 ? ";\n}\n" : mode >= 3 ? ".data;\n" : mode == 0 ? " = " : ""));
}
proc bindingText implements BindingText {
    [mode,asText] if (mode == 2 || (mode == 3 && asText == 0)) { [] return ";\n"; }
    [widthText,digits,position] var index: string = widthText(digits,position);
    [mode] if (mode < 2) {
        [asText,index,mode] return (asText == 1 ? "    struct cl_string s" : "    long long v") + index +
            (mode == 0 ? " = " : "");
    }
    [mode] if (mode == 4) {
        [asText,index] return (asText == 1 ? "    return s" : "    return v") + index + ";\n}\n";
    }
    [mode] if (mode == 5) {
        [index] return ";\nconst char *v" + index + "=s" + index + ".data;\n";
    }
    [index] return ";\n    const char *v" + index + " = s" + index + ".data;\n";
}

// Keep the two independent storage bounds in separate proofs.
intent TempDeclaration(digits: string, words: 0..64) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == "{" + (words == 0 ? "" : "V t[" +
        (digits[words/10:words/10+(words+1014)/1024] + digits[words%10:words%10+1]) + "];");
}
proc tempDeclaration implements TempDeclaration {
    [digits,words,widthText] return "{" + (words == 0 ? "" : "V t[" + widthText(digits,words) + "];");
}

// For each place p, (literals + (65536 - p)) / 65536 is exactly
// the span length, zero before p and one from p through 65535.
intent LiteralDeclaration(digits: string, literals: 0..65535) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == (literals == 0 ? "" : "static V l[" +
        (digits[literals/10000:literals/10000+(literals+55536)/65536] +
        digits[literals/1000%10:literals/1000%10+(literals+64536)/65536] +
        digits[literals/100%10:literals/100%10+(literals+65436)/65536] +
        digits[literals/10%10:literals/10%10+(literals+65526)/65536] +
        digits[literals%10:literals%10+1]) + "];") + "cl_enter();\n";
}
proc literalDeclaration implements LiteralDeclaration {
    [digits,literals] return (literals == 0 ? "" : "static V l[" +
        (digits[literals/10000:literals/10000+(literals+55536)/65536] +
        digits[literals/1000%10:literals/1000%10+(literals+64536)/65536] +
        digits[literals/100%10:literals/100%10+(literals+65436)/65536] +
        digits[literals/10%10:literals/10%10+(literals+65526)/65536] +
        digits[literals%10:literals%10+1]) + "];") + "cl_enter();\n";
}

// Mode 0 passes public module inputs by value. Modes 1 and 2 spell
// the checked definition and the runtime wrapper, including array constness.
// readParams rejects string arrays in both source and graph inputs.
intent ModuleArgument<i64>(digits: string, name: string, position: 0..7, width: 0..1024,
        asText: 0..1, writes: 0..16, mode: 0..2) -> string {
    uses [ArgType,WidthText];
    requires digits == "0123456789" && #name > 0 && #name <= 63 && (width == 0 || asText == 0);
    ensures result == (mode == 0 ? (position == 0 ? "" : ", ") +
        (width == 0 ? (asText == 1 ? "struct cl_string input" : "long long v") :
         "struct cl_arg_" + name +
         "_" + digits[position:position+1] + " input") + digits[position:position+1] :
         (position == 0 ? "" : mode == 2 ? "," : ", ") +
         ((width > 0 && writes == 0 ? "const " : "") +
         (mode == 2 ? (asText == 1 ? "V t" : "V v") : asText == 1 ? "const char *v" : "long long v")) +
        digits[position:position+1] +
        (width == 0 ? "" : "[" +
         (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
          digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "]"));
}
proc moduleArgument implements ModuleArgument {
    [mode] if (mode == 0) {
        [width,asText,argType,name,position,digits] return (position == 0 ? "" : ", ") +
            (width == 0 ? (asText == 1 ? "struct cl_string input" : "long long v") :
             argType(name,position,digits) + " input") + digits[position:position+1];
    }
    [position,width,writes,mode,asText,widthText,digits] return (position == 0 ? "" : mode == 2 ? "," : ", ") +
        ((width > 0 && writes == 0 ? "const " : "") +
         (mode == 2 ? (asText == 1 ? "V t" : "V v") : asText == 1 ? "const char *v" : "long long v")) +
        digits[position:position+1] + (width == 0 ? "" : "[" + widthText(digits,width) + "]");
}

// A result carries one member per writable parameter. A single member
// stays unnumbered. Multiple members use their original parameter slots,
// independently of write order. Modes 0..3 format the layout version,
// result member, write-back and command output for this ABI.
intent UpdateOutput<i64>(digits: string, position: 0..7, writes: 0..8, width: 0..1024, mode: 0..3) -> string {
    uses [WidthText];
    requires digits == "0123456789" && (mode == 0 ? position == 0 : writes > 0) &&
        (mode < 2 ? width == 0 : width > 0);
    ensures result == (mode == 0 ? (writes == 0 ? "v1_" : writes == 1 ? "v2_" : "v3_" + digits[writes:writes+1] + "_") :
        mode == 3 ?
        "    for (int j=0; j<" + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        "; ++j) if (printf(\" %lld\",v" + digits[position:position+1] + "[j])<0) return 2;\n" :
        (mode == 1 ? " " : "    r.") +
        ("updated" + (writes == 1 ? "" : digits[position:position+1])) +
        (mode == 1 ? ";" : " = input" + digits[position:position+1] + ";\n"));
}
proc updateOutput implements UpdateOutput {
    [mode] if (mode == 0) {
        [writes,digits] return writes == 0 ? "v1_" : writes == 1 ? "v2_" : "v3_" + digits[writes:writes+1] + "_";
    }
    [digits,position] var index: string = digits[position:position+1];
    [mode] if (mode == 3) {
        [digits,widthText,width,index] return "    for (int j=0; j<" + widthText(digits,width) +
            "; ++j) if (printf(\" %lld\",v" + index + "[j])<0) return 2;\n";
    }
    [writes,index] var member: string = "updated" + (writes == 1 ? "" : index);
    [mode,member,index] return (mode == 1 ? " " : "    r.") +
        member + (mode == 1 ? ";" : " = input" + index + ";\n");
}

// Source, graph and proof records share one scheduled implementation.
// Raw procedures have no intent name. Their uses list is followed
// directly by the body, with no implementation declaration.
intent ImplementationHead(name: string, rule: string, skipped: 0..1, block: 0..1,
                          json: 0..1, signature: 0..1024) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #rule <= 63 &&
        (signature == 0 ? #rule == 0 && block == 1 : #rule > 0);
    ensures result == (signature == 0 ? (json == 1 ? ",\"body\":" : " ") : json == 1 ? (block == 1 ? ",\"body\":" : ",\"nodes\":[") :
        (skipped == 1 ? ";\n}\nunverified " : ";\n}\n") + (block == 1 ? "proc " : "fn ") +
        name + " implements " + rule + (block == 1 ? " " : " {\n"));
}
proc implementationHead implements ImplementationHead {
    [signature] if (signature == 0) { [json] return json == 1 ? ",\"body\":" : " "; }
    [json] if (json == 1) { [block] return block == 1 ? ",\"body\":" : ",\"nodes\":["; }
    [skipped,block,name,rule] return (skipped == 1 ? ";\n}\nunverified " : ";\n}\n") +
        (block == 1 ? "proc " : "fn ") + name + " implements " + rule + (block == 1 ? " " : " {\n");
}

// The scheduler places the result last. JSON preserves every node ID.
intent NodeHead(name: string, unit: string, position: 0..31, nodes: 1..32, json: 0..1) -> string {
    uses [ShowUnit];
    requires #name > 0 && #name <= 63 && #unit <= 1025 && position < nodes;
    ensures result == (json == 1 ?
        (position == 0 ? "{\"id\":\"" : ",{\"id\":\"") + name +
        (#unit == 0 ? "\",\"depends\":" : "\",\"unit\":\"" + unit + "\",\"depends\":") :
        position + 1 == nodes ? "    return " : "    let " + name + (#unit == 0 ? "" : " @" + unit) + " ");
}
proc nodeHead implements NodeHead {
    [json] if (json == 1) {
        [position,name,unit] return (position == 0 ? "{\"id\":\"" : ",{\"id\":\"") + name +
            (#unit == 0 ? "\",\"depends\":" : "\",\"unit\":\"" + unit + "\",\"depends\":");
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
    ensures result == (json == 0 ? (position == 0 ? "" : hasType == 1 ? ", " : ",") + name :
        hasType == 1 ? (position == 0 ? "[\"" : ",[\"") + name + "\",[" :
        (position == 0 ? "\"" : ",\"") + name + "\"");
}
proc argumentLabel implements ArgumentLabel {
    [json] if (json == 0) {
        [position,hasType,name] return (position == 0 ? "" : hasType == 1 ? ", " : ",") + name;
    }
    [hasType,position,name] return (hasType == 1 ? (position == 0 ? "[\"" : ",[\"") :
        (position == 0 ? "\"" : ",\"")) + name + (hasType == 1 ? "\",[" : "\"");
}

// The scheduled prefix includes every definition before the raw procedures.
intent ReportIndex(i: 0..1023, prefixCount: 0..1024, definitionId: 0..1024) -> 1..1024 {
    uses [];
    requires i >= prefixCount || definitionId > 0 && definitionId <= prefixCount;
    ensures result == (i < prefixCount ? definitionId : i+1);
}
proc reportIndex implements ReportIndex {
    [i,prefixCount,definitionId] return i < prefixCount ? definitionId : i+1;
}

intent ReportSeparator(layout: 0..3, i: 0..1023, prefixCount: 0..1024, raw: 0..1024) -> string {
    uses [];
    ensures result == (layout == 3 ? (i == 0 ? "],\"functions\":[" : ",") :
        layout != 1 ? "" : i == prefixCount ? "],\"procedures\":[\n" : i == 0 ? "" :
        raw > 0 && i < prefixCount ? "," : ",\n");
}
proc reportSeparator implements ReportSeparator {
    [layout] if (layout == 3) { [i] return i == 0 ? "],\"functions\":[" : ","; }
    [layout] if (layout != 1) { [] return ""; }
    [i,prefixCount] if (i == prefixCount) { [] return "],\"procedures\":[\n"; }
    [i] if (i == 0) { [] return ""; }
    [raw,i,prefixCount] return raw > 0 && i < prefixCount ? "," : ",\n";
}

intent ReportOpening(mode: 0..3, raw: 0..1024) -> string {
    uses [];
    ensures result == (mode == 3 ? "{\"version\":1,\"buffers\":[" :
        mode != 1 ? "" : raw > 0 ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[\n");
}
proc reportOpening implements ReportOpening {
    [mode] if (mode == 3) { [] return "{\"version\":1,\"buffers\":["; }
    [mode] if (mode != 1) { [] return ""; }
    [raw] return raw > 0 ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[\n";
}

// Source closes each preceding clause as the next one opens. The graph
// always has a requires field, including when the condition is absent.
intent RequiresHead(json: 0..1, present: 0..1) -> string {
    uses [];
    ensures result == (json == 1 ? (present == 1 ? "],\"requires\":" : "],\"requires\":null") :
        present == 1 ? ";\n    requires " : "");
}
proc requiresHead implements RequiresHead {
    [json] if (json == 0) { [present] return present == 0 ? "" : ";\n    requires "; }
    [present] return present == 1 ? "],\"requires\":" : "],\"requires\":null";
}

// The first write opens the optional array; later ones close the
// preceding triple before opening their own.
intent UpdateHead(name: string, offset: 0..15, total: 1..16, json: 0..1) -> string {
    uses [];
    requires offset < total && #name > 0 && #name <= 63;
    ensures result == (json == 0 ? ";\n    updates " + name + "[" :
        (offset == 0 ? (total == 1 ? ",\"updates\":[\"" : ",\"updates\":[[\"") : "],[\"") + name + "\",");
}
proc updateHeader implements UpdateHead {
    [json] if (json == 0) { [name] return ";\n    updates " + name + "["; }
    [offset,total,name] return (offset != 0 ? "],[\"" :
        total > 1 ? ",\"updates\":[[\"" : ",\"updates\":[\"") + name + "\",";
}

intent OutcomeHead(json: 0..1, total: 0..16, alternatives: 0..1) -> string {
    uses [];
    ensures result == (json == 1 ? (total > 1 ? "]]" : total == 1 ? "]" : "") +
        (alternatives == 1 ? ",\"allows\":" : ",\"ensures\":") :
        alternatives == 1 ? ";\n    allows " : ";\n    ensures ");
}
proc outcomeHead implements OutcomeHead {
    [json] if (json == 0) {
        [alternatives] return alternatives == 0 ? ";\n    ensures " : ";\n    allows ";
    }
    [total,alternatives] return (total == 0 ? "" : total == 1 ? "]" : "]]") +
        (alternatives == 0 ? ",\"ensures\":" : ",\"allows\":");
}

intent RangeHead<i64>(digits: string, width: 0..1024, unit: string, named: string, json: 0..1, formal: 0..1) -> string {
    uses [WidthText,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025 && #named <= 63;
    ensures result == (json == 1 && formal == 1 ? "" :
        json == 0 && width == 0 ? ": " :
        "[" + (#named > 0 ? (json == 1 ? "\"" + named + "\"" : named) :
        digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (json == 1 ? "," : (#unit == 0 ? "" : " @" + unit) + "]: "));
}
proc rangeHead implements RangeHead {
    [json,formal] if (json == 1 && formal == 1) { [] return ""; }
    [json,width] if (json == 0 && width == 0) { [] return ": "; }
    [named,json,widthText,digits,width] var label: string = #named > 0 ?
        (json == 1 ? "\"" + named + "\"" : named) : widthText(digits,width);
    [json,label,unit,showUnit] return "[" + label + (json == 1 ? "," : showUnit(unit,0) + "]: ");
}

intent RangeTail<i64>(digits: string, width: 0..1024, unit: string, plain: 0..1, formal: 0..1) -> string {
    uses [ShowView,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025;
    ensures result == (formal == 0 ? (plain == 1 && #unit > 0 ? ",null" : "") + (#unit == 0 ? "" : ",\"" + unit + "\"") + "]," :
        "]" + (width == 0 ? "" : ",[" + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (#unit == 0 ? "" : ",\"" + unit + "\"") + "]") + "]");
}
proc rangeTail implements RangeTail {
    [formal] if (formal == 1) { [digits,width,unit,showView] return "]" + showView(digits,width,unit,1) + "]"; }
    [plain,unit,showUnit] return (plain == 1 && #unit > 0 ? ",null" : "") + showUnit(unit,1) + "],";
}

// Parts 0..3 follow the entry convention. Only a command needs two
// more fragments (4, 5) separated by the two identical argv indices.
intent TextInput(digits: string, position: 0..7, partId: 0..5) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == (partId >= 2 && partId <= 3 ? "const char *v" + digits[position:position+1] + "=cl_ptr(t" +
        digits[position:position+1] + ");if(strlen(v" + digits[position:position+1] + ")>4096) cl_stop(\"string-length\");\n" :
        partId == 0 ? "    const char *v" + digits[position:position+1] + " = input" +
        digits[position:position+1] + ".data;\n    if (cl_text_length(v" + digits[position:position+1] + ")<0) return r;\n" :
        partId == 1 ? "#ifdef _WIN32\n    char utf8" + digits[position:position+1] +
        "[4097];\n    const char *v" + digits[position:position+1] + "=cl_text_arg(argc," :
        partId == 4 ? ",utf8" + digits[position:position+1] + ");\n#else\n    const char *v" +
        digits[position:position+1] + "=argv[" : "];\n#endif\n    if (!v" + digits[position:position+1] +
        " || strlen(v" + digits[position:position+1] + ")>4096) return 2;\n");
}
proc textInput implements TextInput {
    [digits,position] var id: string = digits[position:position+1];
    [partId] if (partId >= 2 && partId <= 3) { [id] return "const char *v" + id + "=cl_ptr(t" + id +
        ");if(strlen(v" + id + ")>4096) cl_stop(\"string-length\");\n"; }
    [partId] if (partId == 0) { [id] return "    const char *v" + id + " = input" + id +
        ".data;\n    if (cl_text_length(v" + id + ")<0) return r;\n"; }
    [partId] if (partId == 1) { [id] return "#ifdef _WIN32\n    char utf8" + id +
        "[4097];\n    const char *v" + id + "=cl_text_arg(argc,"; }
    [partId] if (partId == 4) { [id] return ",utf8" + id + ");\n#else\n    const char *v" + id + "=argv["; }
    [id] return "];\n#endif\n    if (!v" + id + " || strlen(v" + id + ")>4096) return 2;\n";
}

intent NumberInput<i64>(digits: string, position: 0..7, width: 0..1024, writes: 0..16, mode: 0..3) -> string {
    uses [WidthText];
    requires digits == "0123456789";
    ensures result == (mode == 1 ? "    long long v" + digits[position:position+1] : "") +
        (width == 0 ? (mode == 1 ? ";\n" : "") :
            (mode >= 2 ? "for(int j=0;j<" :
            mode == 1 ? "[" + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
            digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "];\n    for(int j=0; j<" :
            (writes > 0 ? "    long long *v" : "    const long long *v") +
            digits[position:position+1] + " = input" + digits[position:position+1] + ".data;\n    for (int j=0; j<") +
            (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
            digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
            (mode >= 2 ? ";++j) " : mode == 1 ? "; ++j) {\n" : "; ++j)\n")) +
        (mode >= 2 ? "if(v" : mode == 1 ? "    errno=0;\n    v" + digits[position:position+1] +
        (width == 0 ? "" : "[j]") + "=strtoll(argv[" : "    if (v");
}
proc numberInput implements NumberInput {
    [digits,width,widthText] var n: string = width == 0 ? "" : widthText(digits,width);
    [mode] if (mode >= 2) { [width,n] return (width == 0 ? "" : "for(int j=0;j<" + n + ";++j) ") + "if(v"; }
    [digits,position] var id: string = digits[position:position+1];
    [mode] if (mode == 0) {
        [width] if (width == 0) { [] return "    if (v"; }
        [writes,id,n] return (writes > 0 ? "    long long *v" : "    const long long *v") +
            id + " = input" + id + ".data;\n    for (int j=0; j<" + n + "; ++j)\n" + "    if (v";
    }
    [id,width,n] return "    long long v" + id +
        (width == 0 ? ";\n" : "[" + n + "];\n    for(int j=0; j<" + n + "; ++j) {\n") +
        ("    errno=0;\n    v" + id + (width == 0 ? "" : "[j]") + "=strtoll(argv[");
}

// Both limits must compare the same parameter or array element.
intent BoundOperator(digits: string, position: 0..7, width: 0..1024, mode: 0..3, upperSide: 0..1) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == digits[position:position+1] + (width == 0 ? "" : "[j]") +
        (mode == 0 ? (upperSide == 1 ? " > " : " < ") : (upperSide == 1 ? ">" : "<"));
}
proc boundOperator implements BoundOperator {
    [digits,position,width,mode,upperSide] return digits[position:position+1] + (width == 0 ? "" : "[j]") +
        (mode == 0 ? (upperSide == 1 ? " > " : " < ") : (upperSide == 1 ? ">" : "<"));
}

// The comma spacing is part of the existing C interface's spelling.
// The selected prefix always ends exactly at the last variable.
intent EntryCall(name: string, fields: string, countArgs: 0..8, asText: 0..1, writes: 0..8, mode: 0..3) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && (mode != 3 || asText == 1) &&
        fields == (mode > 0 ? "v0,v1,v2,v3,v4,v5,v6,v7" : "v0, v1, v2, v3, v4, v5, v6, v7");
    ensures result == (mode == 3 ? "struct cl_string out=f_" :
        mode == 2 ? (asText == 1 ? "return cl_s(f_" : "return f_") : mode == 0 ? "    r.value = f_" : writes > 0 ?
        (asText == 1 ? "    struct cl_string result = f_" : "    long long result = f_") :
        (asText == 1 ? "    return printf(\"%s\\n\",f_" : "    return printf(\"%lld\\n\",f_")) +
        (name + "(" + fields[0:countArgs == 0 ? 0 : mode > 0 ? countArgs*3-1 : countArgs*4-2]) +
        (mode == 3 ? ");return cl_write(out.data,strlen(out.data));}\n" :
        mode == 2 ? (asText == 1 ? ").data);}\n" : ");}\n") : mode == 0 ? ");\n" : writes == 0 ?
        (asText == 1 ? ").data)<0 || fflush(stdout) ? 2 : 0;\n}\n" : "))<0 || fflush(stdout) ? 2 : 0;\n}\n") :
        (asText == 1 ? ");\n    if (printf(\"%s\",result.data)<0) return 2;\n" : ");\n    if (printf(\"%lld\",result)<0) return 2;\n"));
}
proc entryCall implements EntryCall {
    [countArgs,mode] var end = countArgs == 0 ? 0 : mode > 0 ? countArgs*3-1 : countArgs*4-2;
    [name,fields,end] var invocation: string = name + "(" + fields[0:end];
    [mode] if (mode == 3) { [invocation] return "struct cl_string out=f_" + invocation + ");return cl_write(out.data,strlen(out.data));}\n"; }
    [mode] if (mode == 2) { [invocation,asText] return (asText == 1 ? "return cl_s(f_" : "return f_") +
        invocation + (asText == 1 ? ").data);}\n" : ");}\n"); }
    [mode] if (mode == 0) { [invocation] return "    r.value = f_" + invocation + ");\n"; }
    [writes] if (writes == 0) {
        [invocation,asText] return (asText == 1 ? "    return printf(\"%s\\n\",f_" : "    return printf(\"%lld\\n\",f_") +
            invocation + (asText == 1 ? ").data)<0 || fflush(stdout) ? 2 : 0;\n}\n" : "))<0 || fflush(stdout) ? 2 : 0;\n}\n");
    }
    [asText,invocation] return (asText == 1 ? "    struct cl_string result = f_" : "    long long result = f_") +
        invocation + (asText == 1 ? ");\n    if (printf(\"%s\",result.data)<0) return 2;\n" :
        ");\n    if (printf(\"%lld\",result)<0) return 2;\n");
}

intent SliceBoundText<i64>(name: string, width: 1..1024, digits: string) -> string {
    uses [WidthText];
    requires #name > 0 && #name <= 63 && digits == "0123456789";
    ensures result == ",sizeof(b_" + name + ")/sizeof(b_" + name + "[0])-" +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "+1";
}
proc sliceBoundText implements SliceBoundText {
    [name,widthText,digits,width] return ",sizeof(b_" + name + ")/sizeof(b_" + name + "[0])-" + widthText(digits,width) + "+1";
}

intent RawOperation(kind: string, name: string, direct: 0..1) -> string {
    uses [MathOp];
    requires #kind > 0 && #kind <= 5 && #name <= 63 &&
        (kind != "call" && kind != "at" && kind != "slice" || #name > 0);
    ensures result == (kind == "!" ? "(!" : kind == "neg" ? "cl_sub(0," :
        kind == "at" ? "AT(b_" + name + "," : kind == "slice" ? "cl_index(" :
        kind == "call" ? (direct == 1 ? "w_" : "z_") + name + "(" :
        kind == "+" ? "cl_add(" : kind == "-" ? "cl_sub(" : kind == "*" ? "cl_mul(" :
        kind == "/" ? "cl_div(" : kind == "%" ? "cl_mod(" : "");
}
proc rawOperation implements RawOperation {
    [kind] if (kind == "!") { [] return "(!"; }
    [kind] if (kind == "neg") { [] return "cl_sub(0,"; }
    [kind] if (kind == "at") { [name] return "AT(b_" + name + ","; }
    [kind] if (kind == "slice") { [] return "cl_index("; }
    [kind] if (kind == "call") { [direct,name] return (direct == 1 ? "w_" : "z_") + name + "("; }
    [kind,mathOp] var code: 0..5 = mathOp(kind);
    [code] return code == 1 ? "cl_add(" : code == 2 ? "cl_sub(" : code == 3 ? "cl_mul(" :
        code == 4 ? "cl_div(" : code == 5 ? "cl_mod(" : "";
}

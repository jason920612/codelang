// Accept only a non-exempt, single-result string contract. Zero is
// the missing-function sentinel. Raw procedures follow the checked set.
intent StreamTarget(callee: 0..1408, limit: 0..1024, skipped: 0..1,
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
    proof { split width at 2; }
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
    proof { split argc at 5; }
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

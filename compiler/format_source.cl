// Accept only a non-exempt, single-result string contract. Zero is
// the missing-function sentinel. Raw procedures follow the checked set.
intent StreamTarget(callee: 0..1408, limit: 0..1408, skipped: 0..1,
                    relationOnly: 0..1, textResult: 0..1) -> 0..1 {
    uses [];
    ensures result == (callee > 0 && callee <= limit && skipped == 0 &&
        relationOnly == 0 && textResult == 1 ? 1 : 0);
}
proc streamTarget implements StreamTarget {
    [callee,limit] if (callee == 0 || callee > limit) { [] return 0; }
    [skipped,relationOnly,textResult] return skipped == 1 || relationOnly == 1 ? 0 : textResult;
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
intent EffectHead(name: string, mode: 2..3, rule: 0..1408, skipped: 0..1, cells: 0..1024) -> string {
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

// Source, graph and proof records share one scheduled implementation.
// Raw procedures have no intent name. Their uses list is followed
// directly by the body, with no implementation declaration.
intent ImplementationHead(name: string, rule: string, skipped: 0..1, block: 0..1,
                          json: 0..1, signature: 0..1408) -> string {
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
intent ReportIndex(i: 0..1407, prefixCount: 0..1408, definitionId: 0..1408) -> 1..1408 {
    uses [];
    requires i >= prefixCount || definitionId > 0 && definitionId <= prefixCount;
    ensures result == (i < prefixCount ? definitionId : i+1);
}
proc reportIndex implements ReportIndex {
    [i,prefixCount,definitionId] return i < prefixCount ? definitionId : i+1;
}

intent ReportSeparator(layout: 0..3, i: 0..1407, prefixCount: 0..1408, raw: 0..1024) -> string {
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

intent RangeHead<i64>(digits: string, width: -1048577..1024, unit: string, named: string, json: 0..1, formal: 0..1) -> string {
    uses [WidthText,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025 && #named <= 63 && (width>=0 || formal==0 && #named>0);
    ensures result == (json == 1 && formal == 1 ? "" :
        json == 0 && width == 0 ? ": " :
        width== -1048577 ? (json==1 ? "[[\"move\",\""+named+"\"]," : "[move "+named+(#unit==0 ? "" : " @"+unit)+"]: ") :
        width<0 ? (json==1 ? "[[\"heap\",\""+named+"\"]," : "[heap "+named+(#unit==0 ? "" : " @"+unit)+"]: ") :
        "[" + (#named > 0 ? (json == 1 ? "\"" + named + "\"" : named) :
        digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (json == 1 ? "," : (#unit == 0 ? "" : " @" + unit) + "]: "));
}
proc rangeHead implements RangeHead {
    [json,formal] if (json == 1 && formal == 1) { [] return ""; }
    [json,width] if (json == 0 && width == 0) { [] return ": "; }
    [width] if (width<0) {
        [width] var kind:string = width== -1048577 ? "move" : "heap";
        [json,named,showUnit,unit,kind] return json==1 ? "[[\""+kind+"\",\""+named+"\"]," : "["+kind+" "+named+showUnit(unit,0)+"]: ";
    }
    [named,json,widthText,digits,width] var label: string = #named > 0 ?
        (json == 1 ? "\"" + named + "\"" : named) : widthText(digits,width);
    [json,label,unit,showUnit] return "[" + label + (json == 1 ? "," : showUnit(unit,0) + "]: ");
}

intent RangeTail<i64>(digits: string, width: -1048577..1024, unit: string, plain: 0..1, formal: 0..1) -> string {
    uses [ShowView,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025 && (width>=0 || formal==0);
    ensures result == (formal == 0 ? (plain == 1 && #unit > 0 ? ",null" : "") + (#unit == 0 ? "" : ",\"" + unit + "\"") + "]," :
        "]" + (width == 0 ? "" : ",[" + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (#unit == 0 ? "" : ",\"" + unit + "\"") + "]") + "]");
}
proc rangeTail implements RangeTail {
    [formal] if (formal == 1) { [digits,width,unit,showView] return "]" + showView(digits,width,unit,1) + "]"; }
    [plain,unit,showUnit] return (plain == 1 && #unit > 0 ? ",null" : "") + showUnit(unit,1) + "],";
}

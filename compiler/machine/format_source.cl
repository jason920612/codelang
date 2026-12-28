// Source, graph and proof records share one scheduled implementation.
// Raw procedures have no intent name. Their uses list is followed
// directly by the body, with no implementation declaration.
intent ImplementationHead(name: string, rule: string, skipped: 0..1, block: 0..16383,
                          json: 0..1, signature: 0..1408) -> string {
    uses [];
    requires #name > 0 && #name <= 63 && #rule <= 63 &&
        (signature == 0 ? #rule == 0 && block != 0 : #rule > 0);
    ensures result == (signature == 0 ? (json == 1 ? ",\"body\":" : " ") : json == 1 ? (block != 0 ? ",\"body\":" : ",\"nodes\":[") :
        (skipped == 1 ? ";\n}\nunverified " : ";\n}\n") + (block != 0 ? "proc " : "fn ") +
        name + " implements " + rule + (block != 0 ? " " : " {\n"));
}
proc implementationHead implements ImplementationHead {
    [signature] if (signature == 0) { [json] return json == 1 ? ",\"body\":" : " "; }
    [json] if (json == 1) { [block] return block != 0 ? ",\"body\":" : ",\"nodes\":["; }
    [skipped,block,name,rule] return (skipped == 1 ? ";\n}\nunverified " : ";\n}\n") +
        (block != 0 ? "proc " : "fn ") + name + " implements " + rule + (block != 0 ? " " : " {\n");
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
intent RequiresHead(json: 0..1, present: 0..131071) -> string {
    uses [];
    ensures result == (json == 1 ? (present != 0 ? "],\"requires\":" : "],\"requires\":null") :
        present != 0 ? ";\n    requires " : "");
}
proc requiresHead implements RequiresHead {
    [json] if (json == 0) { [present] return present == 0 ? "" : ";\n    requires "; }
    [present] return present != 0 ? "],\"requires\":" : "],\"requires\":null";
}

// Punctuation tokens shared between source and graph serialization/parsing.
intent SourceText(json: 0..1, kind: 0..8) -> string {
    uses [];
    ensures result == (kind == 0 ? (json == 1 ? "," : "] = ") :
        kind == 1 ? (json == 1 ? ",\"expr\":" : " = ") :
        kind == 2 ? (json == 1 ? "}" : ";\n") :
        kind == 3 ? (json == 1 ? "]" : "; }\n") :
        kind == 4 ? (json == 1 ? ",\"effects\":" : ";\n    effects ") :
        kind == 5 ? (json == 1 ? "}" : "}\n\n") :
        kind == 6 ? (json == 1 ? "," : "[") :
        kind == 7 ? (json == 1 ? "," : "=") :
        json == 1 ? "]" : ";");
}
proc sourceText implements SourceText {
    [kind] if (kind <= 2) {
        [kind,json] return kind == 0 ? (json == 1 ? "," : "] = ") :
            kind == 1 ? (json == 1 ? ",\"expr\":" : " = ") : (json == 1 ? "}" : ";\n");
    }
    [kind] if (kind <= 5) {
        [kind,json] return kind == 3 ? (json == 1 ? "]" : "; }\n") :
            kind == 4 ? (json == 1 ? ",\"effects\":" : ";\n    effects ") : (json == 1 ? "}" : "}\n\n");
    }
    [kind,json] return kind == 6 ? (json == 1 ? "," : "[") :
        kind == 7 ? (json == 1 ? "," : "=") : (json == 1 ? "]" : ";");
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

intent OutcomeHead(json: 0..1, total: 0..16, alternatives: 0..1, diverges: 0..1) -> string {
    uses [];
    ensures result == (json == 1 ? (total > 1 ? "]]" : total == 1 ? "]" : "") +
        (diverges == 1 ? ",\"diverges\":true" : "") +
        (alternatives == 1 ? ",\"allows\":" : ",\"ensures\":") :
        (diverges == 1 ? ";\n    diverges" : "") +
        (alternatives == 1 ? ";\n    allows " : ";\n    ensures "));
}
fn outcomeHead implements OutcomeHead {
    return [json,total,diverges,alternatives] = json == 1 ? (total > 1 ? "]]" : total == 1 ? "]" : "") +
        (diverges == 1 ? ",\"diverges\":true" : "") +
        (alternatives == 1 ? ",\"allows\":" : ",\"ensures\":") :
        (diverges == 1 ? ";\n    diverges" : "") +
        (alternatives == 1 ? ";\n    allows " : ";\n    ensures ");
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

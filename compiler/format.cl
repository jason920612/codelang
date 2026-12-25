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

// The end cursor is valid for planning, never for an emitted access.
intent TempSlot<i64>(position: -9223372036854775808..9223372036854775807, allocated: 0..64) -> -1..63 {
    uses [];
    ensures result == (position >= 0 && position < allocated ? position : -1);
}

// The raw C boundary receives V, statically checked as exactly signed i64.
// A declared interval can reject an input iff at least one endpoint
// excludes a representable V. This says nothing about preconditions.
intent RangeGuard<i64>(left: -9223372036854775808..9223372036854775807,
                       right: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (left == -9223372036854775808 && right == 9223372036854775807 ? 0 : 1);
}
proc rangeGuard implements RangeGuard {
    [left] if (left > -9223372036854775808) { [] return 1; }
    [right] return right < 9223372036854775807 ? 1 : 0;
}
proc tempSlot implements TempSlot {
    [position,allocated] if (position < 0 || allocated <= position) { [] return -1; }
    [position] return position;
}

// C decimal subscripts must have no leading zero. A position is a live
// slot, never the one-past cursor permitted by AdvanceTemp.
intent Tmp<i64>(digits: string, position: 0..63, allocated: 1..64) -> string {
    uses [TempSlot];
    requires digits == "0123456789" && position < allocated;
    ensures result == "t[" + (position/10 == 0 ? "" : digits[position/10:position/10+1]) +
        digits[position%10:position%10+1] + "]" && #result == (position/10 == 0 ? 4 : 5);
}
proc tmp implements Tmp {
    [tempSlot,position,allocated] var index: 0..63 = tempSlot(position,allocated);
    // A scalar binary operation at the root always uses slots 0 and 1.
    // Avoid constructing those two references from substrings.
    [index] if (index < 2) { [index] return index == 0 ? "t[0]" : "t[1]"; }
    [digits,index] return "t[" + (index/10 == 0 ? "" : digits[index/10:index/10+1]) +
        digits[index%10:index%10+1] + "]";
}

// cl_index has checked both starts. Adding the first width stays
// within its buffer. Adjacent half-open slices may share an endpoint.
intent EmitBefore<i64>(digits: string, allocated: 1..64, left: 0..63,
                       width: 1..1024, right: 0..63) -> string {
    uses [Tmp,WidthText];
    requires digits == "0123456789" && left < allocated && right < allocated;
    ensures result ==
        "t[" + (left/10 == 0 ? "" : digits[left/10:left/10+1]) + digits[left%10:left%10+1] + "]" + "+" +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
         digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "<=" +
        ("t[" + (right/10 == 0 ? "" : digits[right/10:right/10+1]) + digits[right%10:right%10+1] + "]") &&
        #result >= 12 && #result <= 17;
}
proc emitBefore implements EmitBefore {
    [tmp,digits,left,allocated,widthText,width,right] return tmp(digits,left,allocated) + "+" +
        widthText(digits,width) + "<=" + tmp(digits,right,allocated);
}

// Specify complete output for both C targets. The implementation
// assembles the shared prefix and suffix around the native-only guard.
// The C checker independently verifies the two loops and terminator.
intent EmitJoin(needed: 0..1, module: 0..1) -> string {
    uses [];
    ensures result == (needed == 0 ? "" : module == 1 ?
        "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n    out.data[n] = 0;\n    return out;\n}\n#endif\n" :
        "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n    if (*a || *b) abort();\n    out.data[n] = 0;\n    return out;\n}\n#endif\n");
}
proc emitJoin implements EmitJoin {
    [needed] if (needed == 0) { [] return ""; }
    [module] return "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n"
        + (module == 0 ? "    if (*a || *b) abort();\n" : "")
        + "    out.data[n] = 0;\n    return out;\n}\n#endif\n";
}

// The endpoints are exclusive at the right, so empty ranges at
// either boundary never read a byte. The native loop has a separate
// induction proof over its source cursor and destination prefix.
intent EmitSpan(needed: 0..1) -> string {
    uses [];
    ensures result == (needed == 1 ? "#ifndef CL_SPAN_DEFINED\n#define CL_SPAN_DEFINED\nstatic inline struct cl_string cl_text_span(const char *s, long long start, long long end) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (start < end) out.data[n++] = s[start++];\n    out.data[n] = 0;\n    return out;\n}\n#endif\n" : "");
}
proc emitSpan implements EmitSpan {
    [needed] if (needed == 0) { [] return ""; }
    [] return "#ifndef CL_SPAN_DEFINED\n#define CL_SPAN_DEFINED\nstatic inline struct cl_string cl_text_span(const char *s, long long start, long long end) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (start < end) out.data[n++] = s[start++];\n    out.data[n] = 0;\n    return out;\n}\n#endif\n";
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

// For each place p, (literals + (131072 - p)) / 131072 is exactly
// the span length, zero before p and one from p through 131071.
intent LiteralDeclaration(digits: string, literals: 0..131071) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == (literals == 0 ? "" : "static V l[" +
        (digits[literals/100000:literals/100000+(literals+31072)/131072] +
        digits[literals/10000%10:literals/10000%10+(literals+121072)/131072] +
        digits[literals/1000%10:literals/1000%10+(literals+130072)/131072] +
        digits[literals/100%10:literals/100%10+(literals+130972)/131072] +
        digits[literals/10%10:literals/10%10+(literals+131062)/131072] +
        digits[literals%10:literals%10+1]) + "];") + "cl_enter();\n";
}
proc literalDeclaration implements LiteralDeclaration {
    [digits,literals] return (literals == 0 ? "" : "static V l[" +
        (digits[literals/100000:literals/100000+(literals+31072)/131072] +
        digits[literals/10000%10:literals/10000%10+(literals+121072)/131072] +
        digits[literals/1000%10:literals/1000%10+(literals+130072)/131072] +
        digits[literals/100%10:literals/100%10+(literals+130972)/131072] +
        digits[literals/10%10:literals/10%10+(literals+131062)/131072] +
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

"""Exercise induction, aliasing and generated code on contracted procedures."""
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
clc, cc, msvc = sys.argv[1:4]
sample = (root / "examples/count.cl").read_text(encoding="utf-8")


def invoke(*args, error=None):
    p = subprocess.run(args, cwd=work, capture_output=True, timeout=10)
    if error is not None:
        assert p.returncode == 1 and not p.stdout and error.encode() in p.stderr, (args, p)
    else:
        assert not p.returncode, (args, p.stderr)
    return p.stdout


def check_bytes():
    src, graph = work / "bytes.cl", work / "bytes.json"
    code = (root / "examples/bytes.cl").read_text(encoding="utf-8")
    src.write_text(code, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert b'["#","text"]' in graph.read_bytes()
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    context = json.loads(invoke(clc, "context", src, "byteAt", "text", "--links", "--strict"))
    assert {node["op"] for site in context["sites"] for node in site["links"]["nodes"]} >= {"#", "at"}
    assert all(1 in site["reads"] for site in context["sites"])

    def build(data):
        (work / "bytes.c").write_bytes(data)
        if msvc:
            invoke(cc, "/nologo", "/std:c11", "bytes.c", "/Febytes.exe")
        else:
            invoke(cc, "-std=c11", "-O1", "-fsigned-char", "bytes.c", "-o", "bytes.exe")
        return work / "bytes.exe"

    utf8 = "\u4e2d\u6587🙂"
    limit = "a" * 4095 + "z"
    for entry, cases in [
        ("byteCount", [(("",), 0), ((utf8,), len(utf8.encode())), ((limit,), 4096)]),
        ("byteAt", [((utf8, str(i)), v) for i, v in enumerate(utf8.encode())] + [((limit, "4095"), 122)]),
        ("lastByte", [(("",), 0), ((utf8,), utf8.encode()[-1]), ((limit,), 122)])
    ]:
        exe = build(invoke(clc, "emit-c", graph, entry, "--strict"))
        for args, value in cases:
            assert int(invoke(clc, "run", src, entry, *args, "--strict")) == value
            assert int(invoke(exe, *args)) == value
        if entry == "byteAt":
            invoke(clc, "run", src, entry, "a", "1", "--strict", error="precondition")
            assert subprocess.run([exe, "a", "1"], cwd=work, timeout=10).returncode == 2

    for command in ("emit-module", "emit-parallel"):
        module = invoke(clc, command, src, "byteAt", "--strict")
        assert b"#include" not in module
        exe = build(module + br"""
int main(void) {
    struct cl_string text = {{"\303\251"}};
    struct cl_result_byteAt r = cl_api_byteAt(text,1);
    return r.status || r.value != 169 || cl_api_byteAt(text,2).status != 2;
}
""")
        assert not invoke(exe)

    # A quoted prefix is data. Only a bare minus followed by digits
    # joins the integer literal, including the signed i64 minimum.
    src.write_text("""intent Prefix<i64>(text: string) -> -4096..0 {
    uses [];
    ensures result == -#text;
}
fn prefix implements Prefix {
    return [text] = !(#"#" != #"!" || #"-" != 1) ? -#text : -9223372036854775808;
}""", encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    expr = json.loads(graph.read_bytes())["functions"][0]["nodes"][0]["expr"]
    assert expr == ["?:", ["!", ["||", ["!=", ["#", ["text", "#"]], ["#", ["text", "!"]]],
                                       ["!=", ["#", ["text", "-"]], 1]]],
                    ["-", ["#", "text"]], str(-(1 << 63))]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()

    for old, new, error in [
        ("index < #text", "index <= #text", "index-range"),
        ("requires index < #text;", "", "index-range"),
        ("index: 0..4095", "index: -1..4095", "index-range"),
        ("text[index]", "text[index+1]", "index-range"),
        ("index < #text", "index < #index", "type"),
        ("return [text] = #text;", "return [] = #text;", "missing-dependency"),
        ("#text - 1);", "#text);", "argument-range"),
        ("[text] if (#text == 0)", "[text] text[0] = 2; [text] if (#text == 0)", "immutable"),
    ]:
        assert old in code
        src.write_text(code.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "byteAt", "--strict", error=error)

    # Give the solver a concrete byte requirement that cannot be met by
    # the default fill. A conflicting byte or length must never be accepted.
    pattern = """intent Code(s: string) -> 1..255 {
    uses []; requires GUARD; ensures result == VALUE;
}
fn code implements Code { let t [s] = s; return [t] = t[0]; }
"""
    for guard, claim, error in [
        ('#s == 2 && s[0] == 90 && s[1] == 49', '90', None),
        ('s == "\u8a2a\u5ba2"', '232', None),
        ('s == "\u8a2a\u5ba2"', '233', 'proof-required'),
        ('s == "\u8a2a\u5ba2" && #s != 6', '232', 'empty-domain'),
        ('#s == 0 && s != ""', '1', 'empty-domain'),
        ('s[0] == 65 && #s > 0', '65', 'index-range'),
        ('#s > 0 && s[0] == 90 && s[0] == 65', '90', 'empty-domain'),
        ('#s > 0', '65', 'proof-required')
    ]:
        src.write_text(pattern.replace("GUARD", guard).replace("VALUE", claim), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # A proof about the original value cannot justify a read after assignment.
    variable = """intent Head(s: string) -> 1..255 {
    uses []; requires #s > 0; ensures result == s[0];
}
proc head implements Head {
    [s] var t: string = s;
    REASSIGN
    [t] return t[0];
}
"""
    for change, error in [("", None), ('[] t = "";', "index-range"), ('[] t = "Q";', "proof-required")]:
        src.write_text(variable.replace("REASSIGN", change))
        invoke(clc, "check", src, "--strict", error=error)

    pair = """intent Pick(s: string, t: string) -> 1..255 {
    uses []; requires GUARD; ensures result == s[#t - 1];
}
fn pick implements Pick { return [s,t] = s[#t - 1]; }
"""
    for guard, error in [
        ("#s > 0 && s == t", None),
        ("#s > 0 && s == t && s[0] == 90", None),
        ("#s == 1 && #t == 1 && s != t", None),
        ("#t > 0 && #t <= #s", None),
        ("#s > 0 && #t > 0", "index-range"),
        ("#s > 0 && #t > #s", "index-range"),
    ]:
        src.write_text(pair.replace("GUARD", guard))
        invoke(clc, "check", src, "--strict", error=error)

    src.write_text("""intent Same(s: string, t: string) -> string {
    uses []; requires #s == 1 && #t == 1; ensures result == t;
}
fn same implements Same { return [s] = s; }
""")
    invoke(clc, "check", src, "--strict", error="proof-required")

    # The invariant speaks about the previous index. At exit the counter
    # equals the byte count, even when only one of them has an affine row.
    scan = (root / "examples/scan.cl").read_text(encoding="utf-8")
    src.write_text(scan, encoding="utf-8")
    wire = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(wire)
    emitted = invoke(clc, "emit-c", src, "scanLast", "--strict")
    assert invoke(clc, "emit-c", graph, "scanLast", "--strict") == emitted
    exe = build(emitted)
    for value in ("", "a", "az", utf8, limit):
        expected = value.encode()[-1] if value else 0
        assert int(invoke(clc, "run", src, "scanLast", value, "--strict")) == expected
        assert int(invoke(exe, value)) == expected
    for old, new, error in [
        ("last = text[i];", "last = text[i+1];", "index-range"),
        ("[text, i] last = text[i];", "[text] last = text[0];", "loop-invariant"),
        ("[text, i] last", "[text] last", "missing-dependency"),
        ("[i, size, last, text] i <= size && last == (i == 0 ? 0 : text[i - 1]);",
         "[i, size] i <= size;", "proof-required"),
    ]:
        assert old in scan
        src.write_text(scan.replace(old, new))
        invoke(clc, "check", src, "--strict", error=error)


def check_projected_indices():
    src = work / "project.cl"
    # Test equal positions, one-sided bounds and different owners.
    pair = """intent Pick(t: string, s: string, i: 2..4096) -> 1..255 {
    uses []; requires GUARD && #s >= i; ensures result == t[#t - 1];
}
fn pick implements Pick { return [OWNER,i] = OWNER[i - OFFSET]; }
"""
    for guard, owner, offset, error in [
        ("i == #t", "t", "1", None),
        ("i <= #t && #t <= i", "t", "1", None),
        ("i <= #t", "t", "1", "proof-required"),
        ("i == #t", "t", "2", "proof-required"),
        ("i == #t", "s", "1", "proof-required"),
    ]:
        src.write_text(pair.replace("GUARD", guard).replace("OWNER", owner).replace("OFFSET", offset))
        invoke(clc, "check", src, "--strict", error=error)

    cells = """intent Cell(data[16]: 0..255, x: 0..31, i: 0..6) -> 0..255 {
    uses []; requires i == x % 7; ensures result == data[WANT];
}
fn cell implements Cell { return [data,i] = data[ACTUAL]; }
"""
    for want, actual, error in [
        ("1 + x%7", "i + 1", None),
        ("6 - x%7", "6 - i", None),
        ("(1 + x%7) * 2", "2 * (i + 1)", None),
        ("7 - x%7", "i + 1", "proof-required"),
        ("(1 + x%7) * 2", "2 * i", "proof-required"),
        ("1 + x%7", "i + 0", "proof-required"),
        ("1 + x%7", "(i + 2) - 1", None),
        ("x%7 + 1", "(i + 2) - 1", None),
        ("(x%7 + 2) - 1", "i + 1", None),
        ("(x%7 + 2) - 1", "1 + i", None),
        ("1 + x%7", "8 - (7 - i)", None),
        ("6 - x%7", "8 - (2 + i)", None),
        ("6 - x%7", "8 - (2 - i)", "proof-required"),
        ("1 + x%7", "(i + 3) - 1", "proof-required"),
        ("1 + x%7", "(i + 2147483647) - 2147483646", "overflow"),
    ]:
        src.write_text(cells.replace("WANT", want).replace("ACTUAL", actual))
        invoke(clc, "check", src, "--strict", error=error)

    # The length is also the exclusive upper bound. A strict comparison
    # must reject zero displacement, even with identical base rows.
    tail = """intent Tail(t: string) -> 1..255 {
    uses []; requires #t >= 2; ensures result == t[#t - 1];
}
fn tail implements Tail { return [t] = t[INDEX]; }
"""
    for index, error in [
        ("(#t - 2) + 1", None),
        ("1 + (#t - 2)", None),
        ("(#t + 2) - 3", None),
        ("-(-#t + 1)", None),
        ("1 - (2 - #t)", None),
        ("(#t - 2) + 2", "index-range"),
        ("(#t - 2) + 3", "index-range"),
        ("(#t + 2) - 4", "proof-required"),
        ("(#t + 2147483647) - 2147483647 - 1", "overflow"),
    ]:
        src.write_text(tail.replace("INDEX", index))
        invoke(clc, "check", src, "--strict", error=error)
        if not error:
            assert int(invoke(clc, "run", src, "tail", "\u5b57🙂", "--strict")) == "🙂".encode()[-1]


def check_string_loop_entry():
    # The longer literal sorts first. Its encoded rank sorts last.
    src, graph = work / "guard.cl", work / "guard.json"
    for op, left, right, final in (("<", "aa", "z", "zz"), ("<=", "aa", "z", "zz"),
                                   (">", "z", "aa", "A"), (">=", "z", "aa", "A")):
        program = f"""intent Count() -> 0..1 {{ uses []; ensures result == 1; }}
proc countSteps implements Count {{
    [] var a: string = "{left}";
    [] var b: string = "{right}";
    [] var n: 0..1 = 0;
    [a,b] while (a {op} b)
        invariant [n,a] (n == 0 && a == "{left}") || (n == 1 && a == "{final}");
        decreases [n] 1 - n;
    {{
        [] a = "{final}";
        [] n = 1;
    }}
    [n] return n;
}}
"""
        src.write_text(program, encoding="ascii")
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        # The invariant and ranking expression have distinct dependency lists.
        rebuilt = invoke(clc, "source", graph, "--strict")
        assert b"invariant [n,a] " in rebuilt and b"; decreases [n] " in rebuilt
        src.write_bytes(rebuilt)
        assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
        for path in (src, graph):
            assert int(invoke(clc, "run", path, "countSteps", "--strict")) == 1
        src.write_text(program.replace("result == 1", "result == 0"), encoding="ascii")
        invoke(clc, "emit-c", src, "countSteps", "--strict", error="proof-required Count")
        # On a genuinely empty loop the entry values must be preserved.
        empty = program.replace(f"a {op} b", f"b {op} a").replace("result == 1", "result == 0")
        src.write_text(empty, encoding="ascii")
        assert int(invoke(clc, "run", src, "countSteps", "--strict")) == 0


def check_strings():
    src, graph = work / "strings.cl", work / "strings.json"
    source = (root / "examples/strings.cl").read_text(encoding="utf-8")
    # Exercise a six-byte UTF-8 literal through the graph and generated C.
    assert invoke(clc, "run", root / "examples/strings.cl", "welcome", "", "--strict").strip() == b"Guest"
    source = source.replace('"Guest"', '"\u8a2a\u5ba2"')
    sample = source + """
intent Greeting(name: string) -> string {
    uses [Welcome];
    ensures result == (name == "" ? "\u8a2a\u5ba2" : name);
}

fn greeting implements Greeting {
    let label [welcome, name] = welcome(name);
    let guest [] = "\u8a2a\u5ba2";
    return [label, guest] = label == guest ? guest : label;
}
"""
    src.write_text(sample, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    welcome = next(f for f in json.loads(graph.read_bytes())["functions"] if f["fn"] == "welcome")
    assert welcome["inputs"] == [["name", ["string"]]] and welcome["output"] == ["string"]
    assert welcome["ensures"][2][2] == ["text", "\u8a2a\u5ba2"]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()

    def build(code, *, utf8_args=False):
        (work / "strings.c").write_bytes(code)
        # Raw entry points receive argv from the C runtime. Match the
        # Windows active code page used by the native project driver.
        extra = []
        if utf8_args and sys.platform == "win32":
            if msvc:
                extra = ["/link", "/MANIFEST:EMBED", "/MANIFESTINPUT:" + str(root / "bootstrap/utf8.manifest")]
            else:
                windres = Path(cc).with_name("windres.exe")
                invoke(windres if windres.exists() else "windres", "-I", root / "bootstrap",
                       root / "bootstrap/utf8.rc", "-o", "utf8.o")
                extra = ["utf8.o"]
        if msvc:
            invoke(cc, "/nologo", "/std:c11", "/I" + str(root / "bootstrap"), "strings.c", "/Festrings.exe", *extra)
        else:
            invoke(cc, "-std=c11", "-O1", "-I", root / "bootstrap", "strings.c", "-o", "strings.exe", *extra)
        return work / "strings.exe"

    limit = "\u540d" * 1365 + "a"
    for name, cases in [
        ("greeting", [(("",), "\u8a2a\u5ba2"), (("\u4e2d\u6587🙂",), "\u4e2d\u6587🙂"), (("42",), "42"),
                      (("--strict",), "--strict"), ((limit,), limit)]),
        ("matches", [(("\u8a2a\u5ba2", "\u8a2a\u5ba2"), "1"), (("42", "042"), "0"), (("", ""), "1"),
                     (("é", "e\u0301"), "0")]),
        ("display", [(("", "\u5099\u7528"), "\u5099\u7528"), (("a b", "z"), "a b")])
    ]:
        exe = build(invoke(clc, "emit-c", src, name, "--strict"))
        for args, result in cases:
            expected = (result + "\n").encode()
            assert invoke(clc, "run", src, name, *args, "--", "--strict").replace(b"\r\n", b"\n") == expected
            assert invoke(exe, *args).replace(b"\r\n", b"\n") == expected
        if name != "matches":
            bad, reason = ((limit + "b",), "string-length") if name == "greeting" else (("", ""), "precondition")
            invoke(clc, "run", src, name, *bad, "--strict", error=reason)
            rejected = subprocess.run([exe, *bad], cwd=work, capture_output=True, timeout=10)
            assert rejected.returncode == 2 and not rejected.stdout

    # A header and its implementation must agree on passing and returning
    # bounded values. The unterminated input must fail before any comparison.
    header = invoke(clc, "emit-header", src, "greeting", "--strict")
    for command in ("emit-module", "emit-parallel"):
        code = invoke(clc, command, src, "greeting", "--strict")
        assert code.startswith(header) and b"#include" not in code
        if not msvc:
            (work / "bare.c").write_bytes(code)
            invoke(cc, "-std=c11", "-ffreestanding", "-fno-builtin", "-nostdinc", "-fsyntax-only", "bare.c")
        exe = build(header + code + br"""
#include <string.h>
int main(void) {
    struct cl_string input = {{"Alice"}};
    struct cl_result_greeting r = cl_api_greeting(input);
    if (r.status || strcmp(r.value.data, "Alice")) return 1;
    memset(input.data, 'x', sizeof input.data);
    if (cl_api_greeting(input).status != 1) return 2;
    input.data[4096] = 0;
    r = cl_api_greeting(input);
    return r.status || memcmp(r.value.data, input.data, sizeof input.data);
}
""")
        assert not invoke(exe)

    order = (root / "examples/text_order.cl").read_text(encoding="utf-8")
    src.write_text(order, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    pairs = [("", ""), ("", "x"), ("a", "ab"), ("same", "same"), ("z", "aa"),
             ("Z", "a"), ("~", "é"), ("\u8a2a\u5ba2", "🙂"), ("é", "e\u0301"),
             ("x" * 4095 + "a", "x" * 4095 + "b"), ("x" * 4096, "x" * 4095)]
    for name in ("compareText", "earlier"):
        exe = build(invoke(clc, "emit-c", src, name, "--strict"))
        for left, right in pairs:
            for a, b in ((left, right), (right, left)):
                x, y = a.encode(), b.encode()
                expected = min(x, y) if name == "earlier" else str((x > y) - (x < y)).encode()
                assert invoke(clc, "run", src, name, a, b, "--strict").rstrip(b"\r\n") == expected
                assert invoke(exe, a, b).rstrip(b"\r\n") == expected
    for command in ("emit-module", "emit-parallel"):
        code = invoke(clc, command, src, "compareText", "--strict")
        assert b"#include" not in code
        exe = build(code + br"""
int main(void) {
    struct cl_string a = {{"\303\251"}}, b = {{"~"}};
    struct cl_result_compareText r = cl_api_compareText(a, b);
    if (r.status || r.value != 1 || cl_api_compareText(b, a).value != -1) return 1;
    for (int i = 0; i < 4096; ++i) a.data[i] = b.data[i] = 'x';
    if (cl_api_compareText(a, b).value != 0) return 2;
    b.data[4095] = 0;
    if (cl_api_compareText(b, a).value != -1) return 3;
    a.data[4096] = 'x';
    return cl_api_compareText(a, b).status != 1;
}
""")
        assert not invoke(exe)

    # Joining two unknown strings must preserve ordered contents, the
    # length sum and the provenance of a byte across a function call.
    join = (root / "examples/join.cl").read_text(encoding="utf-8")
    src.write_text(join, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for entry in ("join", "atBoundary"):
        exe = build(invoke(clc, "emit-c", src, entry, "--strict"))
        for a, b in (("", ""), ("", "a"), ("a", ""), ("\u8a2a\u5ba2", "🙂"), ("x"*4095, "z"), (limit, "")):
            if not b and entry == "atBoundary":
                invoke(clc, "run", src, entry, a, b, "--strict", error="precondition")
                continue
            expected = ((a+b).encode() if entry == "join" else str(b.encode()[0]).encode()) + b"\n"
            assert invoke(clc, "run", src, entry, a, b, "--strict").replace(b"\r\n", b"\n") == expected
            assert invoke(exe, a, b).replace(b"\r\n", b"\n") == expected
        assert subprocess.run([exe, limit, "a"], cwd=work, capture_output=True, timeout=10).returncode == 2
    for old, new, error in [
        ("#a + #b <= 4096", "#a <= 4096 - #b", None),
        ("#a + #b <= 4096", "#a + #b <= 4097", "string-length"),
        ("[a,b] = a + b", "[a,b] = b + a", "proof-required"),
        ("[a,b] = a + b", "[a] = a + b", "missing-dependency"),
        (" && #b > 0", "", "index-range"),
        ("text[#a]", "text[#a+1]", "index-range"),
    ]:
        src.write_text(join.replace(old, new), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # A range inside either operand has its own coordinate system.
    # The two additions must keep separate references to the same tag.
    segment = (root / "examples/message_segment.cl").read_text(encoding="utf-8")
    src.write_text(segment, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for path in (src, graph):
        refs = json.loads(invoke(clc, "context", path, "segment", "tag", "--links", "--strict"))
        site = next(s for s in refs["sites"] if s["kind"] == "return")
        assert site["depends"] == ["joined", "tag", "begin", "end"] and site["reads"] == [5, 1, 3, 4]
        nodes = site["links"]["nodes"]
        assert [v["op"] for v in nodes] == ["id", "#", "id", "+"] * 2 + ["span"]
        assert [v["binding"] for v in nodes if "binding" in v] == [1, 3, 1, 4, 5]
        assert nodes[-1]["inputs"] == [nodes[3]["id"], nodes[7]["id"]]
    for entry in ("segment", "plainSegment"):
        exe = build(invoke(clc, "emit-c", src, entry, "--strict"))
        for tag, message, i, j in [("", "", 0, 0), ("\u524d", "\u7532🙂\u4e59", 3, 7),
                                  ("abc", "\u8a2a\u5ba2", 1, 4), ("", limit, 0, 4096),
                                  (limit, "", 0, 0), ("x"*4095, "a", 0, 1),
                                  ("xyz", "abc", 3, 3)]:
            args = [tag, message] if entry == "segment" else [message, tag]
            args.extend([str(i), str(j)])
            expected = message.encode()[i:j] + b"\n"
            assert invoke(clc, "run", graph, entry, *args, "--strict").replace(b"\r\n", b"\n") == expected
            assert invoke(exe, *args).replace(b"\r\n", b"\n") == expected
    for mode in ("emit-module", "emit-parallel"):
        exe = build(invoke(clc, mode, graph, "segment", "--strict") + br"""
#include <string.h>
int main(void) {
    struct cl_string tag = {{"abc"}}, msg = {{"xyz"}};
    struct cl_result_segment r = cl_api_segment(tag, msg, 1, 3);
    if (r.status || strcmp(r.value.data, "yz")) return 1;
    if (!cl_api_segment(tag, msg, 1, 4).status || !cl_api_segment(tag, msg, 2, 1).status) return 2;
    memset(tag.data, 'a', 4093);
    if (cl_api_segment(tag, msg, 3, 3).status) return 3;
    tag.data[4093] = 'x';
    return cl_api_segment(tag, msg, 0, 0).status == 0;
}
""")
        assert not invoke(exe)
    for old, new, error in [
        ("#tag+begin:#tag+end", "begin+#tag:end+#tag", None),
        ("#tag+begin:#tag+end", "#tag+end:#tag+begin", "slice-range joined"),
        ("#tag+begin:#tag+end", "#tag+begin:#tag+end+1", "slice-range joined"),
        ("end <= #message", "end <= #tag", "slice-range joined"),
        ("begin == end || ", "", "index-range result"),
        ("[joined,tag,begin,end]", "[joined,begin,end]", "missing-dependency tag"),
        ("end - begin", "end", "proof-required Segment"),
    ]:
        src.write_text(segment.replace(old, new, 1), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # Keep the absolute form even when one piece is projected and the
    # other crosses the join. No upper bound on i other than #a is needed.
    across = """intent Pieces(a: string, b: string, i: 0..4096) -> string {
    uses []; requires #a + #b <= 4096 && i <= #a;
    ensures result == a + b;
}
fn pieces implements Pieces {
    let combined [a,b] = a + b;
    return [combined,i] = combined[0:i] + combined[i:#combined];
}"""
    src.write_text(across)
    invoke(clc, "check", src, "--strict")
    src.write_text(across.replace(" && i <= #a", ""))
    invoke(clc, "check", src, "--strict", error="slice-range combined")
    # An upper bound of zero does not imply that the index is zero.
    src.write_text(across.replace("0..4096", "-1..0").replace("result == a + b", "result == a")
                   .replace("[combined,i] = combined[0:i] + combined[i:#combined]", "[combined,i,a] = combined[i:#a]"))
    invoke(clc, "check", src, "--strict", error="slice-range combined")

    # A span is a value. Keep the two endpoint dependencies separate
    # and do not allow an empty or full range to bypass their checks.
    excerpt = (root / "examples/excerpt.cl").read_text(encoding="utf-8")
    src.write_text(excerpt, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert b'["span","text","begin","end"]' in graph.read_bytes()
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for path in (src, graph):
        refs = json.loads(invoke(clc, "context", path, "excerpt", "end", "--links", "--strict"))
        body = next(site for site in refs["sites"] if site["kind"] == "return")
        x, y, span = body["links"]["nodes"]
        assert body["depends"] == ["text", "begin", "end"] and body["reads"] == [1, 2, 3]
        assert (span["op"], span["access"], span["binding"]) == ("span", "read", 1)
        assert span["inputs"] == [x["id"], y["id"]] and (x["binding"], y["binding"]) == (2, 3)
    for entry in ("excerpt", "firstIn"):
        exe = build(invoke(clc, "emit-c", src, entry, "--strict"))
        for word, i, j in (("", 0, 0), ("abc", 3, 3), ("abc", 0, 3), ("A\u8a2a\u5ba2B", 1, 7), ("🙂", 1, 3),
                           (limit, 4095, 4096), (limit, 4096, 4096), (limit, 0, 4096),
                           ("abc", 2, 1), ("abc", 3, 4)):
            args = (word, str(i), str(j))
            content = word.encode("utf-8")
            if i > j or j > len(content) or (i == j and entry == "firstIn"):
                invoke(clc, "run", src, entry, *args, "--strict", error="precondition")
                failure = subprocess.run([exe, *args], cwd=work, capture_output=True, timeout=10)
                assert failure.returncode == 2 and not failure.stdout
                continue
            expected = (content[i:j] if entry == "excerpt" else str(content[i]).encode()) + b"\n"
            assert invoke(clc, "run", src, entry, *args, "--strict").replace(b"\r\n", b"\n") == expected
            assert invoke(exe, *args).replace(b"\r\n", b"\n") == expected
    for command in ("emit-module", "emit-parallel"):
        code = invoke(clc, command, src, "excerpt", "--strict")
        assert b"#include" not in code
        exe = build(code + br"""
#include <string.h>
int main(void) {
    struct cl_string src = {{"abcdef"}};
    struct cl_result_excerpt a = cl_api_excerpt(src, 1, 4);
    struct cl_result_excerpt b = cl_api_excerpt(src, 0, 2);
    src.data[1] = 'X';
    if (a.status || b.status || strcmp(a.value.data, "bcd") || strcmp(b.value.data, "ab")) return 1;
    if (!cl_api_excerpt(src, 2, 1).status || !cl_api_excerpt(src, 0, 7).status) return 2;
    return cl_api_excerpt(src, 6, 6).status;
}
""")
        assert not invoke(exe)
    for old, new, error in [
        ("begin <= end && ", "", "slice-range"),
        (" && end <= #text", "", "slice-range"),
        ("= text[begin:end];", "= text[end:begin];", "slice-range"),
        ("= text[begin:end];", "= text[begin:end+1];", "slice-range"),
        ("begin < end &&", "begin <= end &&", "index-range"),
        ("[text,begin,end]", "[text,begin]", "missing-dependency"),
        ("[text,begin,end]", "[text,end]", "missing-dependency"),
        ("[text,begin,end]", "[begin,end]", "missing-dependency"),
        ("text[begin:end]", "text[begin:end,1]", "arity"),
        ("text[begin:end]", "text[begin:end>begin]", "type"),
    ]:
        src.write_text(excerpt.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "excerpt", "--strict", error=error)
    for expr, result, error in [
        ("t[0:#t]", "t", None),
        ("t[#t:#t]", '""', None),
        ("t[#t+1:#t+1]", '""', "slice-range"),
        ("t[-1:0]", '""', "slice-range"),
        ("t[1:#t]", "t[0:#t-1]", "proof-required"),
        ("t[0:#t-1]", "t[0:#t-1]", None),
        ('t[1:#t] + "!"', 't[1:#t] + "!"', None),
    ]:
        src.write_text(f"intent Part(t:string)->string {{uses []; requires #t>=1; ensures result=={result};}}\n"
                       f"fn piece implements Part {{return [t]={expr};}}", encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # Reassembly after cutting through arbitrary byte positions, even
    # inside a UTF-8 encoding, must preserve all bytes and the length.
    restore = (root / "examples/reassemble.cl").read_text(encoding="utf-8")
    src.write_text(restore, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    exe = build(invoke(clc, "emit-c", src, "reassemble", "--strict"))
    for word, i, j in (("", 0, 0), ("abc", 0, 3), ("abc", 3, 3), ("A\u8a2a\u5ba2🙂B", 2, 9),
                       (limit, 0, 4096), (limit, 4095, 4095), (limit, 4096, 4096)):
        args = (word, str(i), str(j))
        expected = word.encode() + b"\n"
        assert invoke(clc, "run", src, "reassemble", *args, "--strict").replace(b"\r\n", b"\n") == expected
        assert invoke(exe, *args).replace(b"\r\n", b"\n") == expected
    for old, new, error in [
        ("left + middle + right", "left + (middle + right)", None),
        ("begin <= end && ", "", "slice-range"),
        (" && end <= #text", "", "slice-range"),
        ("[text,begin,end]", "[text,begin]", "missing-dependency"),
        ("result >= text", "result > text", "proof-required"),
    ]:
        src.write_text(restore.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "reassemble", "--strict", error=error)

    # The proof needs content equality, not just equal lengths. The
    # interior endpoints must also coincide, with no gaps or overlap.
    for args, pre, body, post, deps, error in [
        ("a:string,b:string", "a==b && #a>=4 && #b>=4", "a[0:2]+b[2:4]", "a[0:4]", "a,b", None),
        ("a:string,b:string", "#a==#b && #a>=4 && #b>=4", "a[0:2]+b[2:4]", "a[0:4]", "a,b", "proof-required"),
        ("a:string,i:0..4096,j:0..4096", "i==j && j<=#a && i<=#a", "a[0:i]+a[j:#a]", "a", "a,i,j", None),
        ("a:string,i:0..4096", "i<#a", "a[0:i]+a[i:#a]", "a && a[0:i]<result", "a,i", None),
        ("a:string,i:0..4096,j:0..4096,k:0..4096", "i<=j && j<k && k<=#a", "a[i:j]+a[j:k]",
         "a[i:k] && result>a[i:j]", "a,i,j,k", None),
        ("a:string", "#a>=4", "a[0:2]+a[2:4]", "a[0:4] && result>a[0:2]", "a", None),
        ("a:string", "#a>=4", "a[0:2]+a[2:4]", "a[0:4] && result>a[1:3]", "a", "proof-required"),
        ("a:string", "#a>=4", "a[2:4]+a[0:2]", "a[0:4]", "a", "proof-required"),
        ("a:string", "#a>=4", "a[0:2]+a[1:3]", "a[0:4]", "a", "proof-required"),
        ("a:string", "#a>=5", "a[0:2]+a[3:5]", "a[0:4]", "a", "proof-required"),
        ("a:string", "#a>=1", "a[0:#a]+a[0:1]", "a[0:#a]+a[0:1]", "a", "string-length"),
    ]:
        src.write_text(f"intent Join({args})->string {{uses []; requires {pre}; ensures result=={post};}}\n"
                       f"fn join implements Join {{return [{deps}]={body};}}", encoding="utf-8")
        invoke(clc, "emit-c", src, "join", "--strict", error=error)

    # Concrete witnesses for literal span constraints are proposals.
    # Overlapping conditions must all hold on one replay of the guard.
    tagged = (root / "examples/tagged.cl").read_text(encoding="utf-8")
    src.write_text(tagged, encoding="utf-8")
    exe = build(invoke(clc, "emit-c", src, "payload", "--strict"))
    for word in ("", "TXT", "BAD:abcd", "TXT:", "TXT:\u8cc7\u6599🙂", "TXT:" + "x" * 4092):
        if not word.startswith("TXT:"):
            invoke(clc, "run", src, "payload", word, "--strict", error="precondition")
            bad = subprocess.run([exe, word], cwd=work, capture_output=True, timeout=10)
            assert bad.returncode == 2 and not bad.stdout
        else:
            expected = word[4:].encode() + b"\n"
            assert invoke(clc, "run", src, "payload", word, "--strict").replace(b"\r\n", b"\n") == expected
            assert invoke(exe, word).replace(b"\r\n", b"\n") == expected
    for condition, error in [
        ('text[0:2]+text[2:4] == "ABCD"', None),
        ('text[0:2]+text[2:4] == "ABCD" && text[2] == 88', "domain-unproved"),
        ('text[1:2] == "x"', None),
        ('text[#text-1:#text] == "x"', None),
        ('text[1:4] == "\u5b57"', None),
        ('text[0:2] == "AB" && text[1:3] == "BC"', None),
        ('text[0:2] == "AB" && text[1:3] == "XX"', "domain-unproved"),
        ('text[0:2] == "AB" && text[1] == 66', None),
        ('text[0:2] == "AB" && text[1] == 88', "domain-unproved"),
        ('text[1:2] == "xx"', "empty-domain"),
    ]:
        src.write_text(tagged.replace('text[0:4] == "TXT:"', condition), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # Repeating a nonconstant length expression must leave enough proof
    # budget for the strict bound, without accepting the adjacent false one.
    expr = "#a" + "+1" * 60
    for bound, error in ((59, None), (60, "postcondition")):
        src.write_text(f"intent Wide(a:string)->0..5000 {{uses []; ensures result=={expr} && result>#a+{bound};}}\n"
                       f"fn wide implements Wide {{return [a]={expr};}}", encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)

    # The offsets may be combined only after checking each intermediate.
    label = (root / "examples/label.cl").read_text(encoding="utf-8")
    src.write_text(label, encoding="utf-8")
    assert b"1 symbolic path)" in invoke(clc, "check", src, "--strict")
    # The same postcondition result owns the byte and span reads, even
    # though their indices are independent dependency nodes.
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for path in (src, graph):
        refs = json.loads(invoke(clc, "context", path, "label", "result", "--links", "--strict"))
        site = next(s for s in refs["sites"] if s["kind"] == "ensures")
        assert site["reads"] == [2, 1] and site["writes"] == []
        assert [(node["op"], node["binding"], node["access"], len(node["inputs"]))
                for node in site["links"]["nodes"] if node["op"] in ("at", "span")] == [
                    ("at", 2, "read", 1), ("at", 2, "read", 1), ("span", 2, "read", 2)]
    exe = build(invoke(clc, "emit-c", graph, "roundTrip", "--strict"))
    for word in ("", "][", "\u8a2a\u5ba2🙂", "x" * 4094):
        assert invoke(clc, "run", src, "roundTrip", word, "--strict").rstrip(b"\r\n") == word.encode()
        assert invoke(exe, word).rstrip(b"\r\n") == word.encode()
    invoke(clc, "run", graph, "roundTrip", "x" * 4095, "--strict", error="precondition")
    for mode in ("emit-module", "emit-parallel"):
        exe = build(invoke(clc, mode, graph, "roundTrip", "--strict") + br"""
#include <string.h>
int main(void) {
    struct cl_string arg = {{"[\350\250\252]"}};
    struct cl_result_roundTrip r = cl_api_roundTrip(arg);
    if (r.status || strcmp(r.value.data, arg.data)) return 1;
    memset(arg.data, 'a', 4094);
    arg.data[4094] = 0;
    r = cl_api_roundTrip(arg);
    if (r.status || strcmp(r.value.data, arg.data)) return 2;
    arg.data[4094] = 'b';
    return cl_api_roundTrip(arg).status == 0;
}
""")
        assert not invoke(exe)
    # A partial observation is not a unique definition of a string.
    for clause, reason in [('result[0:0] == ""', "intent-uniqueness-unproved"),
                           ('result == result[0:#result]', "intent-uniqueness-unproved"),
                           ('result == name && result[0] == name[0]', "index-range result")]:
        src.write_text(label.replace("ensures result == name;", f"ensures {clause};"), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=reason)
    for value in ("result[0] == 0", 'result[0:0] == ""'):
        src.write_text(f"intent Count()->0..1 {{uses []; ensures result == 0 && {value};}}\n"
                       "fn count implements Count {return [] = 0;}")
        invoke(clc, "check", src, "--strict", error="type result")
    # Check both associations and the absolute offset after a right turn.
    for expression in ("(a + b) + c", "a + (b + c)"):
        parts = f"""intent Pack(a: string, b: string, c: string) -> string {{
    uses [];
    requires #a + #b <= 4096 && #b + #c <= 4096 &&
        #a + #b + #c <= 4096 && #a + (#b + #c) <= 4096;
    ensures result == {expression} && result[0:#a] == a &&
        result[#a:#a+#b] == b && result[#a+#b:#result] == c;
}}
fn pack implements Pack {{ return [a,b,c] = {expression}; }}"""
        src.write_text(parts)
        invoke(clc, "check", src, "--strict")
        src.write_text(parts.replace("result[#a:#a+#b] == b", "result[#a:#a+#b] == a"))
        invoke(clc, "check", src, "--strict", error="proof-required")
    for old, new, error in [
        ("result[0] == 91", "result[0] == 93", "proof-required"),
        ("result[#result-1]", "result[#result]", "index-range result"),
        ("result[1:#result-1]", "result[1:#result]", "proof-required"),
        ("result[1:#result-1]", "result[1:#wrapped]", "unknown-value wrapped"),
        ("[wrapped] =", "[] =", "missing-dependency wrapped"),
        ("#name + 2", "#name + 3", "proof-required"),
        ("#name + 2", "2 - #name", "proof-required"),
        ("> #name + 1", "< #name + 1", "proof-required"),
        ("> #name + 1", "> #name + 2", "proof-required"),
        ("#name + 1", "#name + 2147483647 - 2147483646", "overflow"),
        ("4094", "4095", "string-length"),
    ]:
        src.write_text(label.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "label", "--strict", error=error)
    # Use the compiler's own formatter to check the combined width.
    formatter = (root / "compiler/unit_rules.cl").read_text(encoding="utf-8")
    # The standalone ArgType contract has no imports. Other formatters use MathOp.
    formatter = formatter[formatter.index("intent ArgType("):formatter.index("\n}", formatter.index("proc argType ")) + 2]
    assert "14 + #name + 2" in formatter
    src.write_text(formatter.replace("14 + #name + 2", "#name + 16"), encoding="utf-8")
    invoke(clc, "check", src, "--strict")

    # The left operand is a prefix. Only a proven nonempty suffix
    # implies strict order. Equal byte counts never establish a prefix.
    prefix_case = (root / "examples/prefix.cl").read_text(encoding="utf-8")
    src.write_text(prefix_case, encoding="utf-8")
    assert b"2 symbolic paths" in invoke(clc, "check", src, "--strict")
    for old, new in [
        ("result >= prefix", "result > prefix"),
        ("result >= prefix", "result >= suffix"),
        ("prefix < result", "prefix > result"),
        ("result >= prefix", "result != prefix"),
        ("result >= prefix", "prefix > result"),
        ("result >= prefix", "(#prefix != #suffix || result >= suffix)"),
    ]:
        src.write_text(prefix_case.replace(old, new), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error="proof-required")
    src.write_text(prefix_case.replace("result >= prefix", "prefix <= result")
                   .replace("prefix < result", "result > prefix && result != prefix"), encoding="utf-8")
    invoke(clc, "check", src, "--strict")

    # A return value must own its bytes through later calls, branch
    # temporaries and assignment to the same variable in an outer scope.
    src.write_text(join + """
intent Bracket(s:string) -> string {
    uses [Join]; requires #s<=4094; ensures result == ("[" + s) + "]";
}
proc bracket implements Bracket {
    [s,join] var x:string = join("[",s);
    [x] x = x + "]";
    [x] return x;
}
intent Both(a:string,b:string) -> string {
    uses [Join]; requires #a<=2047 && #b<=2047; ensures result == (a+"1")+(b+"2");
}
fn both implements Both {
    let left [a,join] = join(a,"1");
    let right [b] = b+"2";
    return [left,right,join] = join(left,right);
}
""", encoding="utf-8")
    assert invoke(clc, "run", src, "bracket", "X", "--strict").strip() == b"[X]"
    assert invoke(build(invoke(clc, "emit-c", src, "bracket", "--strict")), "X").strip() == b"[X]"
    for command in ("emit-module", "emit-parallel"):
        code = invoke(clc, command, src, "both", "--strict")
        assert b"#include" not in code and b"abort()" not in code
        exe = build(code + br"""
int main(void) {
    struct cl_string a={{"A"}}, b={{"B"}};
    struct cl_result_both r = cl_api_both(a,b);
    struct cl_result_both other = cl_api_both(b,a);
    return r.status || other.status || cl_text_different(r.value.data,"A1B2")
        || cl_text_different(other.value.data,"B1A2");
}
""")
        assert not invoke(exe)

    # Stored lengths and current aliases of a text must use the same
    # proof of emptiness. Reassigning a local changes its origin.
    initial = (root / "examples/first_byte.cl").read_text(encoding="utf-8")
    src.write_text(initial, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    exe = build(invoke(clc, "emit-c", src, "firstOrZero", "--strict"))
    for value in ("", "A", " ", "\u8a2a\u5ba2", "🙂", "x" * 4096):
        expected = value.encode()[0] if value else 0
        assert int(invoke(clc, "run", src, "firstOrZero", value, "--strict")) == expected
        assert int(invoke(exe, value)) == expected
    for old, new, error in [('text > ""', '"" < text', None),
                            ('text > ""', 'text >= ""', "assertion"),
                            ("return text[0]", "return text[1]", "index-range")]:
        src.write_text(initial.replace(old, new))
        invoke(clc, "check", src, "--strict", error=error)
    assign = """intent Pick(s: string, t: string) -> 1..255 {
    uses [];
    requires s > "";
    ensures result == s[0];
}
proc pick implements Pick {
    [s] var label: string = s;
    CHANGE
    [label] return label[0];
}
"""
    for change, error in [("", None), ('[] label = "";', "index-range"), ("[t] label = t;", "index-range")]:
        src.write_text(assign.replace("CHANGE", change))
        invoke(clc, "check", src, "--strict", error=error)

    # A nonempty lower bound in a callee contract guarantees a first
    # byte, but the bound may be empty if the caller drops its guard.
    through_call = """intent Later(a: string, b: string) -> string {
    uses [];
    ensures result >= a && result >= b && (result == a || result == b);
}
fn later implements Later {
    return [a,b] = a < b ? b : a;
}
intent Initial(a: string, b: string) -> 0..1 {
    uses [Later];
    requires a > "";
    ensures result == 1;
}
fn initial implements Initial {
    let value [a,b,later] = later(a,b);
    return [value] = value[0] > 0 ? 1 : 0;
}
"""
    src.write_text(through_call)
    invoke(clc, "check", src, "--strict")
    src.write_text(through_call.replace('requires a > "";', ""))
    invoke(clc, "check", src, "--strict", error="index-range")

    # Guard witnesses must be real strings. Length and intern order cannot
    # imply byte order, even via a postcondition in a separate function.
    for guard, value, deps, error in [
        ("a < b && b < c", "a < c", "a,c", None),
        ("a < b && b == c", "a < c", "a,c", None),
        ("a < b && !(b != c)", "a != c", "a,c", None),
        ("a <= b && b == c", "a < c", "a,c", "proof-required"),
        ("a <= b && b <= a", "a == b", "a,b", None),
        ("a <= b && a != b", "a < b", "a,b", None),
        ("a >= b && a != b", "a > b", "a,b", None),
        ("a >= b && a != b", "#a > 0", "a", None),
        ("a < b", "#b > 0", "b", None),
        ("a < b", "#a > 0", "a", "proof-required"),
        ("a <= b", "#b > 0", "b", "proof-required"),
        ('a <= ""', "#a == 0", "a", None),
        ('a > "" && #a == 0', "#a > 0", "a", "empty-domain"),
        ('a > "" && a[0] == 65', "a[0] == 65", "a", None),
        ('a >= "A" && a != "A"', 'a > "A"', "a", None),
        ('a >= "a" && a >= "z" && a < "zz"', "#a > 0", "a", None),
        ('a >= "\u8a2a\u5ba2" && a > "\u8a2a\u5ba2"', "#a > 0", "a", None),
        ('a > "a" && a < "b"', "a[0] > 0", "a", None),
        ('a > "z" && #a == 1', "a[0] > 0", "a", None),
        ('a >= "' + "x" * 4096 + '"', "#a > 0", "a", None),
        ("a != b && a <= b", "a < b", "a,b", None),
        ("#a == 1 && #b == 1 && a < b", "a != b", "a,b", None),
        ('a > "z"', 'a > ""', "a", None),
        ('a == "z" && b == "aa"', "b < a", "a,b", None),
        ('a == "z" && b == "aa"', "a < b", "a,b", "proof-required"),
        ("a < b", "#a <= #b", "a,b", "proof-required"),
        ("a < b && b < a", "a < b", "a,b", "empty-domain"),
        ("a < b && a == b", "a < b", "a,b", "empty-domain"),
        ('a < ""', 'a != ""', "a", "empty-domain"),
    ]:
        src.write_text(f"""intent Order(a:string, b:string, c:string) -> 0..1 {{
    uses []; requires {guard}; ensures result == 1;
}}
fn order implements Order {{ return [{deps}] = {value} ? 1 : 0; }}
""", encoding="utf-8")
        invoke(clc, "check", src, "--strict", error=error)
    imported = """intent Floor(a: string, b: string) -> string {
    uses [];
    ensures result <= a && result <= b && (result == a || result == b);
}
fn floor implements Floor {
    return [a,b] = a <= b ? a : b;
}
intent Caller(a:string,b:string) -> 0..1 { uses [Floor]; ensures result == 1; }
fn caller implements Caller { return [a,b,floor] = floor(a,b) <= a ? 1 : 0; }"""
    src.write_text(imported)
    invoke(clc, "check", src, "--strict")
    src.write_text(imported.replace("floor(a,b) <= a", "#floor(a,b) <= #a"))
    invoke(clc, "check", src, "--strict", error="proof-required Caller")

    for old, new, error in [
        ('return [name]', 'return []', 'missing-dependency'),
        ('name: string', 'name[2]: string', 'string-array'),
        ('var label: string', 'var label: 0..1', 'type'),
        ('name == ""', 'name == 0', 'type'),
        ('name == ""', 'name < 1', 'type'),
        ('name == ""', 'name', 'type'),
        ('? "\u8a2a\u5ba2" : name', '? 0 : name', 'type'),
        ('? "\u8a2a\u5ba2" : name', '? "\u8a2a\u5ba2" : name + "!"', 'string-length'),
        ('? "\u8a2a\u5ba2" : name', '? "\u8a2a\u5ba2" : name + 1', 'type'),
        ('fallback != ""', 'fallback == "x" && fallback != "x"', 'empty-domain'),
        ('ensures result == (name == "" ? "\u8a2a\u5ba2" : name);', 'ensures result == result;', 'intent-uniqueness-unproved'),
    ]:
        assert old in source
        src.write_text(source.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "welcome", "--strict", error=error)
    src.write_text(source.replace('return [name] = name == "" ? "\u8a2a\u5ba2" : name;', 'return [name] = name;'),
                   encoding="utf-8")
    bad = subprocess.run([clc, "diagnose", src, "--strict"], cwd=work, capture_output=True, timeout=10)
    assert bad.returncode == 1 and json.loads(bad.stdout)["counterexample"] == {"name": ""}

    # Escaped literal bytes round-trip even when they resemble C trigraphs.
    src.write_text(source.replace("\u8a2a\u5ba2", r'??/\"\\\t'), encoding="utf-8")
    exe = build(invoke(clc, "emit-c", src, "welcome", "--strict"))
    assert invoke(exe, "").replace(b"\r\n", b"\n") == b'??/"\\\t\n'
    src.write_text(source + """
unverified proc main() uses [put,welcome] {
    [put,welcome] put(welcome(""));
    [] return 0;
}
""", encoding="utf-8")
    assert invoke(build(invoke(clc, "emit-c", src, "main"))) == "\u8a2a\u5ba2".encode()


    # A stream is one explicit output effect. Keep both calls in the graph
    # and check the entire typed boundary before exposing any result byte.
    direct = (root / "examples/stream.cl").read_text(encoding="utf-8")
    src.write_text(direct, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src))
    src.write_bytes(invoke(clc, "source", graph))
    assert invoke(clc, "graph", src) == graph.read_bytes()
    invoke(clc, "emit-c", src, "main", "--strict", error="unverified-forbidden")
    for path in (src, graph):
        site = json.loads(invoke(clc, "context", path, "main", "--links"))["sites"][0]
        assert site["kind"] == "stream" and site["calls"] == site["depends"] == ["put", "fieldLine", "nargs", "arg"]
        producer, sink = site["links"]["nodes"][-2:]
        assert producer["callee"] == "fieldLine" and sink["callee"] == "put" and sink["inputs"] == [producer["id"]]
    code = invoke(clc, "emit-c", src, "main")
    assert code == invoke(clc, "emit-c", graph, "main")
    exe = build(code, utf8_args=True)
    assert invoke(exe).replace(b"\r\n", b"\n") == b"name=\n"
    for name in ("\u5c0f\u6797🙂", "a"*4090, "\u8a2a"*1362 + "🙂"):
        assert invoke(exe, name).replace(b"\r\n", b"\n") == b"name=" + name.encode() + b"\n"
    for width, error in [(4091, b"precondition"), (4097, b"string-length")]:
        r = subprocess.run([exe, "x"*width], cwd=work, capture_output=True, timeout=10)
        assert r.returncode and not r.stdout and error in r.stderr, r
    for old, new, error in [
        ("fn fieldLine", "unverified fn fieldLine", "stream-result"),
        ("ensures", "allows", "stream-result"),
        ("stream put(fieldLine", "stream num(fieldLine", "stream-output"),
        ("stream put(fieldLine", "stream put(0,fieldLine", "stream-output"),
        ("[put,fieldLine,nargs,arg] stream", "[fieldLine,nargs,arg] stream", "missing-dependency put"),
        ("[put,fieldLine,nargs,arg] stream", "[put,nargs,arg] stream", "missing-dependency fieldLine"),
        ("uses [put,fieldLine", "uses [fieldLine", "missing-dependency put"),
    ]:
        src.write_text(direct.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "main", error=error)

    # Widths may be regrouped in the proof. Preserve the actual contents,
    # operand order and the original remaining-capacity inequality.
    formatter = direct.split("unverified proc")[0]
    join = 'key + "=" + value + "\\n"'
    for old, new, error in [
        ("#key + #value <= 4094", "#value + 2 + #key <= 4096", None),
        ("#key + #value <= 4094", "2 + (#value + #key) <= 4096", None),
        ("#key + #value + 2", "#value + 1 + #key + 1", None),
        (join, 'key + ("=" + value) + "\\n"', None),
        (join, '"=" + key + value + "\\n"', None),
        ("4094", "4095", "string-length"),
        ("#key + #value <= 4094", "#key + 2 + #value <= 4097", "string-length"),
        ("#value + 2", "#value + 1", "proof-required"),
        ("return [key,value] = " + join, 'return [key,value] = value + "=" + key + "\\n"', "proof-required"),
        ("return [key,value] = " + join, 'return [key,value] = key + ":" + value + "\\n"', "proof-required"),
    ]:
        assert old in formatter
        src.write_text(formatter.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "fieldLine", "--strict", error=error)
    for guard in ("#a+1<=4096-#b", "#b<=4096-(#a+1)"):
        src.write_text(f"""intent Pair(a:string, b:string) -> string {{
    uses []; requires #a<=4095 && {guard}; ensures result == a+":"+b;
}}
fn pair implements Pair {{ return [a,b] = a+":"+b; }}
""", encoding="utf-8")
        invoke(clc, "check", src, "--strict")
        src.write_text(src.read_text(encoding="utf-8").replace("4096-", "4097-"), encoding="utf-8")
        invoke(clc, "check", src, "--strict", error="string-length")

    # No output handle is allocated. Keep left-to-right evaluation,
    # ordinary handle allocation and nested capture observable.
    src.write_text(direct[:direct.index("unverified proc")] + """
intent Zero() -> string { uses []; ensures result == ""; }
fn zero implements Zero { return [] = ""; }
unverified proc mark(x) uses [put] { [put,x] put(x); [x] return x; }
unverified proc main() uses [put,capture,finish,fieldLine,mark,zero,num] {
    [put,zero] stream put(zero());
    [capture] capture();
    [put,fieldLine,mark] stream put(fieldLine(mark("K"),mark("V")));
    [finish] var saved = finish();
    [put,saved] put(saved);
    [num,saved] num(saved);
    [put,fieldLine] put(fieldLine("K","V"));
    [num,fieldLine] num(fieldLine("K","V"));
    [] return 0;
}
""", encoding="utf-8")
    assert invoke(build(invoke(clc, "emit-c", src, "main"))).replace(b"\r\n", b"\n") == b"KVK=V\n3K=V\n4"

    # 41^3 different results exceed the entire runtime handle table.
    # Only the individual input letters may enter that table.
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcde"
    src.write_text("""intent Trio(a: string, b: string, c: string) -> string {
    uses []; requires #a == 1 && #b == 1 && #c == 1;
    ensures result == a + b + c && #result == 3;
}
fn trio implements Trio { return [a,b,c] = a + b + c; }
unverified proc main() uses [put,trio,part] {
    [] var chars = "ALPHABET";
    [] var i = 0;
    [i] while (i<68921) {
        [put,trio,part,chars,i] stream put(trio(part(chars,i/1681,1),part(chars,i/41%41,1),part(chars,i%41,1)));
        [i] i = i+1;
    }
    [] return 0;
}
""".replace("ALPHABET", alphabet), encoding="utf-8")
    expected = "".join(x+y+z for x in alphabet for y in alphabet for z in alphabet).encode()
    assert invoke(build(invoke(clc, "emit-c", src, "main"))) == expected


def check_intent():
    src, graph = work / "intent.cl", work / "intent.json"
    template = """intent Identity(x: 0..1000000) -> 0..1000000 {
    uses [];
    ensures result == x;
}
fn identity implements Identity { return [x] = x; }
"""
    for weak in ["result == result", "result >= 0", "result == x || x > 999999",
                 "result >= x", "result == x || result == x + 1"]:
        src.write_text(template.replace("result == x", weak))
        invoke(clc, "check", src, error="intent-uniqueness-unproved")
    for strong in ["result + 7 == x + 7", "result >= x && result <= x", "2 * result == x + x",
                   "3 * result == x + x + x", "x + x + x == 3 * result"]:
        src.write_text(template.replace("result == x", strong))
        invoke(clc, "check", src, "--strict")

    # These i64 inputs exceed the affine box. Uniqueness must still follow
    # from injectivity, including when only one side contains the result.
    def wide(claim, extra="", guard="", *, bounds="0..100000000000000000", value="x",
             caller=None, forward="", error=None):
        deps = "x" if value == "x" else ""
        program = f"""intent Identity<i64>(x: {bounds}{extra}) -> {bounds} {{
    uses []; {guard} ensures {claim};
}}
fn identity implements Identity {{ return [{deps}] = {value}; }}
"""
        if caller is not None:
            program += f"""intent Caller<i64>(x: {bounds}{extra}) -> {bounds} {{
    uses [Identity]; {guard} ensures result == {caller};
}}
fn caller implements Caller {{ return [identity,x{forward}] = identity(x{forward}); }}
"""
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)

    for claim in ["7 - result == 7 - x", "(result + 7) * 3 == 3 * (7 + x)",
                  "result <= x && result + 7 == x + 7"]:
        wide(claim)
    # The parent can recover x from either form of doubling or a square
    # on a single half-axis, even at the largest representable square.
    for claim in ["2 * result == x + x", "result + result == 2 * x", "result + result == x * 2",
                  "-(-2) * result == x + x", "result + result == x * -(-(2))"]:
        wide(claim, caller="x")
    # Numeric cancellation is local to the proof. Keep unary nodes in the
    # public graph even when the matching factor is a signed literal.
    wide("result * -(1) == -(1) * x", caller="x")
    wide("-(2) * result == x * -2", caller="x")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert json.loads(graph.read_bytes())["functions"][0]["ensures"] == [
        "==", ["*", ["-", 2], "result"], ["*", "x", -2]]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    wide("result * -(1) == 1 * 1", bounds="-1..1", value="-1", caller="1", error="proof-required Caller")
    for bounds in ["0..3037000499", "-3037000499..0"]:
        wide("result * result == x * x", bounds=bounds, caller="x")
    # A written square supplies its literal root only on the correct
    # half-axis. Zero is unique even when the result range spans both.
    for n, bounds in [(3037000499, "0..3037000499"), (-3037000499, "-3037000499..0")]:
        wide(f"result * result == {n} * {n}", bounds=bounds, value=str(n), caller=str(n))
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        invoke(clc, "check", graph, "--strict")
    for zero in ("0", "0 * 0"):
        wide("result * result == " + zero, bounds="-9223372036854775808..9223372036854775807",
             value="0", caller="0")
    wide("result * result == 4 * 4", bounds="-4..4", value="4", error="intent-uniqueness-unproved")
    wide("result * result == -4 * -4", bounds="0..4", value="4", caller="-4", error="proof-required Caller")
    wide("result * result == 4", bounds="0..4", value="2", caller="4", error="proof-required Caller")
    wide("result * result == 0", bounds="-1..1", value="1", error="postcondition Identity")
    wide("result * result == 3037000500 * 3037000500", value="0", error="overflow")
    # Opposite half-axes touch at zero. Only the nonnegative root is
    # permitted, so the caller's claim fails at x = -1.
    src.write_text("""intent Root<i64>(x: -1..0) -> 0..1 {
    uses []; ensures result * result == x * x;
}
fn root implements Root { return [x] = x < 0 ? 1 : 0; }
intent Caller<i64>(x: -1..0) -> -1..1 { uses [Root]; ensures result == x; }
fn caller implements Caller { return [root,x] = root(x); }
""")
    invoke(clc, "check", src, "--strict", error="proof-required Caller")
    wide("result + y*y == x + y*y", ", y: 0..10")
    wide("result * factor == factor * x", ", factor: -3..-1")
    product = "result * factor == x * factor"
    wide(product, ", factor: -3..3", "requires factor != 0;")
    for guard in ["factor >= 1", "-1 >= factor", "factor == -2"]:
        wide(product, ", factor: -3..3", f"requires {guard};", caller="x", forward=",factor")
    cell_product = "result * a[i] == a[i] * x"
    wide(cell_product, ", a[2]: 1..3, i: 0..1", caller="x", forward=",a,i")
    wide(cell_product, ", a[2]: -3..3, i: 0..1", "requires i >= 0 && 1 <= a[i];",
         caller="x", forward=",a,i")
    # The caller must recover x through a product even when k crosses
    # zero in the declared range. Both possible arms must exclude zero.
    both = ", k: -3..3, z: -3..3"
    for base, premise in [
        ("k", "k < 0 || k > 0"), ("k", "!(k == 0)"),
        ("k", "!(k <= 0 && 0 <= k)"), ("k", "z > 0 ? k >= 1 : k <= -1"),
        ("k", "k == 0 ? k != 0 : z >= 0"), ("k", "z > 0 && k < 0 || z <= 0 && k > 0"),
        ("k", "k != 0 && z >= 0"), ("k", "!(k == 0 || z > 0)"),
        ("k", "k != 0 ? z >= 0 : k > 0"), ("k", "k == 0 ? k < 0 : z >= 0"),
        ("(-k)", "k != 0"), ("k", "-k != 0"),
        ("(k-z)", "k != z"), ("(k-z)", "z > k || k > z"),
        ("(k-z)", "!(z == k)"), ("(k-z)", "k-z != 0"), ("(k+1)", "0 != k+1")]:
        wide(f"result * {base} == {base} * x", both, f"requires {premise};", caller="x", forward=",k,z")
    wide(cell_product, ", a[2]: -3..3, i: 0..1", "requires a[i] < 0 || a[i] > 0;",
         caller="x", forward=",a,i")
    wide("result * (a[i]-a[j]) == x * (a[i]-a[j])", ", a[2]: -3..3, i: 0..1, j: 0..1",
         "requires a[i] != a[j];", caller="x", forward=",a,i,j")
    wide("2 * (7 - result) == 0", value="7")
    # A unique solution alone does not let a caller substitute the RHS.
    wide("2 * (7 - result) == 0", value="7", caller="0", error="proof-required Caller")

    ambiguous = "intent-uniqueness-unproved"
    # Unknown is distinct from false, especially below negation. A zero
    # multiplier still admits a second answer for at least one valid input.
    for base, premise in [
        ("k", "k < 0 || z > 0"), ("k", "!(z == 0)"), ("k", "!(k != 0 && z == 0)"),
        ("k", "!(k != 0 || z == 0)"), ("k", "z > 0 ? k != 0 : k >= 0"),
        ("k", "k == 0 ? z != 0 : k > 0"), ("(-k)", "k <= 0"),
        ("k", "k == 0 || z > 0"), ("k", "k != 0 ? k > 0 : z >= 0"),
        ("k", "z > 0 ? k > 0 : k <= 0"),
        ("(k-z)", "k >= z"), ("(k-z)", "k != x"), ("(k+z)", "k != z"),
        ("(k+1)", "k != 0"), ("(k-z)", "k != z || k == 0")]:
        wide(f"result * {base} == {base} * x", both, f"requires {premise};", error=ambiguous)
    wide(cell_product, ", a[2]: -3..3, i: 0..1", "requires a[i] < 0 || a[0] > 0;", error=ambiguous)
    wide("result * (a[i]-a[j]) == x * (a[i]-a[j])", ", a[2]: -3..3, i: 0..1, j: 0..1",
         "requires a[0] != a[1];", error=ambiguous)
    wide("result * k == x * k", both, "requires k < 0 || k > 0;", bounds="0..9223372036854775807",
         error="overflow")
    wide("result * -(0) == -(0) * x", error=ambiguous)
    wide("result * -(factor) == x * -(factor)", ", factor: -1..1", error=ambiguous)
    wide(product, ", factor: -3..3", error=ambiguous)
    wide(product, ", factor: -3..3", "requires factor != 0 || x == 0;", error=ambiguous)
    wide(product, ", factor: -3..3, z: -3..3", "requires z != 0;", error=ambiguous)
    for guard in ["factor >= 0", "1 >= factor", "factor != 1"]:
        wide(product, ", factor: -3..3", f"requires {guard};", error=ambiguous)
    wide(cell_product, ", a[2]: -3..3, i: 0..1", "requires a[0] >= 1;", error=ambiguous)
    # With a[1]=2 and a[2]=1 either result satisfies the product.
    wide("result * a[result] == x * a[x]", ", a[3]: 1..2", bounds="1..2", error=ambiguous)
    for claim in ["result * 0 == x * 0", "result / 2 == x / 2", "result % 7 == x % 7",
                  "result - result == x - x", "result + 7 == x + 7 || result == 0"]:
        wide(claim, error=ambiguous)
    wide("result * result == x * x", bounds="-10..10", error=ambiguous)
    # Even with a nonnegative result, shifting before squaring admits 0 and 2.
    wide("(result - 1) * (result - 1) == 1", bounds="0..2", value="0", error=ambiguous)
    wide("result + y >= x + y && result + y <= x + z", ", y: 0..1, z: 2..3",
         bounds="0..10", error=ambiguous)
    wide("result - 7 == 7 - x", error="proof-required")

    # Cancelling 7 must not hide the original addition at MAX - 6.
    wide("result + 7 == x + 7", bounds=f"0..{(1 << 63) - 8}")
    wide("result + 7 == x + 7", bounds=f"0..{(1 << 63) - 7}", error="overflow")
    wide("result + 7 == x + 7", bounds=f"0..{(1 << 63) - 1}", error="overflow")
    # The first negation must be defined even if a second one cancels it.
    wide("result * -9223372036854775808 == x * -9223372036854775808", bounds="0..1", caller="x")
    wide("result * -(-(-9223372036854775808)) == x * -(-(-9223372036854775808))",
         bounds="0..1", error="overflow")
    src.write_text(template.replace("result == x", "result * -(-2147483648) == x * -(-2147483648)"))
    invoke(clc, "check", src, "--strict", error="overflow")

    src.write_text(template.replace("uses [];", "uses []; requires 2 * x == 123456;"))
    invoke(clc, "check", src, "--strict")
    src.write_text(template.replace("uses [];", "uses []; requires 2 * x == 123457;"))
    invoke(clc, "check", src, error="domain-unproved")
    for condition in ["x == y && y == 5", "2 * x + y == 11", "x + y == 10 && x - y == 0"]:
        src.write_text(template.replace("x: 0..1000000", "x: 0..10, y: 0..10").replace(
            "uses [];", "uses []; requires " + condition + ";"))
        invoke(clc, "check", src, "--strict")

    def entry_pair(guard, solution=None, bounds="x: 0..100000, y: 0..100000"):
        src.write_text(f"""intent Pair({bounds}) -> -100000..100000 {{
    uses []; requires {guard}; ensures result == x-y;
}}
fn pair implements Pair {{ return [x,y] = x-y; }}
""")
        if solution is None:
            invoke(clc, "check", src, "--strict", error="domain-unproved Pair")
            return
        x, y = solution
        invoke(clc, "check", src, "--strict")
        assert int(invoke(clc, "run", src, "pair", str(x), str(y), "--strict")) == x-y

    # Derive a bound before choosing a witness for the sum. A negative
    # factor reverses the endpoint, regardless of the order of guards.
    entry_pair("2*x < 8 && x+y == 13", (3, 10))
    entry_pair("x+y == 13 && x * -2 > -8", (3, 10))
    pair = "2*x + 3*y == 13 && 5*x + 7*y == 31"
    entry_pair(pair, (2, 3))
    entry_pair("-3*x + 2*y == 29 && 4*x + 5*y == 15", (-5, 7), "x: -100..-1, y: 4..99")
    # A redundant parallel equation leaves the solution intact.
    entry_pair("4*x + 6*y == 26 && " + pair, (2, 3))
    entry_pair("2*x + 3*y == 13 && 4*x + 6*y == 28")
    # Each system has just one fractional coordinate. Never round it.
    entry_pair("3*x + 2*y == 13 && 5*x + 4*y == 24")
    entry_pair("2*x + 3*y == 13 && 4*x + 5*y == 24")
    entry_pair(pair + " && x%2 == 1")
    # Coordinates are offsets, including when the two domains have
    # different widths and one more coordinate has already been fixed.
    src.write_text("""intent Shift(x:-8..100, y:-11..1000, z:0..10) -> -8..100 {
        uses []; requires z==7 && 2*x+3*y+z==12 && 5*x+7*y-z==4;
        ensures result==x;
    }
    fn shifted implements Shift { return [x]=x; }
    intent Cells(w[2]:0..100000) -> 0..100000 {
        uses []; requires 2*w[0]+3*w[1]==13 && 5*w[0]+7*w[1]==31;
        ensures result==w[1];
    }
    fn cells implements Cells { return [w]=w[1]; }
    """)
    invoke(clc, "check", src, "--strict")
    assert int(invoke(clc, "run", src, "shifted", "-2", "3", "7", "--strict")) == -2
    # Neither product fits i64, even though their difference is -2.
    # The ordinary coordinate walk can still find (1, 0).
    src.write_text("""intent WidePair<i64>(x:0..1000, y:0..1000) -> 0..0 {
        uses [];
        requires 4294967296*x+4294967297*y==4294967296 &&
                 4294967298*x+4294967299*y==4294967298;
        ensures result==0;
    }
    fn wideEq implements WidePair { return []=0; }""")
    invoke(clc, "check", src, "--strict")
    assert int(invoke(clc, "run", src, "wideEq", "1", "0", "--strict")) == 0

    src.write_text(template.replace("ensures result == x", "allows result >= x"))
    assert b"RELATION identity" in invoke(clc, "check", src)
    assert json.loads(invoke(clc, "diagnose", src))["relations"] == ["identity"]
    graph.write_bytes(invoke(clc, "graph", src))
    src.write_bytes(invoke(clc, "source", graph))
    assert b"allows result" in src.read_bytes() or b"allows (result" in src.read_bytes()
    assert invoke(clc, "graph", src) == graph.read_bytes()
    invoke(clc, "check", graph, "--strict", error="unique-intent-required")
    src.write_text(template.replace("ensures result == x", "allows result > x"))
    invoke(clc, "check", src, error="postcondition")


def check_guard_demands():
    src, graph = work / "gate.cl", work / "gate.json"
    template = """intent Gate(PARAMS) -> 0..1 {
    uses []; requires GUARD; ensures result == 1;
}
fn gate implements Gate { return [] = 1; }
"""

    def gate(guard, params="x:-1..1,y:-1..1"):
        return template.replace("PARAMS", params).replace("GUARD", guard)

    # Enumerating rejected prefixes exceeded the path budget. All 256
    # combinations of zero and positive values must still reach the body.
    guard = " && ".join(f"v[{i}] " + (">= 0" if i < 8 else "== 0") for i in range(10))
    batch = gate(guard, "v[10]: -1..1")
    src.write_text(batch)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    for file in (src, graph):
        assert b"(256 symbolic paths)" in invoke(clc, "check", file, "--strict")
    src.write_text(batch.replace("[] = 1", "[v] = v[0] > 0 && v[7] > 0 ? 0 : 1"))
    invoke(clc, "check", src, "--strict", error="proof-required Gate")

    src.write_text(gate("!(x != 0 || y != 1)"))
    assert b"(1 symbolic path)" in invoke(clc, "check", src, "--strict")
    # The left operand or condition may still enable a failing operation.
    for guard in ("x != 0 || 1/x == 0", "!(x == 0 && 1/x == 1)", "x == 0 ? 1/x == 0 : x > 0"):
        src.write_text(gate(guard))
        invoke(clc, "check", src, "--strict", error="division-by-zero")
    src.write_text(gate("i < 0 || v[i] == 1", "i:0..2,v[2]:0..1"))
    invoke(clc, "check", src, "--strict", error="index-range v")
    src.write_text(gate("x > 0 && x < 0"))
    invoke(clc, "check", src, "--strict", error="empty-domain Gate")

    # The caller must prove the callee's premise for every input.
    src.write_text(gate("x > 0") + """intent Pass(x:-1..1,y:-1..1) -> 0..1 {
    uses [Gate]; ensures result == 1;
}
fn pass implements Pass { return [gate,x,y] = gate(x,y); }
""")
    invoke(clc, "check", src, "--strict", error="precondition Gate")
    src.write_text(gate("x > 0").replace("result == 1", "result == (y == 0 ? 1 : 0)"))
    invoke(clc, "check", src, "--strict", error="proof-required Gate")


def check_expression_identity():
    src, graph = work / "identity.cl", work / "identity.json"

    def check(program, valid, variants, error):
        src.write_text(program.replace("GOAL", valid[0]))
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        data = json.loads(graph.read_bytes())
        fn = data["functions"][0]
        assert fn["ensures"] == valid[1]
        invoke(clc, "check", graph, "--strict")
        for claim, tree in variants:
            src.write_text(program.replace("GOAL", claim))
            fn["ensures"] = tree
            graph.write_text(json.dumps(data))
            for path in (src, graph):
                invoke(clc, "check", path, "--strict", error=error)

    # The definition shortcut requires the same operator, ordered operands,
    # array binding, index binding and literal in the return expression.
    ai, b0 = ["at", "a", "i"], ["at", "b", 0]
    check("""intent Match(a[2]:0..1, b[2]:0..1, i:0..1, j:0..1) -> -2..2 {
        uses []; ensures GOAL;
    }
    fn matched implements Match { return [a,b,i] = a[i] - b[0]; }
    """, ("result == a[i] - b[0]", ["==", "result", ["-", ai, b0]]), [
        ("result == a[i] + b[0]", ["==", "result", ["+", ai, b0]]),
        ("result == b[0] - a[i]", ["==", "result", ["-", b0, ai]]),
        ("result == b[i] - b[0]", ["==", "result", ["-", ["at", "b", "i"], b0]]),
        ("result == a[j] - b[0]", ["==", "result", ["-", ["at", "a", "j"], b0]]),
        ("result == a[i] - b[1]", ["==", "result", ["-", ai, ["at", "b", 1]]]),
    ], "proof-required Match")

    # A single-return procedure must match all three ordered children.
    check("""intent Pick(a[2]:0..10, x:0..1) -> 0..10 { uses []; ensures GOAL; }
    proc pick implements Pick { [x,a] return x == 0 ? a[0] : a[1]; }
    """, ("result == (x == 0 ? a[0] : a[1])",
          ["==", "result", ["?:", ["==", "x", 0], ["at", "a", 0], ["at", "a", 1]]]), [
        (f"result == (x == {cond} ? a[{yes}] : a[{no}])",
         ["==", "result", ["?:", ["==", "x", cond], ["at", "a", yes], ["at", "a", no]]])
        for cond, yes, no in ((1, 0, 1), (0, 1, 1), (0, 0, 0))
    ], "proof-required Pick")

    # A result hidden in any child of a nested subscript makes the
    # equation self-referential. With a=b=[0,1] both results can satisfy it.
    def cell(index):
        return ["at", "a", ["at", "b", index]]

    zero = ["==", "i", 0]
    check("""intent Read(a[2]:0..1, b[2]:0..1, i:0..1) -> 0..1 {
        uses []; requires a[b[0]] == 0; ensures GOAL;
    }
    fn readCell implements Read { return [] = 0; }
    """, ("a[b[0]] == result", ["==", cell(0), "result"]), [
        ("result == a[b[result == 0 ? 0 : 1]]", ["==", "result", cell(["?:", ["==", "result", 0], 0, 1])]),
        ("a[b[i == 0 ? result : 0]] == result", ["==", cell(["?:", zero, "result", 0]), "result"]),
        ("a[b[i == 0 ? 0 : result]] == result", ["==", cell(["?:", zero, 0, "result"]), "result"]),
    ], "intent-uniqueness-unproved Read")

    # Identical sides still require a safe product and nonzero divisor.
    square = """intent Square(x:1..10) -> 0..50000 { uses []; ensures result == x*x/x; }
    fn square implements Square { return [x] = x*x/x; }"""
    for program in (square, square.replace("fn square", "proc square").replace("return [x] =", "[x] return")):
        src.write_text(program)
        data = json.loads(invoke(clc, "graph", src, "--strict"))
        for lo, hi, error in [(1, 10, None), (0, 10, "division-by-zero"), (1, 50000, "overflow")]:
            src.write_text(program.replace("1..10", f"{lo}..{hi}"))
            data["functions"][0]["inputs"][0][1] = [lo, hi]
            graph.write_text(json.dumps(data))
            for path in (src, graph):
                invoke(clc, "check", path, "--strict", error=error)


def check_exact_equations():
    # Finding one valid input does not prove a bound for every input.
    src = work / "equations.cl"
    xy = "x: 0..100000, y: 0..100000"
    pair = "2*x+3*y == 13 && 5*x+7*y == 31"

    def pin(guard, inputs=xy, bounds="2..2", expr="x", deps="x"):
        return f"""intent Pin({inputs}) -> {bounds} {{
    uses []; requires {guard}; ensures result == {expr};
}}
fn pin implements Pin {{ return [{deps}] = {expr}; }}
"""

    read = pin(pair, xy + ", a[4]: 0..9", "0..9", "a[y]", "a,y")
    signed = pin("-3*x+2*y == 29 && 4*x+5*y == 15", "x: -100..-1, y: 4..99",
                 "-12..-12", "x-y", "x,y")
    for program, args, expected in [
        (pin("2*x == 4", "x: 0..100000"), (2,), 2),
        (pin(pair), (2, 3), 2),
        (pin(pair, bounds="3..3", expr="y", deps="y"), (2, 3), 3),
        (signed, (-5, 7), -12),
        (read, (2, 3, 4, 5, 6, 9), 9),
    ]:
        src.write_text(program)
        invoke(clc, "check", src, "--strict")
        assert int(invoke(clc, "run", src, "pin", *map(str, args), "--strict")) == expected
    src.write_text(read.replace("a[4]", "a[3]"))
    invoke(clc, "check", src, "--strict", error="index-range a")

    # Read 13 other cells first so a[13] is axis 16. Only the second
    # equation uses it. Both (x,y,a[13]) = (2,0,0) and (1,2,1) satisfy it.
    prefix = " && ".join(f"a[{i}] >= 0" for i in range(13))
    for program in [
        pin("x+y == 2 && 2*x+2*y == 4"),  # (2,0) and (0,2)
        pin(prefix + " && 2*x+y == 4 && 5*x+3*y-a[13] == 10", xy + ", a[14]: 0..1"),
        pin("2*x >= 4", "x: 0..100000"),
        pin("2*x+3*y == 13 && 5*x+7*y >= 31"),  # (2,3) and (5,1)
    ]:
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error="output-range pin")

    # The origin is still -8 after the first guard narrows the lower bound.
    src.write_text(pin("x > -4 && 2*x+3*y == 5 && 5*x+7*y == 11",
                       "x:-8..100, y:-11..1000", "-2..-2"))
    invoke(clc, "check", src, "--strict")
    # Both final columns of the affine table may be real array reads.
    prefix = " && ".join(f"w[{i}] >= 0" for i in range(14))
    last = pair.replace("x", "w[14]").replace("y", "w[15]")
    src.write_text(pin(prefix + " && " + last, "w[16]:0..15", expr="w[14]", deps="w"))
    invoke(clc, "check", src, "--strict")
    src.write_text(pin(prefix + " && " + last, "w[16]:0..15", expr="w[13]", deps="w"))
    invoke(clc, "check", src, "--strict", error="output-range pin")

    # The index saved by the guard predates the proof that x is 2.
    guard = pair + " && w[x] == 9"
    params = "x:0..8, y:0..8, w[9]:0..10"
    src.write_text(pin(guard, params, "9..9", "w[2]", "w"))
    invoke(clc, "check", src, "--strict")
    changed = f"""intent Edit({params}) -> 0..10 {{
        uses []; requires {guard}; updates w[2]=4; ensures result==4;
    }}
    proc edit implements Edit {{ [w] w[2]=4; [w,x] return w[x]; }}"""
    src.write_text(changed)
    invoke(clc, "check", src, "--strict")
    src.write_text(changed.replace("result==4", "result==9"))
    invoke(clc, "check", src, "--strict", error="proof-required Edit")


def check_multiples():
    # Compare the verified division rule with exact integer multiplication.
    text = (root / "compiler/uniqueness.cl").read_text(encoding="utf-8")
    start = text.index("intent ZeroMultiple")
    end = text.index("\n}", text.index("fn zeroMultiple", start)) + 2
    src = work / "multiple.cl"
    src.write_text(text[start:end])

    def compare(scale, fact, wanted):
        assert len(fact) == len(wanted) == 16
        args = [scale, *fact, *wanted]
        expected = all(x == scale * y for x, y in zip(fact, wanted))
        answer = invoke(clc, "run", src, "zeroMultiple", *map(str, args), "--strict",
                        error=None if scale else "precondition ZeroMultiple")
        if scale:
            assert int(answer) == expected, args

    wanted = [1, -1] + [0] * 13 + [1]
    limit = 1 << 54
    for scale in (2, -2, limit, -limit):
        fact = [scale * y for y in wanted]
        compare(scale, fact, wanted)
        compare(scale, fact[:-1] + [0], wanted)
        compare(scale, [0] + fact[1:], wanted)
        if abs(scale) == 2:
            # Opposite signed remainders sum to zero with truncating division.
            odd = 3 if scale > 0 else -3
            compare(scale, [scale, -odd] + [0] * 13 + [odd], wanted)
            compare(scale, [odd, -odd] + [0] * 13 + [scale], wanted)
    zeros = [0] * 16
    for j in (0, 3, 4, 15):
        # The largest possible quotient error must not wrap to zero.
        edge = zeros.copy()
        edge[j] = limit
        compare(1, edge, [-v for v in edge])
        compare(-1, edge, edge)
        # Here quotient error -1 and remainder +1 would cancel.
        unit = zeros.copy()
        unit[j] = 1
        compare(2, unit, unit)
    # Check the last two coordinates even when all quotients are correct.
    for j in (14, 15):
        residue = zeros.copy()
        residue[j] = -limit + 1
        compare(-limit, residue, zeros)
    # Identical nonzero remainders on the two sides of either equality.
    # Reversing the last normalization sign would incorrectly admit them.
    for first, last in ((0, 3), (4, 15)):
        residue = zeros.copy()
        residue[first] = residue[last] = 1
        compare(2, residue, zeros)
    # Two opposite errors, first in one block, then across the split.
    compare(1, [1, -1] + [0] * 14, zeros)
    compare(1, [0] * 3 + [1, -1] + [0] * 11, zeros)
    compare(0, zeros, wanted)


def check_partial_products():
    src, graph = work / "part.cl", work / "part.json"
    positive = (root / "examples/partial.cl").read_text()
    minimum, maximum = -(1 << 63), (1 << 63) - 1

    def verify(program, error=None):
        src.write_text(program)
        if error:
            invoke(clc, "check", src, "--strict", error=error)
        else:
            graph.write_bytes(invoke(clc, "graph", src, "--strict"))
            return invoke(clc, "check", graph, "--strict")

    negative = positive.replace(f"parts: 1..{maximum}", f"parts: {minimum}..-2").replace(
        f"takeCount: 0..{maximum}", f"takeCount: {minimum}..0").replace("takeCount <= parts", "takeCount >= parts")
    for program, cases in [
        (positive, [(minimum, 1, 1), (maximum, maximum, maximum), (-17, 5, 4), (maximum, 1, 0)]),
        (negative, [(minimum, minimum, minimum), (maximum, -2, -2), (-17, -5, -4), (minimum, -2, 0)]),
    ]:
        for expr in ("(total / parts) * takeCount", "takeCount * (total / parts)"):
            assert b"(1 symbolic path)" in verify(program.replace("(total / parts) * takeCount", expr))
            for x, d, m in cases:
                q = abs(x) // abs(d)
                expected = (-q if (x < 0) != (d < 0) else q) * m
                for file in (src, graph):
                    assert int(invoke(clc, "run", file, "shares", str(x), str(d), str(m), "--strict")) == expected
            data = json.loads(graph.read_bytes())
            data["functions"][0]["requires"] = None
            graph.write_text(json.dumps(data))
            invoke(clc, "check", graph, "--strict", error="overflow")
        verify(re.sub(r"requires [^;]*;", "", program), "overflow")
    verify(positive.replace("takeCount <= parts", "parts <= takeCount"), "overflow")
    verify(positive.replace("takeCount: 0..", "takeCount: -1.."), "overflow")
    verify(positive.replace("parts: 1..", "parts: 0.."), "division-by-zero")
    verify(negative.replace("..-2,", "..-1,"), "overflow")
    # Folding the two true signs must preserve equality and strict cases.
    guard = """intent Guard<i64>(a: 0..9223372036854775807, b: 0..9223372036854775807) -> 0..1 {
    uses []; requires a <= b; ensures result == 1;
}
fn guard implements Guard { return [a,b] = a < b ? 1 : 0; }
"""
    for op, false_claim in (("<=", "<"), ("<=", "=="), (">=", ">"), (">=", "==")):
        variant = guard.replace("a <= b", f"a {op} b")
        verify(variant.replace("a < b ?", f"a {op} b ?"))
        verify(variant.replace("a < b ?", f"a {false_claim} b ?"), "proof-required")


def check_division_witness():
    from itertools import permutations
    src = work / "division-entry.cl"
    full = "-9223372036854775808..9223372036854775807"

    def check(bounds, guard, args=None, error=None):
        src.write_text(f"""intent Select<i64>({bounds}) -> {full} {{
    uses []; requires {guard}; ensures result == x;
}}
fn select implements Select {{ return [x] = x; }}
""")
        invoke(clc, "check", src, "--strict", error=error)
        if args:
            assert int(invoke(clc, "run", src, "select", *map(str, args), "--strict")) == args[0]

    declaration = root / "examples/declaration.cl"
    for record, key, source in [(786433, 1, 1), (67658620665855, 65535, 129048577)]:
        assert int(invoke(clc, "run", declaration, "localLine", str(record), str(key), str(source), "--strict")) == source
    invoke(clc, "run", declaration, "localLine", "786433", "2", "1", "--strict", error="precondition LocalLine")
    missing = "domain-unproved Select"
    check("x:0..2", "x%2 == 1", (1,))
    check("x:0..9", "x/2 == 1", (2,))
    check("x:1..2, k:0..1", "k == x%2", (1, 1))
    check("x:1..4", "x%2 == 0 && x/2%2 == 0", (4,))
    check("x:1..3", "x/2%2 == 0 && x%2 == 0", error=missing)
    packed = "x/3/5%7 == 0 && x%3 == 0 && x/3/5/7%11 == 0 && x/3%5 == 0"
    check("x:1..1155", packed, (1155,))
    check("x:1..1154", packed, error=missing)
    # The low digit carries through the tag into the high field.
    unpack = "x%3 == k && 1 == x/3%2 && x/3/2 == h"
    check("x:17..23, h:1..3, k:1..1", unpack, (22, 3, 1))
    check("x:17..21, h:1..3, k:1..1", unpack, error=missing)
    check("x:6..11, h:1..3, k:1..2", unpack + " && x!=10", (11, 1, 2))
    check("x:6..10, h:1..3, k:1..2", unpack + " && x!=10", error=missing)
    check("x:524288..67658620665855, key:1..65535, source:1..129048577",
          "x % 65536 == key && x / 65536 % 8 == 4 && x / 65536 / 8 == source", (786433, 1, 1))
    check("x:19..100, q:-10..-1", "q == x / -10 && x % -10 == 5", (25, -2))
    check("x:19..24, q:-10..-1", "x % -10 == 5 && x / -10 == q", error=missing)
    check("x:0..95", "x / -10 % 2 == -1 && x % -10 == 5", (95,))
    # A negative quotient reverses the next digit's traversal. A
    # negative divisor has no effect on the sign of a remainder.
    for guard in ("x%-2 == 1 && x/-2%-2 == 0", "x/-2%-2 == 0 && x%-2 == 1"):
        check("x:0..4", guard, (1,))
    for guard in ("x%2 == 0 && x/-2%2 == 0", "x/-2%-2 == 0 && x%-2 == 0"):
        check("x:1..4", guard, (4,))
        check("x:1..3", guard, error=missing)
    check("x:-10..-8", "x%-3 == -2 && x/-3 == 2", (-8,))
    check("x:-7..5", "x/-3 == 0 && x%-3 == 2", (2,))
    # Both signs belong to one magnitude. The order of equalities and
    # inequalities must not select a different subset of the children.
    for parts in (("x/10 == 2", "x%-10 > 0", "x%10 == 5"),
                  ("x/-10 == -2", "x%10 > 0", "x%-10 == 5"),
                  ("x%10 == 5", "x/-10 < 0", "x/10 == 2"),
                  ("x%-10 == 5", "x/10 > 0", "x/-10 == -2"),
                  ("x%10 == 5", "x/-10 < 0", "x/10%3 == 2")):
        for order in permutations(parts):
            check("x:0..100", " && ".join(order), (25,))
    for bounds, narrow, parts, args in (
            ("x:18..29", "x:18..24", ("x%10 < 7", "x%-10 > 4"), (25,)),
            ("x:0..59", "x:0..54", ("x/10%3 == 2", "x/-10 <= -3", "x%10 == 5"), (55,)),
            ("x:-100..-50, k:4..7", "x:-100..-50, k:6..7", ("x/10%3 == -2", "x/-10 == k", "x%10 == -5"), (-55, 5))):
        for order in permutations(parts):
            guard = " && ".join(order)
            check(bounds, guard, args)
            check(narrow, guard, error=missing)
    # A sibling changes the quotient after its own children were visited.
    for sign, bounds, point in ((1, "0..4", 4), (-1, "-4..0", -4)):
        digit, quotient = f"x/{3*sign}%5", f"x/{-3*sign}/2"
        for left in (f"{digit} == s", f"s == {digit}"):
            for right in (f"{quotient} == {-2*sign}", f"{-2*sign} == {quotient}"):
                for order in permutations((left, right)):
                    check("x:0..99, s:" + bounds, " && ".join(order), (12, point))
    check("x:4..18, q:-6..0, r:0..6", "x/3==r && x/-3==q && x%3==0", (6, -2, 2))
    check("x:0..3", "2*x > 2 && x%2 == 1", (3,))
    check("x:0..100", "160 < 2*x && x%10 == 5", (85,))
    check("x:0..100", "-2*x < -160 && x%10 == 5", (85,))
    check("x:0..100, y:0..100", "x+y > 105 && x%10 == 5 && y%99 == 98", (15, 98))
    negative = "x / -5 == -1844674407370955161 && x % -5 == "
    check("x:" + full, negative + "1", ((1 << 63) - 2,))
    check("x:" + full, negative + "3", error=missing)
    low = "x / 10 == -922337203685477580 && x % 10 == "
    high = "x / 10 == 922337203685477580 && x % 10 == "
    check("x:" + full, low + "-7", (-(1 << 63) + 1,))
    check("x:" + full, low + "-9", error=missing)
    check("x:" + full, high + "6", ((1 << 63) - 2,))
    check("x:" + full, high + "8", error=missing)
    check("x:" + full, "x % -9223372036854775808 == -1", (-1,))
    check("x:" + full, "x % -1 == 0", error="overflow")
    check("x:0..10, d:0..2", "x % d == 1", error="division-by-zero")


def check_division_forms():
    src = work / "division.cl"
    low, high = -(2**63), 2**63-1
    full = f"{low}..{high}"

    def prove(inputs, expr, claim, bounds=full, deps="x,y", error=None, guard=""):
        src.write_text(f"""intent D<i64>({inputs}) -> {bounds} {{
    uses []; {guard} ensures result == ({claim});
}}
fn d implements D {{ return [{deps}] = {expr}; }}
""")
        invoke(clc, "check", src, "--strict", error=error)

    # The whole multiple is always between zero and the dividend.
    # Multiplying independent interval corners would overflow here.
    for divisor in (f"1..{high}", f"{low}..-2"):
        pair = f"x: {full}, y: {divisor}"
        for expr, claim in (("x/y*y + x%y", "x"), ("x%y + y*(x/y)", "x"),
                            ("x-x%y + x%y", "x"), ("x-(x/y)*y", "x%y"),
                            ("x-x%y", "x/y*y"), ("x/y*y/y", "x/y"), ("(x-x%y)%y", "0")):
            prove(pair, expr, claim)
    for expr, claim in [("x/y*y/z", "x/y"), ("(x-x%y)%z", "0")]:
        prove("x: -100..100, y: 2..8, z: 2..8", expr, claim, deps="x,y,z", error="proof-required")

    # Recomputing the same divisor or proving equality permits extraction.
    # Matching ranges and a one-sided bound still allow different divisors.
    prove("x: 0..10, y: 1..7", "x/(y+1)*(1+y)+x%(y+1)", "x")
    for expr, claim in [("(x*(y+1)+z)/(y+1)", "x"), ("(x*(y+1)+z)%(1+y)", "z")]:
        prove("x: 0..10, y: 1..7, z: 0..1", expr, claim, deps="x,y,z")
    for expr, claim in [("(x*y+1)/z", "x"), ("(x*y+1)%z", "1")]:
        inputs = "x: 0..10, y: 2..8, z: 2..8"
        prove(inputs, expr, claim, deps="x,y,z", guard="requires y == z;")
        prove(inputs, expr, claim, deps="x,y,z", guard="requires y <= z;", error="proof-required")

    # A recovered quotient or remainder can itself be a packed pair.
    bits = "x: 0..10, y: 0..1, z: 0..1"
    for expr, claim in [("((x*2+y)*2+z)/2/2", "x"), ("((x*2+y)*2+z)/2%2", "y"),
                        ("(x*4+(y*2+z))%4/2", "y"), ("(x*4+(y*2+z))%4%2", "z"),
                        ("((x*(-2)-y)*(-2)+z)/(-2)%(-2)", "-y")]:
        prove(bits, expr, claim, deps="x,y,z")
    prove(bits, "((x*2+y)*2+z)/2%2", "z", deps="x,y,z", error="proof-required")
    prove("x: 0..10, y: 0..2, z: 0..1", "((x*2+y)*2+z)/2/2", "x",
          deps="x,y,z", error="proof-required")

    # Verify the bootstrap token format end to end over all three fields.
    text = (root / "compiler/bookkeeping.cl").read_text(encoding="utf-8")
    start = text.index("intent TokenHeader(")
    end = text.index("\n}", text.index("fn tokenPosition implements TokenPosition", start)) + 2
    src.write_text(text[start:end] + """
intent TokenRoundTrip<i64>(p: 1..129048577, k: 0..4, t: 0..65535) -> 524288..67658620665855 {
    uses [TokenHeader,PackToken,TokenPosition,TokenKind,TokenText];
    ensures result == (p*8+k)*65536+t;
}
proc tokenRoundTrip implements TokenRoundTrip {
    [packToken,tokenHeader,p,k,t] var word = packToken(tokenHeader(p,k),t);
    [tokenText,word,t] assert tokenText(word) == t;
    [tokenPosition,word,p] assert tokenPosition(word) == p;
    [tokenKind,word,k] assert tokenKind(word) == k;
    [word] return word;
}
""")
    invoke(clc, "check", src, "--strict")

    # A fixed quotient may leave a tighter affine fact than truncation.
    for divisor, expr, claim, bounds in [
        ("6..9", "x/y*y", "y", "6..9"), ("4..5", "x/y*y", "2*y", "8..10"),
        ("6..9", "x/y*y+x%y", "x", "10..10"), ("6..9", "x-x/y*y", "x-y", "1..4"),
        ("6..9", "x-x/y*y", "x%y", "0..10"), ("3..3", "x-x%y", "9", "9..9"),
        ("3..3", "x-x/y*y", "1", "1..1")]:
        prove(f"x: 10..10, y: {divisor}", expr, claim, bounds)
    prove("x: -10..-10, y: -3..-3", "x-x%y", "-9", "-9..-9")
    prove("x: -10..-10, y: -3..-3", "x-x/y*y", "-1", "-1..-1")

    # Two folded constants and a fixed parameter can all denote 3.
    # Sharing just one endpoint cannot identify a factor or a cell.
    for limits, error in [("3..3", None), ("3..4", "proof-required"), ("2..3", "proof-required")]:
        prove(f"x: -100..100, y: {limits}", "y*(x/(11/3)) + x%(7-4)", "x", error=error)
        prove(f"a[5]: -100..100, y: {limits}", "a[y]/3*3 + a[7-4]%3", "a[y]", deps="a,y", error=error)

    # Fixing one operand at the shared endpoint still allows MIN / -1.
    prove(f"x: {low}..{low}, y: {low}..-1", "x/y", "x/y", error="overflow division")
    prove(f"x: {low}..-1, y: -1..-1", "x%y", "x%y", error="overflow division")

    # Truncation toward zero keeps the dividend's sign on the remainder.
    for expr, claim in (("(x*11+y)/11", "x"), ("(y+11*x)%11", "y"),
                        ("(x*(-11)-y)/(-11)", "x"), ("(x*(-11)-y)%(-11)", "-y")):
        prove("x: 0..100, y: 0..10", expr, claim)
    prove("x: 0..100, y: 0..11", "(x*11+y)/11", "x", error="proof-required")
    prove("x: 1..100, y: 1..10", "(x*11-y)%11", "-y", error="postcondition D")
    prove("x: 1..100, y: 2..10, z: 2..10", "x/y*z+x%y", "x",
          deps="x,y,z", error="proof-required")
    prove("x: 1..100, y: 2..10, z: 2..10", "x/y*y+x%z", "x",
          deps="x,y,z", error="proof-required")
    for divisor, code in [("-1..2", "division-by-zero"), ("-2..-1", "overflow")]:
        prove(f"x: {full}, y: {divisor}", "x/y*y+x%y", "x", error=code)
    prove(f"x: {full}, y: 1..2", "(x*y)/y", "x", error="overflow")

    # Assignment keeps the value identity of the original operand.
    saved = """intent Saved<i64>(x: -100..100, y: 2..10) -> -1000..1000 {
    uses []; ensures result == x;
}
proc saved implements Saved {
    [y] var width = y;
    [x,width] var q = x/width;
    [width] width = width+1;
    [q,y,x] return q*y + x%y;
}
"""
    src.write_text(saved)
    invoke(clc, "check", src, "--strict")
    src.write_text(saved.replace("[q,y,x] return q*y", "[q,y,x,width] return q*width"))
    invoke(clc, "check", src, "--strict", error="proof-required")

    sample_path = root / "examples/radix.cl"
    graph = work / "digits.json"
    graph.write_bytes(invoke(clc, "graph", sample_path, "--strict"))
    assert invoke(clc, "emit-c", graph, "rebuild", "--strict") == invoke(
        clc, "emit-c", sample_path, "rebuild", "--strict")
    (work / "digits.c").write_bytes(invoke(clc, "emit-c", graph, "rebuild", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "digits.c", "/Fedigits.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "digits.c", "-o", "digits.exe")
    for dividend, divisor in [(low, 1), (low, high), (high, high-1), (-13, 5), (0, 7)]:
        args = str(dividend), str(divisor)
        assert int(invoke(clc, "run", graph, "rebuild", *args, "--strict")) == dividend
        assert int(invoke(work / "digits.exe", *args)) == dividend


def check_operator_binding():
    src, graph = work / "binding.cl", work / "binding.json"
    # A descriptor remains in the same numeric slot before a pure let.
    # The let is a forward reference, never a view into the older frame.
    program = """intent Head(buf[1]: 0..4) -> 0..4 { uses []; ensures result == buf[0]; }
fn head implements Head { return [buf] = buf[0]; }
intent Previous(x: 0..4) -> 0..4 { uses [Head]; ensures result == x; }
proc previous implements Previous {
    [] var t[1]: 0..4 = 0;
    [x,t] t[0] = x;
    [head,t] return head(t);
}
intent Next(x: 0..4) -> 0..4 { uses [Previous]; ensures result == x; }
fn next implements Next {
    let first [last] = last;
    let last [x,previous] = previous(x);
    return [first,x] = ((x == 0 ? first == 0 : !(x == 0)) && x >= 0) ? first : -(x) - 1;
}
"""
    src.write_text(program)
    wire = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(wire)
    for path in src, graph:
        assert invoke(clc, "graph", path, "--strict") == wire
        for x in (0, 4):
            assert int(invoke(clc, "run", path, "next", str(x), "--strict")) == x
    for old, new, error in [
        ("first == 0", "first", "type"), ("!(x == 0)", "!(x)", "type"),
        ("x == 0 ?", "x ?", "type"), ("&& x >= 0", "&& x", "type"),
        ("-(x) - 1", "-(x == 0) - 1", "type"), ("-(x) - 1", "x - (x == 0)", "type"),
        ("[last] = last", "[] = last", "missing-dependency"),
        ("[x,previous]", "[x]", "missing-dependency"),
        ("uses [Previous]", "uses []", "missing-dependency"),
        ("[last] = last", "[last] = last[0]", "type"),
        ("[last] = last", "[last] = last + first", "missing-dependency"),
        ("[x,previous] = previous(x)", "[x,previous] = previous(x == 0)", "type"),
        ("[x,previous] = previous(x)", "[x,previous] = previous(x,x)", "arity"),
        ("uses [Previous]; ensures result == x", "uses [Previous]; ensures result == first", "unknown-value"),
    ]:
        assert old in program
        src.write_text(program.replace(old, new))
        invoke(clc, "emit-c", src, "next", "--strict", error=error)
    for expr, error in [
        (["?", "x", 1, 0], "operator"), (["?:x", "x", 1, 0], "operator"),
        (["==x", "x", 0], "operator"), (["", "x"], "operator"), (["textx", "x"], "operator"),
        (["-", "x", "x", "x"], "arity"), (["!"], "arity"), (["+", "x"], "arity"),
        (["at", "x", 0, 1], "arity"), (["slice", "x", 0], "arity"),
        (["?:", ["==", "x", 0], "x"], "arity"), (["?:", "x", "x", "x"], "type"),
        (["==", ["<", "x", 0], 1], "type"), (["!", "x"], "type"),
        (["||", ["==", "x", 0], "x"], "type"),
    ]:
        doc = json.loads(wire)
        target = next(f for f in doc["functions"] if f["fn"] == "next")["nodes"][-1]
        target.update(depends=["x"], expr=expr)
        graph.write_text(json.dumps(doc))
        invoke(clc, "emit-c", graph, "next", "--strict", error=error)


def check_lexing():
    src, graph = work / "lex.cl", work / "lex.json"
    # Source retains comments and a separate unary minus. Graph tokens
    # never inherit either rule, including before and after the object.
    src.write_text("// lead\nintent A() -> -1..1 { uses []; ensures result == -1; }\n"
                   "fn a implements A { return [] = - // sign\n1; }\n")
    assert int(invoke(clc, "run", src, "a", "--strict")) == -1
    text = invoke(clc, "graph", src)
    for raw in (text, b"\xef\xbb\xbf \r\n\t" + text):
        graph.write_bytes(raw)
        assert invoke(clc, "graph", graph) == text
    for bad in (b"// heading\n" + text, text + b"// tail", text.replace(b"{", b"{// x\n", 1),
                text.replace(b"-1", b"- 1"), text.replace(b"-1", b"-\r\n1"), text.replace(b"-1", b"-// sign\n1")):
        assert bad != text
        graph.write_bytes(bad)
        invoke(clc, "emit-c", graph, "a", "--strict", error="syntax")

    # The source reader must stop before punctuation. The graph reader
    # must account for every byte inside quotes, including at the limit.
    for name in ("_", "_9", "Z" + "0" * 62):
        src.write_text(f"intent A()->-1..1 {{uses [];ensures result==-1;}}\n"
                       f"fn {name} implements A {{return []=-1;}}")
        emitted = invoke(clc, "graph", src, "--strict")
        assert json.loads(emitted)["functions"][0]["fn"] == name
        graph.write_bytes(emitted)
        assert invoke(clc, "graph", graph, "--strict") == emitted
    src.write_text(src.read_text().replace("Z", "ZA"))
    invoke(clc, "emit-c", src, "a", "--strict", error="limit name")
    for name in ("", "0x", "a-b", "a/", "a*", "a.", "a\u5b57", "x" * 64, "A" * 63 + "!"):
        graph.write_bytes(text.replace(b'"fn":"a",', b'"fn":"' + name.encode() + b'",'))
        invoke(clc, "emit-c", graph, "a", "--strict", error="identifier")

    # The cursor must still point at an invalid identifier even with a
    # newline between it and the following separator.
    graph.write_bytes(text.replace(b'"fn":"a",', b'"fn":"a!"\n,'))
    diagnostic = subprocess.run([clc, "diagnose", graph], capture_output=True, timeout=10)
    result = json.loads(diagnostic.stdout)
    assert diagnostic.returncode == 1 and result["code"] == "identifier" and result["location"]["line"] == 2, result

    def literal(body):
        return b'// lead\nunverified proc main() uses [put] { [put] put("' + body + b'"); [] return 0; }\n'

    # Capacity counts decoded bytes. Quoted punctuation is data, and an
    # escaped quote or backslash does not end the literal.
    for body in (br'// - 1 { \" \\ \n \r \t', b"x" * 4096, br"\t" * 4096):
        src.write_bytes(literal(body))
        graph.write_bytes(invoke(clc, "graph", src))
        assert invoke(clc, "graph", graph) == graph.read_bytes()
    for body in (b"x" * 4097, br"\n" * 4097, br"\q", b"a\tb", b"a\nb", b"\\"):
        src.write_bytes(literal(body))
        invoke(clc, "emit-c", src, "main", error="syntax string")
        result = subprocess.run([clc, "diagnose", src], capture_output=True, timeout=10)
        error = json.loads(result.stdout)
        assert result.returncode == 1 and error["code"] == "syntax" and error["location"]["line"] == 2, error


def check_i64():
    src, graph = work / "i64.cl", work / "i64.json"
    low, high = -(1 << 63), (1 << 63) - 1
    full = f"{low}..{high}"

    def program(expr, inputs="", deps="", *, claim=None, guard="", width="<i64>", bounds=full):
        post = expr if claim is None else claim
        src.write_text(f"""intent Value{width}({inputs}) -> {bounds} {{
    uses []; {guard} ensures result == ({post});
}}
fn value implements Value {{ return [{deps}] = {expr}; }}
""")

    # The version precedes wire-mode initialization. Reject noncanonical
    # graph numerals there too, without imposing JSON syntax on source.
    program("-0001", bounds="-0001..-0001")
    assert int(invoke(clc, "run", src, "value", "--strict")) == -1
    for version in (1, 2):
        if version == 2:
            src.write_text(src.read_text() + "unverified proc extra() uses [] { [] return 0; }\n")
        data = invoke(clc, "graph", src)
        key = b'"version":' + str(version).encode()
        assert data.count(key) == 1
        graph.write_bytes(data)
        assert int(invoke(clc, "run", graph, "value")) == -1
        graph.write_bytes(data.replace(key, b'"version":0' + str(version).encode()))
        invoke(clc, "emit-c", graph, "value", error="range")

    # Exercise the integer reader directly in a range, where a quoted
    # token cannot be interpreted as an identifier. MIN needs the sign.
    program(str(low))
    data = invoke(clc, "graph", src, "--strict")
    key = b'"output":["-9223372036854775808",'
    assert data.count(key) == 1
    for spelling in ('""', '"-"', '"+"', '"-09223372036854775808"', '"-9223372036854775809"',
                     '"9223372036854775808"', '"9007199254740992a"', '"9007199254740992."',
                     '"9007199254740992 "', '00', '-0', '-01', str(low)):
        graph.write_bytes(data.replace(key, b'"output":[' + spelling.encode() + b','))
        invoke(clc, "emit-c", graph, "value", "--strict", error="range")
    graph.write_bytes(data.replace(key, b'"output":[-"9223372036854775808",'))
    invoke(clc, "emit-c", graph, "value", "--strict", error="syntax graph punctuation")

    # The graph reader, source writer and C emitter must agree on both
    # sides of the JSON precision boundary and at the signed extremes.
    limit = (1 << 53) - 1
    for n in (low, -limit - 1, -limit, 0, limit, limit + 1, high):
        program(str(n), bounds=f"{n}..{n}")
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        doc = json.loads(graph.read_bytes())
        fn = doc["functions"][0]
        stored = str(n) if abs(n) > limit else n
        assert fn["output"] == [stored, stored]
        assert fn["ensures"][2] == fn["nodes"][0]["expr"] == stored
        src.write_bytes(invoke(clc, "source", graph, "--strict"))
        assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
        literal = "(-9223372036854775807LL - 1LL)" if n == low else f"{n}LL"
        for cmd in ("emit-c", "emit-module"):
            assert literal.encode() in invoke(clc, cmd, graph, "value", "--strict")
        fn["output"][0] = n if isinstance(stored, str) else str(n)
        graph.write_text(json.dumps(doc))
        invoke(clc, "emit-c", graph, "value", "--strict", error="range")

    # Comparing opposite endpoints must not form their signed difference.
    # A negative remainder also detects unsigned emission of the MIN literal.
    program(f"mode == 0 ? (a < b ? a : b) : mode == 1 ? (a > b ? a : b) : a % ({low})",
            f"a: {full}, b: {full}, mode: 0..2", "a,b,mode")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    (work / "i64.c").write_bytes(invoke(clc, "emit-c", src, "value", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "i64.c", "/Fei64.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "i64.c", "-o", "i64.exe")
    for a, b, mode, expected in [(low, high, 0, low), (high, low, 0, low),
                                 (low, high, 1, high), (high, low, 1, high),
                                 (-1, high, 2, -1), (low, 0, 2, 0)]:
        args = str(a), str(b), str(mode)
        actual = int(invoke(clc, "run", graph, "value", *args, "--strict"))
        assert actual == int(invoke(work / "i64.exe", *args)) == expected

    for expr, expected in [(f"{low} - ({low})", 0), ("3037000499 * 3037000499", 3037000499**2),
                           ("2147483647 + 1", 2147483648)]:
        program(expr)
        assert int(invoke(clc, "run", src, "value", "--strict")) == expected
    for expr in [f"{high} + 1", f"{low} - 1", f"-({low})", f"{low} * -1",
                 "3037000500 * 3037000500", f"{low} / -1", f"{low} % -1"]:
        program(expr)
        invoke(clc, "emit-c", src, "value", "--strict", error="overflow")
    for expr in [str(low - 1), str(high + 1)]:
        program(expr)
        invoke(clc, "check", src, error="range")
    program("0", bounds=f"0..{high + 1}")
    invoke(clc, "check", src, error="range")
    program(f"{low} / 0")
    invoke(clc, "check", src, error="division-by-zero")

    # The outer operation restores an operand even where independent
    # endpoint arithmetic would overflow. The inner operation must fit.
    for expr, start, stop, probe, claim in [
            ("(x+y)-y", low, high-1, high-1, "x"),
            ("(x+y)-x", low, high-1, low, "y"),
            ("(x-y)+y", low+1, high, low+1, "x"),
            ("y+(x-y)", low+1, high, high, "x"),
            ("x-(x-y)", low+1, high, low+1, "y")]:
        limits = f"{start}..{stop}"
        program(expr, f"x: {limits}, y: 0..1", "x,y", claim=claim,
                bounds=limits if claim == "x" else "0..1")
        actual = int(invoke(clc, "run", src, "value", str(probe), "1", "--strict"))
        assert actual == (probe if claim == "x" else 1), expr
        program(expr, f"x: {full}, y: 0..1", "x,y", claim=claim)
        invoke(clc, "check", src, "--strict", error="overflow")

    program("-(-x)", f"x: {low+1}..{high}", "x", claim="x")
    assert int(invoke(clc, "run", src, "value", str(high), "--strict")) == high
    program("-(-x)", f"x: {full}", "x", claim="x")
    invoke(clc, "check", src, "--strict", error="overflow")
    program("y-(x-y)", f"x: 0..{high-1}, y: 0..1", "x,y", claim="x")
    invoke(clc, "check", src, "--strict", error="proof-required")

    # An assignment can preserve a value or replace it with another
    # value of the same range. The variable's spelling does not decide.
    for replacement in ("y", "z"):
        src.write_text(f"""intent Restore<i64>(x: 0..{high-1}, y: 0..1, z: 0..1) -> {full} {{
    uses []; ensures result == x;
}}
proc restore implements Restore {{
    [y] var offset = y;
    [x,offset] var sum = x + offset;
    [{replacement}] offset = {replacement};
    [sum,offset] return sum - offset;
}}
""")
        invoke(clc, "check", src, "--strict", error="proof-required" if replacement == "z" else None)

    # The smallest divisor magnitude controls identity, while the largest
    # controls the general bound. Neither requires taking abs(INT64_MIN).
    for divisors in (f"{low}..{low}", f"{low}..-11", f"11..{high}"):
        program("x % y", f"x: -10..10, y: {divisors}", "x,y", claim="x", bounds="-10..10")
        invoke(clc, "check", src, "--strict")
        program("x / y", f"x: -10..10, y: {divisors}", "x,y", claim="0", bounds="0..0")
        invoke(clc, "check", src, "--strict")
    program("x % y", "x: -20..10, y: 1..100", "x,y", bounds="-20..10")
    invoke(clc, "check", src, "--strict")
    for divisors, code in [("-1..1", "division-by-zero"), ("-2..-1", "overflow")]:
        program("x % y", f"x: {low}..0, y: {divisors}", "x,y")
        invoke(clc, "check", src, "--strict", error=code)
    for dividend, divisor in [("-10..10", "10..11"), (f"{low}..0", f"{low}..{low}")]:
        program("x % y", f"x: {dividend}, y: {divisor}", "x,y", claim="x")
        failure = subprocess.run([clc, "diagnose", src, "--strict"], capture_output=True, timeout=10)
        assert failure.returncode == 1 and json.loads(failure.stdout)["code"] in {
            "proof-required", "postcondition"}, failure

    # A non-machine limit is useful even if all independent endpoint
    # products fit. A strict comparison leaves at least one unit spare.
    for factor, comparison, order in [(f"1..{high}", "<", "x*k"), (f"{low}..-1", ">", "k*x")]:
        inputs = f"x: {full}, k: {factor}"
        lower = ">=" if comparison == "<" else "<="
        guard = f"requires x {lower} -1000000/k && x {comparison} 1000000/k;"
        program(order, inputs, "x,k", guard=guard, bounds="-1000000..999999")
        invoke(clc, "check", src, "--strict")
        program(order, inputs, "x,k", guard=guard.replace(f" {comparison} 1", f" {comparison}= 1"),
                bounds="-1000000..999999")
        invoke(clc, "emit-c", src, "value", "--strict", error="output-range")
    program("x*k", "x:0..1000000000, k:1..1000000000", "x,k",
            guard="requires x <= 1000000/k;", bounds="0..1000000")
    invoke(clc, "check", src, "--strict")
    # A quotient guard can establish an entirely positive or negative
    # range. At |k| = 4 the largest remainder of 15 is 3. A strict
    # comparison must move past 15 itself. All eight bounds are attained.
    for factors, ge, le, sign in [("2..4", ">=", "<=", 1), ("-4..-2", "<=", ">=", -1)]:
        for expr, first, last, lo, hi, x in [
                ("x*k", f"x {ge} 15/k", f"x {le} 100/k", 12, 100, 3),
                ("k*x", f"x {ge} -100/k", f"x {le} -15/k", -100, -12, -3),
                ("k*x", f"x {ge[0]} 15/k", f"x {le} 100/k", 16, 100, 4),
                ("x*k", f"x {ge} -100/k", f"x {le[0]} -15/k", -100, -16, -4)]:
            inputs = f"x:{full}, k:{factors}"
            guard = f"requires {first} && {last};"
            program(expr, inputs, "x,k", guard=guard, bounds=f"{lo}..{hi}")
            assert int(invoke(clc, "run", src, "value", str(x*sign), str(4*sign), "--strict")) == x*4
            program(expr, inputs, "x,k", guard=guard, bounds=f"{lo+(lo > 0)}..{hi-(hi < 0)}")
            invoke(clc, "emit-c", src, "value", "--strict", error="output-range")

    # Truncation toward zero gives (-5 / 2) * 2 == -4. The upper
    # bound is zero, not -5. Its mirror must not certify +5 either.
    for num, bounds in [(-5, "-100..-5"), (5, "5..100")]:
        program("x*k", "x:-5..5, k:1..10", "x,k", guard=f"requires x == {num}/k;", bounds=bounds)
        invoke(clc, "check", src, "--strict", error="output-range")
    program("x*k", f"x:0..{high}, k:1..{high}, d:1..{high}", "x,k",
            guard="requires x <= 1000000/d;")
    invoke(clc, "check", src, "--strict", error="overflow")
    # A high guard does not cover the low end, or a subsequent product.
    program("x*k", f"x:{full}, k:1..{high}", "x,k", guard="requires x <= 1000000/k;")
    invoke(clc, "check", src, "--strict", error="overflow")
    program("x*k + y*k", f"x:0..{high}, y:0..{high}, k:1..{high}", "x,y,k",
            guard="requires x <= 1000000/k;")
    invoke(clc, "check", src, "--strict", error="overflow")

    example = root / "examples/bounded_product.cl"
    graph.write_bytes(invoke(clc, "graph", example, "--strict"))
    (work / "fence.c").write_bytes(invoke(clc, "emit-c", graph, "boundedProduct", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "fence.c", "/Fefence.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "fence.c", "-o", "fence.exe")
    for x, k in [(low, 0), (0, low), (0, high), (1000, -1000), (-1000, -1000), (333333, 3)]:
        args = str(x), str(k)
        result = int(invoke(clc, "run", graph, "boundedProduct", *args, "--strict"))
        assert result == x*k == int(invoke(work / "fence.exe", *args))
    for x, k in [(1, low), (low, -1), (-333334, 3), (1001, -1000)]:
        args = str(x), str(k)
        invoke(clc, "run", graph, "boundedProduct", *args, "--strict", error="precondition")
        failed = subprocess.run([work / "fence.exe", *args], capture_output=True, timeout=5)
        assert failed.returncode == 2 and not failed.stdout, failed

    # Only the same symbolic value supplies a nonnegative square. The
    # corner products must still fit, including the negative endpoint.
    root_limit = 3037000499
    signed = f"{-root_limit}..{root_limit}"
    squared = f"0..{root_limit ** 2}"
    program("x*x", f"x: {signed}", "x", bounds=squared)
    invoke(clc, "check", src, "--strict")
    program("x*y", f"x: {signed}, y: {signed}", "x,y", bounds=squared)
    invoke(clc, "check", src, "--strict", error="output-range")
    for inputs in ("-3037000500..1", "-1..3037000500"):
        program("x*x", f"x: {inputs}", "x", bounds=f"0..{high}")
        invoke(clc, "check", src, "--strict", error="overflow")
    for expr in (f"x * {low}", f"{low} * x"):
        program(expr, "x: 0..1", "x", bounds=f"{low}..0")
        for digit in (0, 1):
            assert int(invoke(clc, "run", src, "value", str(digit), "--strict")) == low * digit

    # Nonzero equal operands cannot form MIN / -1, even if both endpoints
    # belong to the input interval. Different operands still can.
    for op, exact in (("/", "1"), ("%", "0")):
        constant = f"{exact}..{exact}"
        for limits in (f"{low}..-1", f"1..{high}"):
            program(f"x {op} x", f"x: {limits}", "x", claim=exact, bounds=constant)
            invoke(clc, "check", src, "--strict")
            program(f"x {op} y", f"x: {limits}, y: {limits}", "x,y", claim=exact,
                    guard="requires x == y;", bounds=constant)
            invoke(clc, "check", src, "--strict")
        program(f"x {op} x", "x: -1..1", "x", claim=exact, bounds=constant)
        invoke(clc, "check", src, "--strict", error="division-by-zero")
        program(f"x {op} y", "x: 1..10, y: 1..10", "x,y", bounds=constant)
        invoke(clc, "check", src, "--strict", error="output-range")
        program(f"x {op} y", f"x: {low}..-1, y: {low}..-1", "x,y")
        invoke(clc, "check", src, "--strict", error="overflow")

    # Repeated reads only identify the same value when the cell and
    # its contents are unchanged. Writing a different cell is harmless.
    program("a[i]*a[i]", "a[2]: -10..10, i: 0..1", "a,i", bounds="0..100")
    invoke(clc, "check", src, "--strict")
    for guard in ("requires i == j;", ""):
        program("a[i]*a[j]", "a[2]: -10..10, i: 0..1, j: 0..1", "a,i,j", guard=guard, bounds="0..100")
        invoke(clc, "check", src, "--strict", error=None if guard else "output-range")
    for op, values, bounds in (("*", "-10..10", "0..100"), ("/", "1..10", "1..1"), ("%", "1..10", "0..0")):
        for target in (0, 1):
            rhs = "incoming" if target == 0 else "data[0]"
            src.write_text(f"""intent Change<i64>(data[2]: {values}, incoming: {values}) -> {bounds} {{
    uses [];
    updates data[{target}] = incoming;
    ensures result == data[0] {op} {rhs};
}}
proc change implements Change {{
    [data] var old = data[0];
    [data,incoming] data[{target}] = incoming;
    [old,data] return old {op} data[0];
}}
""")
            invoke(clc, "check", src, "--strict", error="output-range" if target == 0 else None)

    program("2147483648", width="", bounds="0..2147483647")
    invoke(clc, "check", src, error="range")
    program("2147483647 + 1", width="", bounds="0..2147483647")
    invoke(clc, "check", src, error="overflow")

    # Parsing a number must preserve the location until the last digit is checked.
    program(f"\n{high + 1}\n", claim="0")
    err = subprocess.run([clc, "diagnose", src], capture_output=True, timeout=10)
    assert err.returncode == 1 and json.loads(err.stdout)["location"]["line"] == 5, err
    # A callee's defining expression uses its own width. The returned value
    # is still checked against the caller's width, even if later cancelled.
    mixed = """proc keep implements Keep { [x] var y = x+1; [y] return y-1; }
intent Keep<i64>(x: 0..2147483647) -> 0..2147483647 { uses []; ensures result == (x+1)-1; }
intent Use(x: 0..2147483647) -> 0..2147483647 { uses [Keep]; ensures result == x; }
fn use implements Use { return [x,keep] = keep(x); }"""
    src.write_text(mixed)
    assert int(invoke(clc, "run", src, "use", "2147483647", "--strict")) == 2147483647
    src.write_text(mixed.replace("return y-1", "return y").replace("(x+1)-1", "x+1")
                   .replace("-> 0..2147483647", "-> 0..2147483648", 1)
                   .replace("keep(x);", "keep(x)-1;"))
    invoke(clc, "check", src, error="overflow")

    # An unrelated full-width axis must not overflow the entry witness.
    program("x", f"x: {full}, y: 0..10", "x", guard="requires y == 5;")
    invoke(clc, "check", src, "--strict")
    # Neither equal intervals nor copying a row to scale it establishes identity.
    for expr, inputs, deps in [("y", f"x: {full}, y: {full}", "y"),
                               ("2*x", f"x: 0..{high // 2}", "x")]:
        program(expr, inputs, deps, claim="x")
        r = subprocess.run([clc, "diagnose", src, "--strict"], capture_output=True, timeout=10)
        assert r.returncode == 1 and json.loads(r.stdout)["code"] in {"proof-required", "postcondition"}, r

    # Transfer x cmp n-y to the sum and x cmp y+n or y cmp x-n
    # to the difference. Include exact affine operands, which do not
    # occupy an entry in the arithmetic table, and a transitive guard.
    positive = f"0..{high}"
    for expr, inputs, guard, out in [
            ("a+b", f"a:{positive}, b:{positive}", "a <= 100-b", "0..100"),
            ("b+a", f"a:{positive}, b:{positive}", "a < 100-b", "0..99"),
            ("a+b", f"a:{positive}, b:0..90", "a <= 100-b", "0..100"),
            ("a+b", f"a:{positive}, b:{positive}, cap:50..100", "a <= cap-b", "0..100"),
            ("a+b", f"a:{positive}, b:{positive}, t:{positive}", "a <= t && t <= 100-b", "0..100"),
            ("a+b", f"a:{low}..0, b:{low}..0", "a >= -100-b", "-100..0"),
            ("a-b", f"a:{positive}, b:{positive}", "a >= b", positive),
            ("a-b", f"a:{positive}, b:{positive}", "a > b", f"1..{high}"),
            ("a-b", f"a:{positive}, b:0..{high-100}", "a <= b+100 && a >= b", "0..100"),
            ("a-b", f"a:{positive}, b:0..{high-100}", "a < 100+b && a >= b", "0..99"),
            ("a-b", f"a:{positive}, b:{positive}", "b >= a-100 && a >= b", "0..100"),
            ("a-b", f"a:{positive}, b:{positive}", "b < a-10", f"11..{high}")]:
        program(expr, inputs, "a,b", guard=f"requires {guard};", bounds=out)
        invoke(clc, "check", src, "--strict")

    # Project a guarded result interval onto both original operands.
    # Every interval below is attained at both ends. Shrinking either
    # end by one must therefore be rejected, including negative inputs.
    negative = f"{low}..0"
    for x, y, t, guard, result, lower, upper in [
            (positive, "1..100", "0..1000000", "t == x-y", "x", 1, 1000100),
            (positive, "1..100", "0..1000000", "x-y == t", "x", 1, 1000100),
            (positive, "1..100", "0..1000000", "t < x-y", "x", 2, high),
            ("1..100", positive, "0..1000000", "t == x-y", "y", 0, 100),
            (positive, "-100..-1", "0..1000000", "t == x+y", "x", 1, 1000100),
            ("-100..-1", positive, "0..1000000", "t == x+y", "y", 1, 1000100),
            (negative, "1..100", "-1000000..0", "t == x+y", "x", -1000100, -1),
            ("-100..-1", negative, "0..1000000", "t == x-y", "y", -1000100, -1),
            (positive, f"0..{high-100}", "0..100", "x < t-y", "t", 1, 100),
            (positive, "1..100", "0..1000000", "x-y == t && t == 100", "x", 101, 200),
            (positive, "1..100", "0..1000000", "t == x-y && y >= 70", "x", 70, 1000100),
            (positive, "1..100", "0..1000000", "t == x-y && t > 0", "x", 2, 1000100)]:
        for lo, hi in ((lower, upper), (lower+1, upper), (lower, upper-1)):
            program(result, f"x:{x}, y:{y}, t:{t}", result, guard=f"requires {guard};", bounds=f"{lo}..{hi}")
            invoke(clc, "check", src, "--strict", error=None if (lo, hi) == (lower, upper) else "output-range")

    # A contradiction discards only the impossible path. A singleton
    # must still run the body and verify its complete postcondition.
    inputs = f"x:{positive}, y:1..100, t:0..1000000"
    for guard, bounds, error in [
            ("x-y == t && x == 0", positive, "empty-domain"),
            ("x-y == t && x <= 1", "1..1", None),
            ("x-y == t && x <= 1", "0..0", "output-range"),
            ("x-y == t && (x == 0 || x <= 1)", "1..1", None),
            ("x-y == t && (x == 0 || x <= 2)", "1..1", "output-range")]:
        program("x", inputs, "x", guard=f"requires {guard};", bounds=bounds)
        invoke(clc, "check", src, "--strict", error=error)
    program("x", f"x:{positive}, y:{positive}, t:0..100", "x", guard="requires t == x+y;")
    invoke(clc, "check", src, "--strict", error="overflow")
    # A single valid set of arguments cannot certify another output
    # for the other inputs, even when the adjusted candidate is valid.
    program("x", f"x:{positive}, y:-100..-1, t:0..1000000", "x",
            guard="requires t == x+y;", claim="100")
    invoke(clc, "check", src, "--strict", error="proof-required")

    # The relation must hold for this particular c. Neither another
    # variable with identical bounds nor a stronger predicate is valid.
    for expr, guard, claim, rejected in [
            ("a+b", "a <= c-b", "result <= c", False),
            ("b+a", "a < c-b", "c > result", False),
            ("a-b", "a <= c+b", "result <= c", False),
            ("a-b", "b >= a-c", "c >= result", False),
            ("a-b", "b < a-c", "result > c", False),
            ("a-b", "b == a-c", "result == c", False),
            ("a+b", "a <= c-b", "result < c", True),
            ("a+b", "a <= t-b", "result <= c", True),
            ("a+b", "a <= c-b", "result <= t", True)]:
        inputs = f"a:{positive}, b:0..{high-100}, c:1..100, t:1..100"
        src.write_text(f"""intent Bound<i64>({inputs}) -> {full} {{
    uses []; requires {guard}; ensures result == {expr} && {claim};
}}
fn value implements Bound {{ return [a,b] = {expr}; }}
""")
        if rejected:
            invoke(clc, "emit-c", src, "value", "--strict", error="proof-required")
        else:
            invoke(clc, "check", src, "--strict")
            if "==" in guard:
                src.write_text(src.read_text().replace("c:1..100, t:1..100", "c:0..100, t:0..100"))
                invoke(clc, "check", src, "--strict")
    for guard in ("a <= 100-b", "a <= 100-c"):
        program("a+b", f"a:{full}, b:1..{high}, c:1..{high}", "a,b",
                guard=f"requires {guard};", bounds="0..100")
        invoke(clc, "check", src, "--strict", error="output-range" if guard.endswith("b") else "overflow")

    for expr, guard, a_range, limits in [
        ("a + b", f"a <= {high} - b", full, f"1..{high}"),
        ("a - b", f"a >= {low} + b", full, f"1..{high}"),
        ("a * b", f"a <= {high} / b", f"0..{high}", f"1..{high}"),
        ("a * b", f"a >= {high} / b", f"{low}..0", f"{low}..-1"),
    ]:
        # Exact operands matter. The same bounds for c cannot justify use of b.
        inputs = f"a: {a_range}, b: {limits}, c: {limits}"
        program(expr, inputs, "a,b", guard=f"requires {guard};")
        invoke(clc, "check", src, "--strict")
        program(expr, inputs, "a,b", guard=f"requires {guard.replace('b', 'c')};")
        invoke(clc, "check", src, error="overflow")
    program("a + b", f"a: {full}, b: 1..{high}", "a,b",
            guard=f"requires a <= ({high} - b) + 1;")
    invoke(clc, "check", src, error="overflow")
    for guard in ["y < z && x < y", "x == y && y == 1"]:
        program("x", f"x: {full}, y: {full}, z: {full}", "x", guard=f"requires {guard};")
        invoke(clc, "check", src, "--strict")
    # Replay must reach the same condition even after finding a witness.
    # Otherwise a choice for z can be applied to x and hide a bad branch.
    for y_range in [full, "0..10"]:
        inputs = f"x: {full}, y: {y_range}, z: 0..1"
        for bad, code in [("1/0", "division-by-zero"), (f"{high}+1", "overflow"),
                          ("1", "proof-required")]:
            program(f"x == 1 ? (z == 0 ? 0 : {bad}) : 0", inputs, "x,z", claim="0",
                    guard="requires x == y && y == 1;", bounds="0..1")
            invoke(clc, "emit-c", src, "value", "--strict", error=code)
    program("9007199254740992 + 9007199254740992 + 1", bounds=f"0..{high}")
    assert int(invoke(clc, "run", src, "value")) == 2**54 + 1
    loop = f"""intent Drain<i64>(x: 0..{high}) -> 0..0 {{ uses []; ensures result == 0; }}
proc drain implements Drain {{
    [x] var n: 0..{high} = x;
    [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; {{ [n] n = n - 1; }}
    [n] return n;
}}"""
    src.write_text(loop)
    assert int(invoke(clc, "run", src, "drain", "3", "--strict")) == 0
    src.write_text(loop.replace("n - 1", "n - 0"))
    invoke(clc, "check", src, error="loop-decreases")


def check_affine_orders():
    src, graph = work / "fits.cl", work / "fits.json"
    code = (root / "examples/fits.cl").read_text(encoding="utf-8")
    src.write_text(code)
    data = json.loads(invoke(clc, "graph", src, "--strict"))
    needed = data["functions"][0]["body"][0]
    assert needed[-1] == ["+", "header", "payload"]
    for expr, node, good in [
            ("header + payload", ["+", "header", "payload"], True),
            ("payload + header", ["+", "payload", "header"], True),
            ("2 * header + payload - header", ["-", ["+", ["*", 2, "header"], "payload"], "header"], True),
            ("2 * header + payload", ["+", ["*", 2, "header"], "payload"], False),
            ("header + payload + 1", ["+", ["+", "header", "payload"], 1], False),
            ("payload - header", ["-", "payload", "header"], False)]:
        src.write_text(code.replace("header + payload;", expr + ";"))
        needed[-1] = node
        graph.write_text(json.dumps(data))
        for path in (src, graph):
            if good:
                assert b"3 symbolic paths" in invoke(clc, "check", path, "--strict")
            else:
                invoke(clc, "emit-c", path, "fits", "--strict", error="proof-required Fits")

    # This range is too wide for an affine axis. Only an established
    # nonzero factor may project an exact product back to its operand.
    times = """intent Times<i64>(x:0..10000000000000000, k:0..4) -> 0..8 {
        uses []; requires GUARD; ensures result == x;
    }
    fn times implements Times { return [] = 4; }
    """
    for guard, valid in (("3*x == 12", True), ("x * -3 == -12", True),
                         ("x*k == 12 && k == 3", True), ("x*k == 12", False),
                         ("k == 0 && x*k == 0", False), ("3*x == 15", False)):
        src.write_text(times.replace("GUARD", guard))
        if valid:
            graph.write_bytes(invoke(clc, "graph", src, "--strict"))
            assert int(invoke(clc, "run", graph, "times", "4", "3", "--strict")) == 4
        else:
            invoke(clc, "check", src, "--strict", error="proof-required Times")

    # Rebuilt affine values do not need a vacant arithmetic term slot.
    fill = "\n".join(f"[available] assert available / {j} <= 9223372036854775807;" for j in range(2, 98))
    src.write_text(code.replace("[payload,header] var", fill + "\n[payload,header] var"))
    assert b"3 symbolic paths" in invoke(clc, "check", src, "--strict")
    src.write_text(code)
    (work / "fits.c").write_bytes(invoke(clc, "emit-c", src, "fits", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "fits.c", "/Fefits.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "fits.c", "-o", "fits.exe")
    for value in (-(1 << 63), -1, 0, 2047, 2048, 2049, (1 << 63)-1):
        args = str(value), "1024", "1024"
        assert int(invoke(clc, "run", src, "fits", *args, "--strict")) == (value >= 2048)
        assert int(invoke(work / "fits.exe", *args)) == (value >= 2048)

    # The prefix can absorb one opposing step only when it is strict.
    # A different coefficient, an independent variable or an opaque
    # product cannot supply a missing equality.
    template = """intent Gap<i64>(room: -9223372036854775808..9223372036854775807,
                x: 0..32, y: 0..32, z: 0..32) -> 0..0 {
    uses []; requires GUARD; ensures result == 0;
}
proc gap implements Gap { [DEPS] assert CLAIM; [] return 0; }
"""
    for guard, claim, good in [
            ("room >= x+y", "y+x <= room", True), ("room >= x+y", "y+x < room", False),
            ("room > x+y", "y+x+1 <= room", True), ("room > x+y", "y+x+2 <= room", False),
            ("x+y > room", "room <= y+x-1", True), ("x+y > room", "room <= y+x-2", False),
            ("x+y == room", "2*x+y-x == room", True), ("room <= x+y", "room < y+x+1", True),
            ("room > x+y", "room >= 1+2*x+y-x", True), ("room >= x+y", "room >= y+z", False),
            ("room == x+y", "room == 2*x+y", False), ("room > x+y", "room >= x*y", False),
            ("room == x*y", "room == z*y", False), ("room > x*y", "room > x*z", False)]:
        deps = ",".join(name for name in ("room", "x", "y", "z") if name in claim)
        src.write_text(template.replace("GUARD", guard).replace("DEPS", deps).replace("CLAIM", claim))
        invoke(clc, "emit-c", src, "gap", "--strict", error=None if good else "assertion proof required")


def check_integer_steps():
    src, graph = work / "step.cl", work / "step.json"
    high = (1 << 63) - 1
    wide = (root / "examples/count_wide.cl").read_text(encoding="utf-8")
    src.write_text(wide)
    data = json.loads(invoke(clc, "graph", src, "--strict"))
    update = data["functions"][0]["body"][1][-1][0]
    assert update[-1] == ["+", 1, "i"]
    # The full i64 proof is independent of the concrete loop length.
    for expression, node, error in (
            ("1 + i", ["+", 1, "i"], None),
            ("i + 1", ["+", "i", 1], None),
            ("i - (-1)", ["-", "i", -1], None),
            ("0 + i", ["+", 0, "i"], "loop-decreases"),
            ("2 + i", ["+", 2, "i"], "overflow"),
            ("1 - i", ["-", 1, "i"], "local-range")):
        src.write_text(wide.replace("1 + i", expression))
        update[-1] = node
        graph.write_text(json.dumps(data))
        for path in (src, graph):
            invoke(clc, "check", path, "--strict", error=error)
            if not error:
                for n in (0, 1, 9):
                    assert int(invoke(clc, "run", path, "countWide", str(n), "--strict")) == n
    # Leave room to move by two, so the invariant itself must reject it.
    limited = wide.replace(str(high), str(high - 1), 1)
    for change in (limited.replace("1 + i", "2 + i"),
                   limited.replace("while (i < n)", "while (i <= n)")):
        src.write_text(change)
        invoke(clc, "emit-c", src, "countWide", "--strict", error="loop-invariant")

    # Fill the term table with distinct earlier arithmetic. A rank still
    # has direct operand edges even if there is no free table position.
    drain = f"""intent Drain<i64>(x: 0..{high}, k: 1..1) -> 0..0 {{ uses []; ensures result == 0; }}
proc drain implements Drain {{
    [x] var n: 0..{high} = x;
    [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; {{
        FILL
        STEP
    }}
    [n] return n;
}}"""
    fill = "\n".join(f"[n] assert n - {j} >= -{j};" for j in range(2, 98))
    for earlier in ("", fill):
        for statement in ("[n] n = n-1;", "[n] n = -1+n;", "[n,k] n = n-k;"):
            src.write_text(drain.replace("FILL", earlier).replace("STEP", statement))
            graph.write_bytes(invoke(clc, "graph", src, "--strict"))
            assert invoke(clc, "emit-c", src, "drain", "--strict") == invoke(
                clc, "emit-c", graph, "drain", "--strict")
        src.write_text(drain.replace("FILL", earlier).replace("STEP", "[n,k] n = n-k;").replace("k: 1", "k: 0"))
        invoke(clc, "emit-c", src, "drain", "--strict", error="loop-decreases")


def check_correlated_products():
    src, graph = work / "product.cl", work / "product.json"

    def check(inputs, a, b, lo, hi, *, deps="x", width="", error=None):
        src.write_text(f"""intent Product{width}({inputs}) -> {lo}..{hi} {{
    uses []; ensures result == ({b}) * ({a});
}}
fn product implements Product {{ return [{deps}] = ({a}) * ({b}); }}
""")
        invoke(clc, "check", src, "--strict", error=error)

    # Compute the exact range independently. The contract reverses the factors.
    axes = "x: -2..2, y: -2..2"
    for slope, shift in ((1, -5), (1, 4), (-1, -4), (-1, 5)):
        a = "2*x+y"
        b = f"{shift}+y+x*2" if slope == 1 else f"{shift}-y-x*2"
        values = [t * (shift + slope*t) for t in range(-6, 7)]  # every attainable 2*x+y
        lo, hi = min(values), max(values)
        check(axes, a, b, lo, hi, deps="x,y")
        check(axes, a, b, lo + (slope == 1), hi - (slope == -1),
              deps="x,y", error="output-range")

    # Neither equal intervals nor matching just one coefficient is sufficient.
    check("x: 0..5, y: 0..5", "x", "5-y", 0, 6, deps="x,y", error="output-range")
    check("x: -5..5, y: -5..5", "x%3", "y%3", 0, 4, deps="x,y", error="output-range")
    for lo, hi in ((0, 4), (-4, 0)):
        check(axes, "x+y", "x-y", lo, hi, deps="x,y", error="output-range")
    check("x: 0..1", "(x+2147483647)-2147483647", "1-x", 0, 0, error="overflow")

    # At the i64 threshold the next integer overflows even at a real midpoint.
    for limit in (6_074_000_999, 6_074_001_000):
        peak = limit**2 // 4
        inputs = f"x: 0..{limit}"
        error = "overflow" if peak >= 2**63 else None
        check(inputs, "x", f"{limit}-x", 0, min(peak, 2**63-1), width="<i64>", error=error)
        check(inputs, f"x-{limit}", "x", max(-peak, -2**63), 0, width="<i64>", error=error)
    # A safe upper bound does not excuse underflow at the other end.
    check("x: -3037000500..0", "x", "1-x", -2**63, 0, width="<i64>", error="overflow")

    limit = 6_000_000_000
    check(f"x: 0..{limit}", "x", f"{limit}-x", 0, limit**2 // 4, width="<i64>")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    (work / "product.c").write_bytes(invoke(clc, "emit-c", graph, "product", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "product.c", "/Feproduct.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "product.c", "-o", "product.exe")
    for x in (0, limit // 2 - 1, limit // 2, limit):
        answer = int(invoke(clc, "run", src, "product", str(x), "--strict"))
        assert answer == int(invoke(work / "product.exe", str(x))) == x * (limit - x)


def check_decimal_slices():
    # A long concatenation exhausts the 96 cached terms. Its last slices
    # still have identical, ordered division and remainder operands.
    parts = []
    digits = "9876543210123456789"
    for i in reversed(range(19)):
        index = f"9+x/{10**i}%10" if i else "9+x%10"
        width = (f"((x/10>=0 ? x/10 : -(x/10))+{10**18-10**(i-1)})/{10**18}"
                 if i else "1")
        parts.append(f"digits[{index}:{index}+{width}]")

    def program(terms):
        expr = " + ".join(terms)
        return f"""intent Magnitude<i64>(digits: string, x: -9223372036854775808..9223372036854775807) -> string {{
    uses [];
    requires digits == "{digits}";
    ensures result == {expr};
}}
proc magnitude implements Magnitude {{
    [digits,x] return {expr};
}}
"""

    src = work / "decimal.cl"
    src.write_text(program(parts), encoding="utf-8")
    invoke(clc, "check", src, "--strict")
    for value in (-(1 << 63), -100, -1, 0, 10, 90, (1 << 63) - 1):
        assert invoke(clc, "run", src, "magnitude", digits, str(value), "--strict").strip() == str(abs(value)).encode()

    # Changing only the end divisor makes the tens slice run backwards at 90.
    parts[-2] = parts[-2].replace(":9+x/10%10", ":9+x/11%10")
    src.write_text(program(parts), encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="slice-range")


def check_order_reductions():
    src, graph = work / "scaled.cl", work / "scaled.json"
    scaled = (root / "examples/scaled_order.cl").read_text(encoding="utf-8")
    src.write_text(scaled)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    for path in (src, graph):
        for name, args, expected in (("comesFirst", (-10**9, 10**9, 10**9), 1),
                                     ("descending", (-10**9, 10**9, -10**9), 1),
                                     ("descending", (-1, 1, 0), 0),
                                     ("countdown", (10, 100), 0)):
            assert int(invoke(clc, "run", path, name, *map(str, args), "--strict")) == expected

    def verify(program, error=None):
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)

    # Cancellation never excuses evaluation of an overflowing product.
    for old, new, reason in [
        ("scale: 1..", "scale: 0..", "proof-required"),
        ("scale: 1..1000000000", "scale: 1..1000000000000", "overflow"),
        ("7 + scale", "8 + scale", "proof-required"),
        ("k: 1..", "k: 0..", "loop-decreases"),
    ]:
        verify(scaled.replace(old, new), reason)
    # Both copies predate the factor's sign test. A fresh assignment
    # to the same variable cannot reuse the previous symbolic identity.
    verify("""intent Stale<i64>(x:0..2000000000000000000, y:0..2000000000000000000,
        k:1..2) -> 1..1 { uses []; ensures result == 1; }
proc stale implements Stale {
    [k] var factor: -2..2 = k;
    [x,factor] var p = x * factor;
    [factor] factor = -factor;
    [y,factor] var q = y * factor;
    [p,q] if (p > q) { [x,y] assert x > y; }
    [] return 1;
}""", "assertion")
    # Subtraction is decreasing in its second operand. Crossed positions
    # cannot be cancelled, and division loses strict order through rounding.
    difference = """intent Reverse<i64>(x:0..2000000000000000000,
    y:0..2000000000000000000, base:1..2000000000000000000) -> 0..1 {
    uses []; ensures result == (x < y ? 1 : 0);
}
fn reverse implements Reverse { return [base,x,y] = base-x > base-y ? 1 : 0; }"""
    verify(difference)
    verify(difference.replace("base-y", "y-base"), "proof-required")
    verify(difference.replace("base-x > base-y", "x/base < y/base"), "proof-required")
    pair = """intent Pair<i64>(x:0..2000000000000000000, y:0..2000000000000000000,
        k:1..2, w:1..2) -> 1..1 { uses []; ensures result == 1; }
proc pair implements Pair {
    [k,w] if (k == w) { [x,k,y,w] if (x*k < y*w) { [x,y] assert x < y; } }
    [] return 1;
}"""
    verify(pair)
    verify(pair.replace("k == w", "k < w"), "assertion")

    # Equality allows substitution inside a term, even when a factor
    # changes sign. The quotient, remainder and whole part stay ordered.
    terms = """intent Terms<i64>(x:1..99, y:1..99, z:2..9, k:-3..3) -> 1..1 {
    uses []; ensures result == 1;
}
proc terms implements Terms {
    [x,y] if (x == y) {
        [x,y,z] assert x%z == y%z;
        [x,y,z] assert x/z == y/z;
        [x,y,k] assert x*k == k*y;
        [x,y,z] assert (x+1)%z == (y+1)%z;
        [x,y,z] assert x/z*z == y-y%z;
    }
    [] return 1;
}"""
    verify(terms)
    for old, new in [("x == y", "x <= y"), ("== y%z", "== z%y"), ("== y/z", "== z/y"),
                     ("y-y%z", "z-z%y"), ("(y+1)%z", "(y+2)%z"), ("k*y", "(k+1)*y")]:
        verify(terms.replace(old, new), "assertion")

    # Both safe endpoints are included. The original sum must still fit
    # before any simplification of division or remainder can take place.
    low, high = -(2**62), 2**62 - 1
    doubled = f"""intent Doubled<i64>(x:{low}..{high}) -> 1..1 {{ uses []; ensures result == 1; }}
proc doubled implements Doubled {{
    [x] assert (x+x)/2 == x;
    [x] assert (x+x)%2 == 0;
    [] return 1;
}}"""
    verify(doubled)
    for op in ("/", "%"):
        verify(doubled.replace(op+"2", op+"3"), "assertion")
        verify(doubled.replace(op+"2", op+"0"), "division-by-zero")
    for limit, outside in [(low, low-1), (high, high+1)]:
        verify(doubled.replace(str(limit), str(outside)), "overflow")

    # The same two opaque keys may coincide on one path and differ on
    # the next. A fresh assignment also loses the prior equivalence.
    opaque = """intent Opaque<i64>(x:9007199254741000..9007199254741100,
    y:9007199254741000..9007199254741100) -> 0..1 { uses []; ensures result == 1; }
proc opaque implements Opaque {
    [x] var a = x*2;
    [x] var b = x+x;
    [x,y] if (x==y) { [y] b = y+y; }
    [a,b] return a==b ? 1 : 0;
}"""
    verify(opaque)
    verify(opaque.replace("x==y", "x>=y"), "proof-required")
    verify(opaque.replace("y+y", "y+y+1"), "proof-required")

    # A full table and two disconnected groups of equality edges must
    # not spend the entire proof budget trying to intern unrelated rows.
    guards = " && ".join(f"{n}==z[{16*p+i}]" for p, n in enumerate("ab") for i in range(16))
    fill = "".join(f"[a] v=a%{i};" for i in range(2, 66))
    retry = "[b] v=b%7;" * 15
    verify(f"""intent Budget(a:0..1000, b:0..1000, z[32]:0..1000) -> 0..0 {{
    uses []; requires {guards}; ensures result == 0;
}}
proc budget implements Budget {{ [] var v=0; {fill} {retry} [v] return v-v; }}""")

    # Each unrelated operand is isolated in the equality graph. Repeating
    # a reverse search on all 64*63/2 pairs used to exhaust the per-path
    # allowance before the final, relevant substitution.
    unrelated = " && ".join(f"c==w[{i}]" for i in range(16))
    fill = "".join(f"[z] v=z[{i}]%7;" for i in range(64))
    isolated = f"""intent Probe(a:0..1000, b:0..1000, c:0..1000,
    z[64]:0..1000, w[16]:0..1000) -> 0..0 {{
    uses []; requires {unrelated} && a==b; ensures result == 0;
}}
proc probe implements Probe {{
    [] var v = 0; {fill}
    [a,b] return a%7-b%7;
}}"""
    verify(isolated)
    verify(isolated.replace("a==b", "a<=b"), "output-range probe")
    verify(isolated.replace("a==b", "b==a").replace("b%7", "b%6"), "output-range probe")

    # Keep the original order for transitive queries and retain the
    # original affine coefficients for a subsequent difference bound.
    verify("""intent Chain<i64>(a:0..4000000000000000000, b:0..4000000000000000000,
    w:0..9000000000000000000) -> 1..1 { uses []; ensures result == 1; }
proc chain implements Chain {
    [a,b,w] if (a*2 < b*2 && b*2 < w) { [a,w] assert a*2 < w; }
    [] return 1;
}""")
    verify("""intent Gap(x:0..1000, y:0..1000) -> 1..1 { uses []; ensures result == 1; }
proc gap implements Gap {
    [x,y] if (x*2 < y*2) { [x,y] assert x*2+1 <= y*2; }
    [] return 1;
}""")
    touch = """intent Touch<i64>(x:0..9223372036854775807, y:0..9223372036854775807,
    z:0..10, w:10..9223372036854775807) -> 1..1 { uses []; ensures result == 1; }
proc touch implements Touch {
    [x,y,z] if (x < y && y == z) { [x,w] assert x < w; [x,w] assert w > x; }
    [] return 1;
}"""
    verify(touch)
    verify(touch.replace("x < y", "x <= y"), "assertion")
    verify(touch.replace("w:10", "w:9"), "assertion")

    # Thirty-two independent splits on the longest path can require
    # all 64 order rows. Each false guard continues to the next one.
    def ladder(n):
        steps = "".join(f"[x,k] if (x*k <= {i+2}*k) {{ [] return 0; }}\n" for i in range(n))
        return """intent Ladder<i64>(x:0..1000,k:2..100) -> 0..0 { uses []; ensures result == 0; }
proc ladder implements Ladder {
""" + steps + "[] return 0; }"
    verify(ladder(32))
    verify(ladder(33), "budget")


def check_order():
    src, graph = work / "order.cl", work / "order.json"
    sample = (root / "examples/ordered.cl").read_text(encoding="utf-8")
    src.write_text(sample)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    for path in (src, graph):
        assert int(invoke(clc, "run", path, "markByte", "16", "3", "16", "15", "255", "--strict")) == 255
        assert int(invoke(clc, "run", path, "ordered", str(-(2**63)), "0", str(2**63-1), "--strict")) == 1
    for old, new, reason in [
        ("index < stop", "index <= stop", "index-range"),
        ("stop <= length", "stop > length", "index-range"),
        ("first < middle", "first <= middle", "assertion"),
        ("middle <= last", "middle >= last", "assertion"),
        ("middle <= last", "middle <= last && last < first", "empty-domain"),
    ]:
        src.write_text(sample.replace(old, new))
        invoke(clc, "emit-c", src, "ordered", "--strict", error=reason)

    # Reversing the order or orientation of premises must not affect the result.
    params = "a,b,c,d,e,f,g,h".split(",")
    full = f"{-(2**63)}..{2**63-1}"
    for widths in (["0..100"] * 8, [full, "0..100", "0..100", full] * 2):
        args = ", ".join(f"{n}: {r}" for n, r in zip(params, widths))
        chain = " && ".join(f"{params[i+1]} > {params[i]}" for i in reversed(range(7)))
        src.write_text(f"""intent Chain<i64>({args}) -> 0..0 {{
    uses []; requires {chain}; ensures result == 0;
}}
proc chain implements Chain {{ [a,h] assert a < h; [] return 0; }}""")
        invoke(clc, "check", src, "--strict")

    # A strict numeric gap can join separate equality chains. Inverting
    # the comparison preserves the proof. A strict peak gives no order.
    gap = f"""intent Gap<i64>(a: {full}, b: {full}, x: {full}, y: {full}) -> 0..0 {{
    uses []; ensures result == 0;
}}
proc gap implements Gap {{
    [a,b,x,y] if (a == x && b == y && x == -20 && y == 50) {{
        [a,b] assert a < b;
        [a,b] assert b > a;
        [a] assert 50 > a;
    }}
    [] return 0;
}}"""
    src.write_text(gap)
    invoke(clc, "check", src, "--strict")
    for wrong in (gap.replace("a == x", "a > x"), gap.replace("b == y", "b < y"),
                  gap.replace("assert b > a", "assert b < a")):
        src.write_text(wrong)
        invoke(clc, "check", src, "--strict", error="assertion")

    # Weak bridges must survive both walk orientations. A strict edge
    # on either side can close one integer step without proving a gap.
    touch = f"""intent Touch<i64>(a: {full}, b: {full}, x: {full}, y: {full},
                  c: {full}, d: {full}) -> 0..0 {{
    uses []; ensures result == 0;
}}
proc touch implements Touch {{
    [a,b,c,d,x,y] if (a == c && b == d && c == x && d == y) {{
        [a,b] assert a <= b;
        [a,b] assert b >= a;
    }}
    [] return 0;
}}"""
    fixed = touch.replace(f"x: {full}, y: {full}", f"x: {-(2**63)}..50, y: 50..{2**63-1}")
    cases = [fixed]
    for n in (-(2**63)+1, 50, 2**63-2):
        cases.append(touch.replace("d == y)", f"d == y && x < {n+1} && y > {n-1})"))
    for program in cases:
        src.write_text(program)
        invoke(clc, "check", src, "--strict")
        for wrong in (program.replace("a <= b", "a < b"), program.replace("b >= a", "b > a")):
            src.write_text(wrong)
            invoke(clc, "check", src, "--strict", error="assertion")
    for overlap in (fixed.replace("..50,", "..51,"), cases[2].replace("y > 49", "y > 48")):
        src.write_text(overlap)
        invoke(clc, "check", src, "--strict", error="assertion")

    # Opposite bounds force equality even when the two endpoints have
    # separate affine axes. Weakening the postcondition admits other results.
    copy = """intent Copy(x:0..9, y:0..9, z:0..9) -> 0..9 {
    uses []; requires x == y && y == z; ensures result >= z && result <= z;
}
fn copy implements Copy { return [x] = x; }"""
    src.write_text(copy)
    invoke(clc, "check", src, "--strict")
    src.write_text(copy.replace("z && result", "z || result"))
    invoke(clc, "check", src, "--strict", error="intent-uniqueness-unproved")

    # Fill the 32 facts, crossing the 16-axis boundary. No unused sign
    # slot remains for comparing the two ends of the chain.
    terms = " && ".join(f"v[{i}] == v[{i+1}]" for i in range(32))
    program = f"""intent Sequence(v[33]:0..100) -> 0..0 {{
    uses []; requires {terms}; ensures result == 0;
}}
fn test implements Sequence {{ return [v] = v[0] == v[32] ? 0 : 1/0; }}"""
    src.write_text(program)
    invoke(clc, "check", src, "--strict")
    src.write_text(program.replace("v[0] == v[32]", "v[0] != v[32]"))
    invoke(clc, "check", src, "--strict", error="division-by-zero")

    # Each body path replays the guard. Re-projecting the affine rows at
    # every propagation round used to exhaust the proof budget here.
    chain = " && ".join(f"a[{i}] == a[{i+1}]" for i in range(15))
    branches = " + ".join(f"(a[{i}] == 0 ? 0 : 0)" for i in range(16, 23))
    guarded = f"""intent Entry(a[23]:0..1) -> 0..0 {{
    uses []; requires {chain} && a[15] == 0; ensures result == 0;
}}
fn entry implements Entry {{ return [a] = {branches}; }}"""
    src.write_text(guarded)
    invoke(clc, "check", src, "--strict")
    src.write_text(guarded.replace("a[22] == 0 ? 0 : 0", "a[22] == 0 ? 0 : 1/0"))
    invoke(clc, "check", src, "--strict", error="division-by-zero")


def check_contract_orders():
    src, graph = work / "peaks.cl", work / "peaks.json"
    example = (root / "examples/peaks.cl").read_text(encoding="utf-8")
    src.write_text(example)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    (work / "peaks.c").write_bytes(invoke(clc, "emit-c", graph, "peak", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "peaks.c", "/Fepeaks.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "peaks.c", "-o", "peaks.exe")
    low, high = -(2**63), 2**63 - 1
    for values in ((high, low, 0), (low, 7, 1), (-4, -4, high), (low, low, low)):
        args = list(map(str, values))
        actual = int(invoke(clc, "run", src, "peak", *args, "--strict"))
        assert actual == int(invoke(work / "peaks.exe", *args)) == max(values)
    (work / "eight.c").write_bytes(invoke(clc, "emit-c", graph, "peakEight", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "eight.c", "/Feeight.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "eight.c", "-o", "eight.exe")
    for values in ((low, 1, 2, 3, 4, 5, 6, high), (7, 7, low, low, 7, 7, low, low)):
        args = list(map(str, values))
        actual = int(invoke(clc, "run", graph, "peakEight", *args, "--strict"))
        assert actual == int(invoke(work / "eight.exe", *args)) == max(values)

    for valid in (example.replace("result == a || result == b", "b == result || a == result"),
                  example.replace(">=", "@").replace("<=", ">=").replace("@", "<=")):
        src.write_text(valid)
        invoke(clc, "check", src, "--strict")
    for old, new, reason in [
        (" || result == y", "", "proof-required Peak"),
        ("result >= z", "result > z", "proof-required Peak"),
        (" || result == h", "", "proof-required PeakEight"),
        ("result >= z &&", "(result >= z || z == z) &&", "intent-uniqueness-unproved Peak"),
        ("result >= x && result >= y && result >= z &&", "", "intent-uniqueness-unproved Peak"),
    ]:
        src.write_text(example.replace(old, new))
        invoke(clc, "check", src, "--strict", error=reason)

    # Bound propagation alone must not spend any path choices.
    prefix = example[:example.index("intent Peak")] + """intent Check<i64>(
        x: -9223372036854775808..9223372036854775807,
        y: -9223372036854775808..9223372036854775807,
        z: -9223372036854775808..9223372036854775807) -> 1..1 {
    uses [Larger]; ensures result == 1;
}
fn verifyMax implements Check {
"""
    bounds = prefix + """    let high [larger,x,y] = larger(x,y);
    let top [larger,high,z] = larger(high,z);
    return [top,x,y,z] = top >= x && y <= top && top >= z ? 1 : 0;
}"""
    src.write_text(bounds)
    assert b"verifyMax implements Check (1 symbolic path)" in invoke(clc, "check", src, "--strict")
    for op in (">", "==", "!="):
        src.write_text(bounds.replace("top >= x", f"top {op} x"))
        invoke(clc, "check", src, "--strict", error="output-range verifyMax")
    strict = bounds.replace("top >= x", "top > x")
    src.write_text(strict.replace("ensures result == 1", "requires x < y; ensures result == 1"))
    invoke(clc, "check", src, "--strict")
    src.write_text(bounds.replace("fn larger", "unverified fn larger"))
    invoke(clc, "check", src, error="output-range verifyMax")

    # A shorter b <= c must not obscure the strict edge in x <= b < t <= c <= d.
    bridge = example[:example.index("intent Peak")] + """intent Cross<i64>(
        x: -9223372036854775808..9223372036854775807, y: -9223372036854775808..9223372036854775807,
        t: -9223372036854775808..9223372036854775807, z: -9223372036854775808..9223372036854775807)
        -> 0..0 {
    uses [Larger]; ensures result == 0;
}
proc cross implements Cross {
    [larger,x,y] var b = larger(x,y);
    [larger,b,t] var c = larger(b,t);
    [larger,c,z] var d = larger(c,z);
    [b,t] if (b < t) { [x,d] assert d > x; }
    [] return 0;
}"""
    for comparison in ("d > x", "x < d"):
        src.write_text(bridge.replace("d > x", comparison))
        invoke(clc, "check", src, "--strict")
    for guard in ("b <= t", "t < b"):
        src.write_text(bridge.replace("b < t", guard))
        invoke(clc, "check", src, "--strict", error="assertion")

    # The same choice must persist for one call, independent calls must
    # retain their own alternatives, and an exempt promise carries no facts.
    choice = prefix.replace("ensures result >= a && b <= result && (result == a || result == b)",
                            "allows result == a || result == b") + """    let high [larger,x,y] = larger(x,y);
    return [high,x,y] = high == x || high == y ? 1 : 0;
}"""
    src.write_text(choice)
    invoke(clc, "check", src)
    for invalid in (
        choice.replace("[high,x,y] = high == x || high == y", "[high,x] = high == x"),
        choice.replace("return [high,x,y] = high == x || high == y",
                       "let other [larger,x,z] = larger(x,z); return [high,other] = high == other"),
        choice.replace("fn larger", "unverified fn larger"),
        # A tautology on the input is not an alternative equation for the result.
        choice.replace("result == b", "b == b").replace("[a,b] = a >= b ? a : b", "[] = 0"),
    ):
        src.write_text(invalid)
        invoke(clc, "check", src, error="output-range verifyMax")

    # The 33rd imported edge must not displace an earlier proof or overrun storage.
    chain, prev = prefix, "x"
    for i in range(17):
        chain += f"    let h{i} [larger,{prev},y] = larger({prev},y);\n"
        prev = f"h{i}"
        if i >= 15:
            src.write_text(chain + f"    return [{prev},x] = {prev} >= x ? 1 : 0; }}")
            invoke(clc, "check", src, "--strict", error=None if i == 15 else "output-range verifyMax")


def check_equality_paths():
    src = work / "lookup.cl"
    example = root / "examples/lookup.cl"
    assert b"(13 symbolic paths)" in invoke(clc, "check", example, "--strict")
    values = "1 4 7 8 7 3 2 4 8 9 6 10".split()
    for key, result in (("7", b"2"), ("10", b"11"), ("11", b"-1")):
        assert invoke(clc, "run", example, "lookup", key, *values, "--strict").strip() == result

    # The last unequal pair must survive until the postcondition. The
    # body tests != in reverse order, including two cells of one snapshot.
    def chain(n, shared):
        key = f"data[{n}]" if shared else "key"
        prefix = "" if shared else "key: 0..65535, "
        deps = "data" if shared else "data,key"
        arms = "".join(f"{key} == data[{i}] ? {i} : " for i in range(n))
        body = "".join(f"[{deps}] if (!(data[{i}] != {key})) {{ [] return {i}; }}\n" for i in range(n))
        return (f"intent Find({prefix}data[{n + int(shared)}]: 1..65535) -> -1..{n-1} {{ "
                f"uses []; ensures result == ({arms}-1); }}\n"
                f"proc find implements Find {{ {body} [] return -1; }}\n")

    for shared in (False, True):
        program = chain(32, shared)
        src.write_text(program)
        assert b"(33 symbolic paths)" in invoke(clc, "check", src, "--strict")
        for before, after in (("return 31;", "return 30;"), ("return -1;", "return 31;")):
            src.write_text(program.replace(before, after))
            invoke(clc, "emit-c", src, "find", "--strict", error="proof-required Find")
    src.write_text(chain(33, False))
    invoke(clc, "check", src, "--strict", error="budget conditions")

    # A saved exclusion can remove an endpoint only after an equality
    # pins its peer. Cover either orientation, both ends, and i64 extremes.
    for lo in (0, -(2**63), 2**63 - 2):
        hi = lo + 1
        for x, y, point, other in (("a", "b", lo, hi), ("b", "a", hi, lo)):
            program = f"""intent Opposite<i64>(a:{lo}..{hi}, b:{lo}..{hi}) -> 0..1 {{
    uses []; ensures result == (a == b ? 0 : 1);
}}
proc opposite implements Opposite {{
    [a,b] if (a == b) {{ [] return 0; }}
    [{x}] if ({point} == {x}) {{ [{y}] assert {y} == {other}; }}
    [] return 1;
}}
"""
            for condition in (f"{point} == {x}", f"{x} == {point}"):
                case = program.replace(f"{point} == {x}", condition)
                src.write_text(case)
                invoke(clc, "check", src, "--strict")
                src.write_text(case.replace(f"assert {y} == {other}", f"assert {y} == {point}"))
                invoke(clc, "emit-c", src, "opposite", "--strict", error="assertion")

    # A hole in the interior, a different pair, or an unpinned endpoint
    # does not imply any particular direction or a narrower interval.
    for guard, claim in (("a == 1", "b != 0"), ("a == 1", "b != 2"),
                         ("a != 0", "b != 0"), ("a == 0", "c != 0")):
        target = claim[0]
        src.write_text(f"""intent Check(a:0..2, b:0..2, c:0..2) -> 0..0 {{ uses []; ensures result == 0; }}
proc inspect implements Check {{
    [a,b] if (a != b) {{ [a] if ({guard}) {{ [{target}] assert {claim}; }} }}
    [] return 0;
}}""")
        invoke(clc, "check", src, "--strict", error="assertion")

    program = """intent Signed(a:0..20,b:0..20) -> 0..1 { uses []; ensures result == (a==b ? 0 : 1); }
proc signedCase implements Signed {
    [a,b] if (a == b) { [] return 0; }
    [a,b] assert a-b != 0;
    [] return 1;
}"""
    src.write_text(program)
    assert b"(3 symbolic paths)" in invoke(clc, "check", src, "--strict")
    for claim in ("a < b", "a > b"):
        src.write_text(program.replace("a-b != 0", claim))
        invoke(clc, "check", src, "--strict", error="assertion")


def check_path_replay():
    src = work / "replay.cl"
    # The negative branch imports two fixed facts before testing y. At
    # x == 0 the entire suffix disappears. At x > 0 a remainder comparison
    # and a possible three-way contract choice replace those same slots.
    template = """intent Larger(a:0..5, b:0..5) -> 0..5 {
    uses []; ensures result >= a && result >= b && (result == a || result == b);
}
fn larger implements Larger { return [a,b] = a >= b ? a : b; }
intent Choose(a:0..2, b:0..2, c:0..2) -> 0..2 {
    uses []; ensures result == c;
}
fn choose implements Choose { return [c] = c; }
intent Probe(x:-1..1, y:0..1, z:-5..5, a:0..5, b:0..5) -> 0..0 {
    uses [Larger,Choose]; ensures result == 0;
}
proc probe implements Probe {
    [x] if (x < 0) {
        [larger,a,b] var high = larger(a,b);
        [high,a,b] assert high >= a && high >= b;
        [y] return y == 0 ? y : y-1;
    }
    [x] if (x == 0) { [] return 0; }
    [z] var r = z % 3;
    [r] if (r < 0) { [] return 0; }
    [r] if (r == 0) { [] return 0; }
    [] var last = 2;
    [choose,last] var picked = choose(0,1,last);
    [picked,last] if (picked != last) { [] return 0; }
    [y] return y == 0 ? y : FINAL;
}"""
    # x < 0 has two leaves, x == 0 has one. For x > 0 there are two
    # early exits on r, one per non-final candidate, then two leaves on y.
    for clause, candidates, flags in [
        ("ensures result == c", 1, ["--strict"]),
        ("allows result == a || (result == b || result == c)", 3, []),
    ]:
        program = template.replace("ensures result == c", clause)
        paths = 2 + 1 + 2 + (candidates - 1) + 2
        src.write_text(program.replace("FINAL", "y-1"))
        report = invoke(clc, "check", src, *flags)
        assert f"probe implements Probe ({paths} symbolic paths)".encode() in report, report
        # Only x > 0, r > 0, picked == 2, y == 1 can reach the fault.
        for expr, code in (("1/0", "division-by-zero"), ("1", "output-range probe")):
            src.write_text(program.replace("FINAL", expr))
            invoke(clc, "emit-c", src, "probe", *flags, error=code)


    # In 1.45, earlier paths could suppress an equality query at the
    # next visit to the same prefix. A choice in the second negative()
    # then moved to the first call, and even a wrong return was accepted.
    # At y=z=2 and x=1 the first call returns 1 and the second returns 0.
    branch = "".join(f"[pads] var p{j} = pads[{j}] == 0 ? 0 : 0;" for j in range(7))
    pad = "[] assert 1==1;"
    calls = """intent Negative(t:-4..4) -> 0..1 { uses []; ensures result == (t<0 ? 1 : 0); }
fn negative implements Negative { return [t] = t<0 ? 1 : 0; }
intent Repeated(y:2..4,z:2..4,x:0..3,pads[7]:0..1) -> 0..0 {
    uses [Negative]; ensures result == 0;
}
proc repeated implements Repeated {
    [y,z] if (y<z) { PADDING [] return 0; }
    [y,z] if (y==z) {
        [negative,x,y,z] if (negative((x*y)%z-1)==1) {
            [negative,x] if (negative(x%3-1)!=1) { [] return RESULT; }
            TAIL
        }
    }
    [] return 0;
}
""".replace("TAIL", pad * 700)
    for count in (0, 2482):
        program = calls.replace("PADDING", branch + pad * count)
        src.write_text(program.replace("RESULT", "1"))
        invoke(clc, "emit-c", src, "repeated", "--strict", error="output-range repeated")
    src.write_text(program.replace("RESULT", "0"))
    assert b"repeated implements Repeated (132 symbolic paths)" in invoke(clc, "check", src, "--strict")

    # Exercise the last slot and the sentinel through the actual public
    # contracts, independently of the compiler's private scratch tables.
    def core(name, values, expected=None):
        result = invoke(clc, "run", root / "compiler/core.cl", name, *map(str, values), "--strict",
                        error="precondition " if expected is None else None)
        if expected is not None:
            assert list(map(int, result.split())) == expected, (name, values, result)

    # Division and remainder must reject the same exceptional pair.
    # An unsuccessful operation must leave the output cell untouched.
    for code in (4, 5):
        for bits in (32, 64):
            core("tryArithmetic", [71, code, -(1 << (bits-1)), -1, int(bits == 64)], [0, 71])
        core("tryArithmetic", [71, code, -5, 0, 1], [0, 71])
        core("tryArithmetic", [71, code, -(1 << 31), -1, 1], [1, 1 << 31 if code == 4 else 0])
    core("tryArithmetic", [71, 5, -5, 3, 1], [1, -2])
    core("tryArithmetic", [71, 2, 0, -(1 << 63), 1], [0, 71])

    # A copy into a fact never consumes a value row. The last live
    # value remains readable even when a fresh allocation would fail.
    core("reserveCopy", [32766, 33, 0], [32767, 32767])
    core("reserveCopy", [32767, 32767, 0], [0, 32767])
    core("reserveCopy", [32767, 32767, 32], [32, 32767])
    core("reserveCopy", [33, 33, 1], [1, 33])
    for source, slot in [(32, 0), (0, 1), (34, 1), (33, 33)]:
        core("reserveCopy", [33, source, slot], [0, 33])
    core("resetForm", [8888, 65535, -1024, 32767, 33], [0, 33, 0, 0, 0])
    core("startForm", [8888, 65535, -1024, 32767, 33, 32767], [0, 32767, 0, 0, 0, 32767])
    # The same singleton may arrive as a literal or as the last value of
    # a narrowed input. Neither may consume an independent coordinate.
    for x in (-(1 << 63), -(1 << 53), 0, 1 << 53, (1 << 63) - 1):
        opaque = int(abs(x) > 1 << 53)
        for end, mode in ((0, 2), (x, 1)):
            core("initInterval", [8, 9, -2, 1 - opaque, x, end, mode], [0, x, x, x, opaque])
    core("initInterval", [8, 9, -2, 0, -3, 7, 0], [0, -3, 7, -3, 1])
    core("initInterval", [8, 9, -2, 0, -3, 7, 1], [10, -3, 7, -3, 1])
    span = 1 << 53
    core("initInterval", [8, 9, -2, 0, -span, span, 1], [2*span, -span, span, -span, 1])
    core("initInterval", [8, 9, -2, 0, -span-1, span, 1], [0, -span-1, span, -span-1, 1])
    core("arbitrary", [15, 1, -2, 2*span], [0, 16, 0, 2*span])
    core("arbitrary", [16, 1, -2, 10], [0, 16, 1, 0])
    for opaque in (0, 1):
        core("arbitrary", [15, opaque, -2, 0], [0, 15, opaque, 0])
    core("initInterval", [0, 0, 0, 0, 1, 0, 1])  # Empty input.
    core("initInterval", [0, 0, 0, 0, 1, 1, 2])  # Unexpected second bound.
    core("recordOperands", [0, 0, 71, 33, 70, 33, 0, 65535], [71, 33, 70, 71, 65535])
    core("recordOperands", [0, 70, 71, 33, 70, 33, 0, 65535])  # Stale right operand.
    core("recordOperands", [0, 0, 71, 33, 71, 33, 0, 65535])  # Self reference.

    key = 2**34 - 1
    core("choiceSite", [131071, 131071], [key])
    core("recordChoice", [31, 31, 19, 0, 0, 0, 0, 0, key, 0, 7, 3],
         [32, 32, 31, 32, key, 0, 7, 3, 0])
    core("advance", [32, 32, 32, 6, key, 0, 7, 3], [1, 0, 32, 0, 7])
    core("recordChoice", [31, 32, 19, key, 0, 7, 3, 7, key, 0, 7, 3],
         [32, 32, 32, 19, key, 0, 7, 3, 7])
    core("advance", [32, 32, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0])
    # An incomplete prefix is a distinct failure. Even a terminal pivot cannot
    # turn it into success or discard the remaining replay state.
    core("advance", [31, 32, 12, 0, key, -1, 1, 0], [-1, 31, 32, 12, 0])
    core("advance", [0, 32, 0, -1, key, -1, -1, 2], [-1, 0, 32, 0, -1])
    core("advance", [31, 31, 32, 0, key, -1, 1, 0])  # Pivot past the live choices.
    for truth in (0, 1):
        core("nextOperand", [2, 1, 0, truth, 1, 0], [1 if truth else -1])
        core("nextOperand", [2, 1, 0, truth, 0, 1], [-1 if truth else 1])
        core("nextOperand", [3, 1, 1, truth, 0, 0], [1 if truth else 2])
    core("advance", [32, 32, 32, 7, key, 0, 7, 3])  # Exhausted alternative.
    for site, first, last, form in [(key-131072, 0, 7, 3), (key, 0, 6, 3),
                                     (key, 0, 1, 2), (key, 1, 7, 3)]:
        core("recordChoice", [31, 32, 19, key, 0, 7, 3, 0, site, first, last, form])


def check_candidate_sets():
    src = work / "sets.cl"
    full = f"{-(2**63)}..{2**63 - 1}"
    names = "abcdefgh"
    args = ", ".join(f"{name}: {full}" for name in names)
    leaves = [f"result == {x}" if i % 2 == 0 else f"{x} == result" for i, x in enumerate(names)]
    choices = " || ".join("(" + " || ".join(leaves[i:i+2]) + ")" for i in range(0, 8, 2))
    member = " || ".join(f"v == {x}" for x in names)
    program = f"""intent Choose<i64>({args}) -> {full} {{
    uses []; allows {choices};
}}
fn pick implements Choose {{ return [h] = h; }}
intent Probe<i64>({args}) -> 1..1 {{ uses [Choose]; ensures result == 1; }}
fn probe implements Probe {{
    let v [pick,a,b,c,d,e,f,g,h] = pick(a,b,c,d,e,f,g,h);
    return [v,a,b,c,d,e,f,g,h] = {member} ? 1 : 0;
}}"""
    src.write_text(program)
    assert invoke(clc, "check", src).count(b"(1 symbolic path)") == 2
    # The target is the second endpoint of the first equality. The
    # final peer is essential even when the two columns alternate.
    swapped = " || ".join(f"{x} == v" if i % 2 == 0 else f"v == {x}" for i, x in enumerate(names))
    src.write_text(program.replace(member, swapped))
    assert invoke(clc, "check", src).count(b"(1 symbolic path)") == 2
    src.write_text(program.replace(member, swapped.replace("v == h", "v == a")).replace("[v,a,b,c,d,e,f,g,h]", "[v,a,b,c,d,e,f,g]"))
    invoke(clc, "check", src, error="output-range probe")
    # A complete query leaves eight peers in the shared scratch space.
    # Reversing the first equality selects the other column. No suffix
    # left by the wide query can supply the missing final alternative.
    for width in range(2, 8):
        narrow = " || ".join(f"{x} == v" for x in names[:width])
        probe = program.replace(
            f"return [v,a,b,c,d,e,f,g,h] = {member} ? 1 : 0;",
            f"let covered [v,a,b,c,d,e,f,g,h] = {member} ? 1 : 0;\n"
            f"    return [covered,v,{','.join(names[:width])}] = covered == 1 && ({narrow}) ? 1 : 0;")
        src.write_text(probe)
        invoke(clc, "check", src, error="output-range probe")
    # Splitting the OR into a conjunction of disequalities exercises
    # ordinary replay, including the final candidate, independently of
    # the membership shortcut.
    opposite = " && ".join(f"v != {x}" for x in names)
    src.write_text(program.replace(member + " ? 1 : 0", opposite + " ? 0 : 1"))
    invoke(clc, "check", src)
    for invalid in (
        program.replace(",g,h] = v", ",g] = v").replace(" || v == h", ""),
        program.replace("fn pick", "unverified fn pick"),
        program.replace("h == result", "h == h"),
        program.replace(" || v == h", " || v == h && h == 0"),
    ):
        src.write_text(invalid)
        invoke(clc, "check", src, error="output-range probe")
    src.write_text(program.replace("v == a ||", "1 / 0 == a ||"))
    invoke(clc, "check", src, error="division-by-zero")

    # When one direct bound is missing, all the other candidates must
    # still be covered. An independent premise can supply that bound.
    example = (root / "examples/peaks.cl").read_text(encoding="utf-8")
    relay = example[:example.index("intent PeakFour")] + f"""
intent Relay<i64>(a: {full}, b: {full}, c: {full}) -> {full} {{
    uses [Peak]; requires a < b;
    ensures result >= b && result >= c && (result == a || result == b || result == c);
}}
fn relay implements Relay {{ return [peak,a,b,c] = peak(a,b,c); }}
"""
    src.write_text(relay)
    invoke(clc, "check", src, "--strict")
    src.write_text(relay.replace("a < b", "a > b"))
    invoke(clc, "check", src, "--strict", error="intent-uniqueness-unproved Relay")

    # Exhaust the table on one path. The extra call cannot take an
    # earlier group's alternatives, even with an identical signature.
    triple = f"""intent Pick<i64>(a: {full}, b: {full}, c: {full}) -> {full} {{
    uses []; allows result == a || result == b || result == c;
}}
fn pick implements Pick {{ return [c] = c; }}
intent Last<i64>(x: {full}, y: {full}, z: {full}, w: {full}) -> 0..0 {{
    uses [Pick]; ensures result == 0;
}}
proc last implements Last {{
"""
    for i in range(33):
        third = "w" if i == 32 else "z"
        triple += f"    [pick,x,y,{third}] var v{i} = pick(x,y,{third});\n"
        if i >= 31:
            src.write_text(triple + f"    [v{i},x,y,z] assert v{i} == x || v{i} == y || v{i} == z;\n"
                           "    [] return 0;\n}")
            invoke(clc, "check", src, error="assertion" if i == 32 else None)


def check_views():
    text = (root / "examples/views.cl").read_text(encoding="utf-8")
    src, graph = work / "views.cl", work / "views.json"
    # Eight parameters and 1024 input cells are separate limits. A local
    # array with 1024 cells has its own budget, including in graph input.
    limits = """intent Wide(left[511 @Slot]: 0..1, right[513]: 0..1, word: string,
            a: 0..1, b: 0..1, c: 0..1, d: 0..1, e: 0..1) -> string {
    uses [];
    ensures result == word;
}
proc wide implements Wide {
    [word] var text: string = word;
    [] var data[1024 @Slot]: 0..1 = 0;
    [text] return text;
}"""
    src.write_text(limits)
    packed = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(packed)
    assert invoke(clc, "graph", graph, "--strict") == packed
    report = json.loads(invoke(clc, "effects", graph))["functions"][0]
    assert report["inputCells"] == report["localCells"] == 1024
    for size, graph_error in [(0, "array-size"), (514, "array-size"), (9223372036854775807, "range")]:
        src.write_text(limits.replace("right[513]", f"right[{size}]"))
        invoke(clc, "check", src, "--strict", error="array-size")
        data = json.loads(packed)
        data["functions"][0]["inputs"][1][2][0] = size
        graph.write_text(json.dumps(data))
        invoke(clc, "check", graph, "--strict", error=graph_error)
    src.write_text(limits.replace("e: 0..1)", "e: 0..1, extra: 0..1)"))
    invoke(clc, "check", src, "--strict", error="arity")

    src.write_text(text)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    inputs = ["5", "8", "9", "42", "3"]
    assert int(invoke(clc, "run", graph, "relay", *inputs)) == 42
    assert int(invoke(clc, "run", src, "localPick", "2", "79")) == 79
    invoke(clc, "run", src, "relay", "101", *inputs[1:], error="argument-range")
    (work / "view.h").write_bytes(invoke(clc, "emit-header", src, "relay"))
    (work / "view.c").write_bytes(invoke(clc, "emit-module", src, "relay"))
    (work / "driver.c").write_text("""#include "view.h"
int main(void) {
    struct cl_arg_relay_0 arg = {{5,8,9,42}};
    struct cl_result_relay r = cl_api_relay(arg, 3);
    if (r.status || r.value != 42 || cl_api_relay(arg, 4).status != 1) return 1;
    arg.data[0] = -1;
    return cl_api_relay(arg, 3).status != 1;
}
""")
    (work / "cli.c").write_bytes(invoke(clc, "emit-c", src, "relay"))
    for name, files in [("views", ["view.c", "driver.c"]), ("cli", ["cli.c"])]:
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", *files, "/Fe" + name + ".exe")
        else:
            invoke(cc, "-std=c11", "-O2", *files, "-o", name + ".exe")
    invoke(work / "views.exe")
    # A translation unit using the four-element header cannot be linked
    # with the new five-element definition, even without whole-program LTO.
    src.write_text(text.replace("[4 @Slot]", "[5 @Slot]"))
    (work / "wide.c").write_bytes(invoke(clc, "emit-module", src, "relay"))
    if msvc in ("1", "TRUE", "ON"):
        stale = [cc, "/nologo", "/std:c11", "wide.c", "driver.c", "/Festale.exe"]
    else:
        stale = [cc, "-std=c11", "wide.c", "driver.c", "-o", "stale.exe"]
    result = subprocess.run(stale, cwd=work, capture_output=True, timeout=10)
    assert result.returncode and b"cl_entry_v1_2_4_0_relay" in result.stdout + result.stderr, result
    (work / "mix.c").write_text('#include "view.h"\n#include "wide.c"\n')
    flags = (["/nologo", "/std:c11", "/c"] if msvc in ("1", "TRUE", "ON") else ["-std=c11", "-c"])
    mixed = subprocess.run([cc, *flags, "mix.c"], cwd=work, capture_output=True, timeout=10)
    assert mixed.returncode and b"incompatible Codelang parameter layout" in mixed.stdout + mixed.stderr
    assert int(invoke(work / "cli.exe", *inputs)) == 42
    for invalid in [inputs[1:], ["101", *inputs[1:]]]:
        assert subprocess.run([work / "cli.exe", *invalid], timeout=5).returncode == 2
    for old, new, error in [
        ("[data,index]", "[index]", "missing-dependency"),
        ("[items,index,pick]", "[items,index]", "missing-dependency"),
        ("[cells] seal", "[cells] release", "released"),
        ("cells[4 @Slot]", "cells[5 @Slot]", "array-length"),
        ("cells[4 @Slot]", "cells[4 @Other]", "index-unit"),
        ("100 @Item = 0", "101 @Item = 0", "array-range"),
        ("[items,index,pick]", "[items] items[0] = 1; [items,index,pick]", "read-only"),
        ("[items,index,pick]", "[items] release items; [items,index,pick]", "resource"),
        ("[items,index,pick]", "[items] var a[items]: 0..1 = 0; [items,index,pick]", "array-length"),
        ("uses [];", "uses []; requires data[0] == 0;", "precondition"),
        ("index: 0..3 @Slot", "index: 0..4 @Slot", "index-range"),
        ("data[4 @Slot]", "data[1025 @Slot]", "array-size"),
    ]:
        src.write_text(text.replace(old, new))
        invoke(clc, "check", src, error=error)
    src.write_text(text + "unverified proc unsafe() uses [pick] { [pick] return pick(0,0); }")
    invoke(clc, "check", src, error="array-boundary")
    src.write_text("""intent Bad(a[2]: 0..1, b[2]: 0..1) -> 0..1 { uses []; ensures result == a[0]; }
fn bad implements Bad { return [b] = b[0]; }""")
    invoke(clc, "check", src, error="proof-required")
    dynamic = text + """
intent Pass(n: 0..4) -> 0..100 @Item { uses [Pick]; requires n == 4; ensures result == 0; }
proc pass implements Pass { [n] var a[n @Slot]: 0..100 @Item = 0; [pick,a] return pick(a,0); }
"""
    src.write_text(dynamic)
    invoke(clc, "check", src, "--strict")
    src.write_text(dynamic.replace("requires n == 4;", ""))
    invoke(clc, "check", src, error="array-length")


def check_entry_arguments():
    # Eight parameters consume twelve arguments. Give each position
    # its own hexadecimal digit so even a permutation changes the result.
    src, exe = work / "packed.cl", work / "packed.exe"
    packed = "0"
    for digit in "a[0] a[1] b c[0] c[1] c[2] d e f g[0] h[0] h[1]".split():
        packed = f"({packed}*16+{digit})"
    src.write_text(f"""intent Pack<i64>(a[2]:0..15, b:0..15, c[3]:0..15, d:0..15,
    e:0..15, f:0..15, g[1]:0..15, h[2]:0..15) -> 0..{2**48-1} {{
    uses []; ensures result == {packed};
}}
fn pack implements Pack {{ return [a,b,c,d,e,f,g,h] = {packed}; }}
""")
    (work / "packed.c").write_bytes(invoke(clc, "emit-c", src, "pack", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "packed.c", "/Fepacked.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "packed.c", "-o", "packed.exe")
    args = list(map(str, range(1, 13)))
    for command, flags in [([clc, "run", src, "pack"], ["--strict"]), ([exe], [])]:
        assert int(invoke(*command, *args, *flags)) == 0x123456789ABC
        for invalid in (args[:-1], args + ["13"]):
            p = subprocess.run([*command, *invalid, *flags], cwd=work, capture_output=True, timeout=10)
            assert p.returncode == 2 and not p.stdout, p


def check_slices():
    src, graph = work / "slices.cl", work / "slices.json"
    # The two views overlap in exactly one cell. The second offset is
    # relative to the original array, even if the first view is nonzero.
    read = """intent Cross(x[2 @Slot]: 0..9 @Item, y[2 @Slot]: 0..9 @Item) -> 0..18 @Item {
    uses []; requires x[1] == y[0]; ensures result == x[0] + y[1];
}
fn cross implements Cross { return [x,y] = x[0] + y[1]; }
"""
    pair = """intent Pair(a[5 @Slot]: 0..9 @Item, i: 0..2 @Slot) -> 0..18 @Item {
    uses [Cross]; ensures result == a[i] + a[i+2];
}
fn pair implements Pair { return [cross,a,i] = cross(a[i,2],a[i+1,2]); }
"""
    dynamic = """intent Tail(n: 0..5 @Slot, i: 0..2 @Slot) -> 0..18 @Item {
    uses [Cross]; requires i+3 <= n; ensures result == 0;
}
proc tail implements Tail {
    [n] var t[n @Slot]: 0..9 @Item = 0;
    [t] seal t;
    [cross,t,i] return cross(t[i,2],t[i+1,2]);
}
"""
    # For a[0] == 0, the first write changes the element that selected
    # the slice. Its base and the second write's index must stay frozen.
    shift = """intent Shift(v[3]: 0..2) -> 0..2 {
    uses []; requires v[0] < 2;
    updates v[0] = 2; updates v[v[0]+1] = v[0]; ensures result == v[v[0]+1];
}
proc shift implements Shift {
    [v] var old = v[0]; [v,old] var r = v[old+1];
    [v] v[0] = 2; [v,old] v[old+1] = old; [r] return r;
}
"""
    window = """intent Window(a[5]: 0..2) -> 0..2 {
    uses [Shift]; requires a[a[0]] < 2;
    updates a[a[0]] = 2; updates a[a[0]+a[a[0]]+1] = a[a[0]];
    ensures result == a[a[0]+a[a[0]]+1];
}
proc window implements Window {
    [a] var start = a[0]; [a,start] var old = a[start];
    [a,shift] var r = shift(a[a[0],3]);
    [a,start,old] assert a[start] == 2 && a[start+old+1] == old;
    [r] return r;
}
"""
    relay = """intent Relay(b[6]: 0..2, i: 0..1) -> 0..2 {
    uses [Window]; requires b[i+b[i]] < 2;
    updates b[i+b[i]] = 2; updates b[i+b[i]+b[i+b[i]]+1] = b[i+b[i]];
    ensures result == b[i+b[i]+b[i+b[i]]+1];
}
proc relay implements Relay { [window,b,i] return window(b[i,5]); }
"""
    src.write_text(read + pair + dynamic + shift + window + relay)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    doc = json.loads(graph.read_bytes())
    expr = next(f for f in doc["functions"] if f["fn"] == "pair")["nodes"][-1]["expr"]
    assert expr == ["call", "cross", ["slice", "a", "i", 2], ["slice", "a", ["+", "i", 1], 2]]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    assert int(invoke(clc, "run", graph, "pair", "1", "3", "4", "6", "9", "2", "--strict")) == 13
    assert int(invoke(clc, "run", src, "tail", "4", "1", "--strict")) == 0
    context = json.loads(invoke(clc, "context", src, "relay", "--locals"))
    ids = {b["name"]: b["id"] for b in context["bindings"]}
    call, = (s for s in context["sites"] if s["calls"] == ["window"])
    assert set(call["reads"]) == {ids["b"], ids["i"]}
    assert set(call["writes"]) == {ids["b"], ids["result"]}
    (work / "slices.c").write_bytes(invoke(clc, "emit-c", graph, "relay", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "slices.c", "/Feslices.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "slices.c", "-o", "slices.exe")
    for args, expected in [("1 0 2 1 1 2 1", b"2 1 2 0 1 1 2"),
                           ("2 2 1 1 1 2 1", b"2 2 2 1 2 1 1"),
                           ("2 1 0 1 1 2 0", b"1 2 1 2 0 1 2")]:
        assert invoke(clc, "run", src, "relay", *args.split(), "--strict").splitlines() == [expected]
        assert invoke(work / "slices.exe", *args.split()).splitlines() == [expected]

    for length in (0, -1, "i", ["+", 1, 1]):
        expr[2][3] = length
        graph.write_text(json.dumps(doc))
        invoke(clc, "check", graph, "--strict", error="slice-length")
    for old, new, error in [
        ("[cross,a,i]", "[cross,a]", "missing-dependency"),
        ("[cross,a,i]", "[cross,i]", "missing-dependency"),
        ("a[i,2]", "a[i,1]", "array-length"),
        ("a[i,2]", "a[i,0]", "slice-length"),
        ("a[i,2]", "a[i,1+1]", "slice-length"),
        ("a[i,2]", "a[i-1,2]", "slice-range"),
        ("a[i+1,2]", "a[i+2,2]", "slice-range"),
        ("a[i+1,2]", "a[i,2]", "precondition"),
        ("a[i,2]", "a[a[0],2]", "unit-mismatch"),
        ("a[5 @Slot]", "a[5 @Other]", "index-unit"),
        ("a[5 @Slot]: 0..9", "a[5 @Slot]: 0..10", "array-range"),
        ("a[i] +", "a[i,2] +", "slice-context"),
    ]:
        src.write_text(read + pair.replace(old, new))
        invoke(clc, "check", src, "--strict", error=error)

    # A writable view and a read-only sibling may touch at the boundary.
    local = """intent Local() -> 0..2 { uses [Shift]; ensures result == 0; }
proc local implements Local {
    [] var a[6]: 0..2 = 0;
    [shift,a] return shift(a[0,3]);
}
"""
    extra = shift.replace("Shift(v[3]", "Shift(other[3]: 0..2, v[3]")
    src.write_text(extra + local.replace("a[0,3]", "a[3,3],a[0,3]"))
    invoke(clc, "check", src, "--strict")
    for text, error in [
        (read + dynamic.replace("i+3 <= n", "i+2 <= n"), "slice-range"),
        (read + dynamic.replace("seal t", "release t"), "released"),
        (shift + local.replace("[shift,a]", "[a] seal a; [shift,a]"), "read-only"),
        (extra + local.replace("a[0,3]", "a[2,3],a[0,3]"), "update-alias"),
        (shift + window.replace("requires a[a[0]] < 2;", ""), "precondition"),
        (shift + window.replace("updates a[a[0]] = 2", "updates a[a[0]] = 1"), "update-value"),
        (shift + window.replace("requires a", "requires a[0] > 0 && a")
         .replace("updates a[a[0]] = 2", "updates a[0] = 2"), "update-index"),
        (shift + window.replace("ensures result == a[a[0]+a[a[0]]+1]", "ensures result == a[a[0]]"),
         "proof-required"),
    ]:
        src.write_text(text)
        invoke(clc, "check", src, "--strict", error=error)

    # A repeated non-affine start still denotes the same operand. The
    # following whole-array call must not inherit the earlier offset.
    wrapped = """intent Second(p[2]: 0..9) -> 0..9 { uses []; ensures result == p[1]; }
fn second implements Second { return [p] = p[1]; }
intent Wrap(a[5]: 0..9, i: 0..7, b[2]: 0..9) -> 0..18 {
    uses [Second]; ensures result == a[i%4+1] + b[1];
}
fn wrap implements Wrap { return [second,a,i,b] = second(a[i%4,2]) + second(b); }
"""
    src.write_text(wrapped)
    invoke(clc, "check", src, "--strict")
    src.write_text(wrapped.replace("a[i%4+1]", "a[i%4]"))
    invoke(clc, "check", src, "--strict", error="proof-required")

    # The view translates its relative j+1 by the opaque start i%2.
    # Rebuilding j+1 preserves its coefficients. k+1 has the same range
    # and origin but depends on a different argument.
    shifted = """intent Put<i64>(view[3]: 0..9, j: 0..1) -> 0..9 {
    uses []; updates view[j+1] = 9; ensures result == view[j+1];
}
proc put implements Put {
    [view,j] var old = view[j+1];
    [view,j] view[j+1] = 9;
    [old] return old;
}
intent Relay(data[4]: 0..9, i: 0..9, j: 0..1, k: 0..1) -> 0..9 {
    uses [Put]; updates data[i%2+(j+1)] = 9; ensures result == data[i%2+(j+1)];
}
proc relay implements Relay { [data,i,j,put] return put(data[i%2,3],j); }
"""
    src.write_text(shifted)
    assert invoke(clc, "run", src, "relay", "1", "2", "3", "4", "3", "1", "0", "--strict").split() == [
        b"4", b"1", b"2", b"3", b"9"]
    src.write_text(shifted.replace("result == data[i%2+(j+1)]", "result == data[i%2+(k+1)]"))
    invoke(clc, "check", src, "--strict", error="proof-required")
    src.write_text(shifted.replace("updates data[i%2+(j+1)]", "updates data[i%2+(k+1)]"))
    invoke(clc, "check", src, "--strict", error="update-index")


def check_window_proofs():
    src = work / "windows.cl"
    graph = work / "windows.json"
    source = (root / "examples/windows.cl").read_text(encoding="utf-8")
    # The square can exceed physical capacity. The branch proves that
    # both the store and the two-cell slice fit the actual length.
    src.write_text(source)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    (work / "windows.c").write_bytes(invoke(clc, "emit-c", graph, "pick", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "windows.c", "/Fewindows.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "windows.c", "-o", "windows.exe")
    for n, x in [(0, 0), (1, 0), (2, 0), (5, 2), (6, 2), (8, 2), (8, 7)]:
        args = str(n), str(x), "9"
        expected = 9 if x*x + 2 <= n else 0
        assert int(invoke(clc, "run", graph, "pick", *args, "--strict")) == expected
        assert int(invoke(work / "windows.exe", *args)) == expected

    for guard in ("i+1 < n", "n >= 2+i", "n-i >= 2"):
        src.write_text(source.replace("i+2 <= n", guard).replace("x*x+2 <= n", guard.replace("i", "x*x")))
        invoke(clc, "check", src, "--strict")
    for old, new in [("data[i+1]", "data[1+i]"), ("i+2 <= n", "i <= n-2")]:
        src.write_text(source.replace(old, new))
        invoke(clc, "check", src, "--strict")

    # Isolate each access from unrelated value or alias obligations.
    template = """intent Cell<i64>(n: 0..8, x: 0..7, k: 0..2) -> 0..9 {
    uses []; ensures result == 0;
}
proc cell implements Cell {
    [n] var data[n]: 0..9 = 0;
    [x] var i = x/2;
    [i,n] if (i+2 <= n) { BODY }
    [] return 0;
}
"""
    helper = source[:source.index("intent Pick")]
    for body, bad in [("[data,i] return data[i+1];", "index-range"),
                      ("[data,i] data[i+1] = 0;", "index-range"),
                      ("[data] seal data; [last,data,i] return last(data[i,2]);", "slice-range")]:
        program = template.replace("BODY", body)
        if bad == "slice-range":
            program = helper + program.replace("uses []", "uses [Last]")
        src.write_text(program)
        invoke(clc, "check", src, "--strict")
        for guard in ("i+1 <= n", "n-i >= 1", "i <= n-1", "i+2 >= n", "i+2 != n", "i+2 <= n || n == 0"):
            src.write_text(program.replace("i+2 <= n", guard))
            invoke(clc, "emit-c", src, "cell", "--strict", error=bad)
        for offset in ("i-1", "i+2", "i+k"):
            changed = body.replace("data[i+1]", "data[" + offset + "]").replace("data[i,2]", "data[" + offset + ",2]")
            if "k" in offset:
                changed = changed.replace("data,i]", "data,i,k]")
            src.write_text(program.replace(body, changed))
            invoke(clc, "emit-c", src, "cell", "--strict", error=bad)


def check_disjoint_slices():
    src, graph = work / "disjoint.cl", work / "disjoint.json"
    # The two views have different widths and either may come first.
    # The single owner in swapAt must receive both writes from trade.
    trade = """intent Trade(x[2]: 0..9, y[3]: 0..9) -> 0..9 {
    uses []; updates x[0] = y[2]; updates y[2] = x[0]; ensures result == y[2];
}
proc trade implements Trade {
    [x] var old = x[0]; [x,y] x[0] = y[2]; [y,old] y[2] = old; [x] return x[0];
}
"""
    swap = """intent SwapAt(a[8]: 0..9, i: 0..6, j: 0..5) -> 0..9 {
    uses [Trade]; requires i+2 <= j || j+3 <= i;
    updates a[i] = a[j+2]; updates a[j+2] = a[i]; ensures result == a[j+2];
}
proc swapAt implements SwapAt {
    [a,i] var old = a[i];
    [trade,a,i,j] var r = trade(a[i,2],a[j,3]);
    [a,i,j,old,r] assert a[i] == r && a[j+2] == old;
    [r] return r;
}
"""
    relay = """intent Relay(b[9]: 0..9, i: 0..6, j: 0..5) -> 0..9 {
    uses [SwapAt]; requires i+2 <= j || j+3 <= i;
    updates b[j+3] = b[i+1]; updates b[i+1] = b[j+3]; ensures result == b[j+3];
}
proc relay implements Relay { [swapAt,b,i,j] return swapAt(b[1,8],i,j); }
"""
    # The first write changes a[0], used to locate the second view, to 9.
    # All arguments and all update addresses must use the earlier value.
    local = """intent Local(k: 0..1) -> 0..1 { uses [Trade]; ensures result == k; }
proc local implements Local {
    [] var a[6]: 0..9 = 0;
    [a,k] a[0] = k; [a,k] a[k+4] = 9;
    [a,trade] var r = trade(a[0,2],a[a[0]+2,3]);
    [a,r] assert r == 9 && a[0] == 9;
    [a,k] return a[k+4];
}
"""
    src.write_text(trade + swap + relay + local)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for k in ("0", "1"):
        assert int(invoke(clc, "run", graph, "local", k, "--strict")) == int(k)
    (work / "disjoint.c").write_bytes(invoke(clc, "emit-c", graph, "relay", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "disjoint.c", "/Fedisjoint.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "disjoint.c", "-o", "disjoint.exe")
    for i, j in [(1, 3), (6, 3), (0, 5)]:
        cells = list(range(9))
        args = list(map(str, [*cells, i, j]))
        left, right = i + 1, j + 3
        cells[left], cells[right] = cells[right], cells[left]
        expected = " ".join(map(str, [cells[left], *cells])).encode()
        assert invoke(clc, "run", src, "relay", *args, "--strict").splitlines() == [expected]
        assert invoke(work / "disjoint.exe", *args).splitlines() == [expected]

    # The first mutation overlaps only on an element neither side writes.
    # The proof must cover the entire borrowed interval.
    for old, new, error in [
        ("i+2 <= j", "i+1 <= j", "update-alias"),
        ("j+3 <= i", "j+2 <= i", "update-alias"),
        ("i+2 <= j || j+3 <= i", "i != j", "update-alias"),
        ("0..6", "0..7", "slice-range"),
        ("updates a[j+2] = a[i];", "", "update-multiple"),
        ("ensures", "updates a[i+1] = 0; ensures", "update-required"),
        ("updates a[i] =", "updates a[i+1] =", "update-index"),
        ("a[i] = a[j+2]", "a[i] = a[j]", "update-value"),
        ("result == a[j+2]", "result == a[i]", "proof-required"),
    ]:
        src.write_text(trade + swap.replace(old, new))
        invoke(clc, "check", src, "--strict", error=error)

    # Reuse one call frame for two slices, then for a slice and a
    # whole dynamic local. Neither the prior owner nor offset may leak.
    mixed = """intent Mixed(n: 1..3) -> 0..9 {
    uses [Trade]; requires n == 3; ensures result == 7;
}
proc mixed implements Mixed {
    [] var a[6]: 0..9 = 0;
    [n] var b[n]: 0..9 = 0;
    [a] a[1] = 4;
    [a] a[5] = 2;
    [trade,a] var first = trade(a[1,2],a[3,3]);
    [first,a] assert first == 2 && a[5] == 4;
    [b] b[2] = 7;
    [trade,a,b] var second = trade(a[3,2],b);
    [second,a,b] assert second == 7 && b[2] == 0 && a[3] == 7;
    [a] return a[3];
}
"""
    src.write_text(trade + mixed)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert invoke(clc, "run", graph, "mixed", "3", "--strict").strip() == b"7"
    src.write_text(trade + mixed.replace("n == 3", "n >= 2").replace("[b] b[2] = 7", "[b,n] b[n-1] = 7"))
    invoke(clc, "check", src, "--strict", error="array-length b")
    src.write_text(trade + mixed.replace("[trade,a,b]", "[trade,a]").replace("a[3,2],b", "a[3,2],a[2,3]"))
    invoke(clc, "check", src, "--strict", error="update-alias y")

    # Each path owes two writes to a and one to b. On just one path,
    # both writes to a come from a single call through disjoint slices.
    split = """intent Split(a[5]: 0..9, k: 0..1, b[2]: 0..9) -> 0..9 {
    uses [Trade];
    updates a[4] = a[0]; updates b[0] = a[4]; updates a[0] = a[4];
    ensures result == a[4];
}
proc split implements Split {
    [a] var old = a[4];
    [k] if (k == 1) {
        [b,old] b[0] = old;
        [trade,a] return trade(a[0,2],a[2,3]);
    }
    [a] a[4] = a[0]; [a,old] a[0] = old;
    [b,old] b[0] = old;
    [old] return old;
}
"""
    src.write_text(trade + split)
    for k in ("0", "1"):
        out = invoke(clc, "run", src, "split", "1", "2", "3", "4", "5", k, "6", "7", "--strict")
        assert out.splitlines() == [b"5 5 2 3 4 1 5 7"]
    store = "[b,old] b[0] = old;"
    for replacement, error in [
        ("", "update-required b"),
        (store + " [b,old] b[1] = old;", "update-multiple b"),
        ("[a,old] a[1] = old;", "update-multiple a"),  # Still three writes in total.
    ]:
        src.write_text(trade + split.replace(store, replacement, 1))
        invoke(clc, "check", src, "--strict", error=error)

    # Two writers at the ends of one signature. A missing earlier
    # parameter wins even when its update is the last clause.
    ends = """intent Ends(a[1]: 0..9, b: 0..9, c: 0..9, d: 0..9,
            e: 0..9, f: 0..9, g: 0..9, h[1]: 0..9) -> 0..9 {
    uses []; updates h[0] = a[0]; updates a[0] = h[0]; ensures result == a[0];
}
proc ends implements Ends {
    [a] var old = a[0];
    [a,h] a[0] = h[0];
    [h,old] h[0] = old;
    [old] return old;
}
"""
    src.write_text(ends)
    assert invoke(clc, "run", src, "ends", *map(str, range(1, 9)), "--strict").strip() == b"1 8 1"
    missing = ends.replace("[h,old] h[0] = old;", "")
    src.write_text(missing)
    invoke(clc, "check", src, "--strict", error=":1: update-required h")
    src.write_text(missing.replace("[a,h] a[0] = h[0];", ""))
    invoke(clc, "check", src, "--strict", error=":1: update-required a")

    # For two single cells, distinct values at entry prove the addresses
    # differ even without an ordering fact about the indices.
    singles = trade.replace("x[2]", "x[1]").replace("y[3]", "y[1]").replace("y[2]", "y[0]")
    cells = (swap.replace("i+2 <= j || j+3 <= i", "a[i] != a[j]").replace("j+2", "j")
             .replace("a[i,2],a[j,3]", "a[i,1],a[j,1]"))
    src.write_text(singles + cells)
    invoke(clc, "check", src, "--strict")
    src.write_text(singles + cells.replace("a[i] != a[j]", "a[i] == a[j]"))
    invoke(clc, "check", src, "--strict", error="update-alias")

    # Reuse both premises when reading back the writes and matching them
    # to the caller's contract. Neither fact alone separates the windows.
    bridge = swap.replace("a[8]: 0..9, i: 0..6, j: 0..5", "a[24]: 0..9, i: 0..20, k: 0..22, j: 0..21")
    for guard, weak in [("i+2 <= k && k <= j", "i+1 <= k && k <= j"),
                        ("j+3 <= k && k <= i", "j+2 <= k && k <= i")]:
        program = trade + bridge.replace("i+2 <= j || j+3 <= i", guard)
        src.write_text(program)
        invoke(clc, "check", src, "--strict")
        src.write_text(program.replace(guard, weak))
        invoke(clc, "check", src, "--strict", error="update-alias")
        src.write_text(program.replace("a[i] == r && a[j+2] == old", "a[i] == old && a[j+2] == r"))
        invoke(clc, "check", src, "--strict", error="assertion")

    # The two readers can coincide. Moving just the last reader one cell
    # left conflicts only with the second writer and must be diagnosed.
    extra = trade.replace("y[3]: 0..9)", "tag: 0..1, y[3]: 0..9, p[2]: 0..9, q[2]: 0..9)")
    shared = """intent Shared() -> 0..9 { uses [Trade]; ensures result == 0; }
proc shared implements Shared {
    [] var a[7]: 0..9 = 0;
    [trade,a] return trade(a[0,2],0,a[2,3],a[5,2],a[5,2]);
}
"""
    src.write_text(extra + shared)
    invoke(clc, "check", src, "--strict")
    src.write_text(extra + shared.replace("a[5,2]);", "a[4,2]);"))
    invoke(clc, "check", src, "--strict", error="update-alias")
    src.write_text(trade + shared.replace("a[7]", "a[3]").replace("0,a[2,3],a[5,2],a[5,2]", "a"))
    invoke(clc, "check", src, "--strict", error="update-alias")


def check_sample_cell():
    def run(name, *args):
        return list(map(int, invoke(clc, "run", root / "compiler/core.cl", name, *map(str, args), "--strict").split()))

    # The first matching slot can be outside the active prefix.
    assert run("firstSample", *([-8] * 15 + [65535]), 65535) == [15]
    assert run("firstSample", 13, *([-1] * 14), 13, 13) == [0]
    assert run("sampleAxis", 15, 15) == [16]
    assert run("sampleAxis", 15, 16) == [15]
    assert run("sampleAddress", 1023, 1, 0) == [1023]
    assert run("sampleAddress", 1023, 2, 0) == [-1]
    assert run("sampleAddress", 0, 1024, (1 << 63) - 1) == [-1]
    assert run("sampleAddress", 65535, 0, -(1 << 63)) == [-2]
    samples = [-100] * 15 + [42]
    assert run("sampleCell", 0, 23, *samples, 15, 0, 42, 65535, 7) == [1, 65535, 42]
    assert run("sampleCell", 0, 23, *samples, 15, 0, 41, 65535, 7) == [0, 65535, 23]
    assert run("sampleCell", 7, 23, *samples, 15, 0, 41, 65535, 8) == [1, 7, 8]
    assert run("sampleCell", 0, 23, *samples, 16, 3, 41, 65535, 7) == [1, 65535, 3]


def check_array_preconditions():
    src = work / "array_pre.cl"
    read = """intent Positive(a[2 @Slot]: 0..9 @Item, i: 0..2 @Slot) -> 1..9 @Item {
    uses []; requires i < 2 && a[i] > 0; ensures result == a[i];
}
fn positive implements Positive { return [a,i] = a[i]; }
"""
    # Each callee checks the state at its own entry. The second call to
    # consume must not reuse the premise that justified the first one.
    consume = """intent Consume(b[2 @Slot]: 0..9 @Item, k: 0..1 @Slot) -> 1..9 @Item {
    uses [Positive]; requires b[k] > 0; updates b[k] = 0; ensures result == b[k];
}
proc consume implements Consume {
    [positive,b,k] var old: 1..9 @Item = positive(b,k);
    [b,k] b[k] = 0;
    [old] return old;
}
intent Local(k: 0..1 @Slot) -> 1..9 @Item { uses [Consume]; ensures result == 7; }
proc local implements Local {
    [] var buf[2 @Slot]: 0..9 @Item = 0;
    [buf,k] buf[k] = 7;
    [consume,buf,k] var saved: 1..9 @Item = consume(buf,k);
    [buf,k] assert buf[k] == 0;
    [saved] return saved;
}
"""
    src.write_text(read + consume)
    assert int(invoke(clc, "run", src, "local", "1", "--strict")) == 7
    invoke(clc, "run", src, "positive", "3", "4", "2", "--strict", error="precondition")
    src.write_text(read.replace("i < 2 &&", "i == 2 ||").replace("= a[i];", "= (i == 2 ? 1 : a[i]);"))
    assert int(invoke(clc, "run", src, "positive", "0", "0", "2", "--strict")) == 1
    for program, error in [
        (read.replace("i < 2 && a[i] > 0", "a[i] > 0 && i < 2"), "index-range"),
        (read.replace("a[i] > 0", "a[i] > i"), "unit-mismatch"),
        (read.replace("a[i] > 0", "a[a[0]] > 0"), "unit-mismatch"),
        (read + consume.replace("[buf,k] buf[k] = 7;", ""), "precondition"),
        (read + consume.replace("[old] return old;", "[positive,b,k] return positive(b,k);"), "precondition"),
        (read + consume.replace("[saved] return saved;", "[consume,buf,k] return consume(buf,k);"), "precondition"),
    ]:
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)

    # All 16 axes must have concrete values in a single input. Separately
    # satisfiable reads are insufficient if their indices later coincide.
    def entry(args, predicate, width=""):
        src.write_text(f"""intent Entry{width}({args}) -> 0..0 {{ uses []; requires {predicate}; ensures result == 0; }}
fn entry implements Entry {{ return [] = 0; }}""")

    full = "a[15]: 0..1, k: 0..1"
    total = "k+" + "+".join(f"a[{i}]" for i in range(15))
    entry(full, total + " == 16")
    invoke(clc, "check", src, "--strict")
    pair = "a[2]: 0..1, i: 0..1, j: 0..1"
    # The first concrete trial aliases i and j, so it reaches the RHS
    # before the symbolic pass. Diagnose the contract, even on overflow.
    for expr, code in [
        ("1/0", "division-by-zero"), ("a[2]", "index-range"),
        ("a[9223372036854775807]", "index-range"), ("-9223372036854775808%-1", "overflow"),
        ("9223372036854775807+1", "overflow"), ("-9223372036854775808-1", "overflow"),
        ("9223372036854775807*2", "overflow"), ("-(-9223372036854775808)", "overflow"),
    ]:
        entry(pair, f"a[i] != a[j] || {expr} == 1", "<i64>")
        r = subprocess.run([clc, "diagnose", src, "--strict"], capture_output=True, timeout=10)
        assert r.returncode == 1 and r.stdout, r
        error = json.loads(r.stdout)
        assert error["code"] == code and error["location"]["line"] == 1, error

    for args, predicate in [
        (pair, "a[i] == 0 && a[j] == 1 && i != j"),
        (pair, "a[i] == 0 && a[j] == 1"),
        (pair, "a[i] != a[j]"),
        (pair + ", k: 0..1", "i == j && a[i] != a[k]"),
        ("a[2]: 0..1", "a[a[0]] == 1"),
        ("a[3]: 0..2, i: 0..2, j: 0..2, k: 0..2", "a[i] == 0 && a[j] == 1 && a[k] == 2"),
    ]:
        entry(args, predicate)
        invoke(clc, "check", src, "--strict")
    for args, predicate in [
        (full, f"2*({total}) == 31"),
        ("a[2]: 0..1", "a[0] == 0 && a[0] == 1"),
        ("a[2]: 0..1", "a[a[0]] == 1 && a[0] == 0"),
        (pair, "a[i] == 0 && a[j] == 1 && i == j"),
    ]:
        entry(args, predicate)
        r = subprocess.run([clc, "diagnose", src, "--strict"], capture_output=True, timeout=10)
        assert r.returncode == 1 and json.loads(r.stdout)["code"] in {"empty-domain", "domain-unproved"}, r

    # The converse follows only for reads from the same array version.
    distinct = """intent Apart(a[2]: 0..9, i: 0..1, j: 0..1) -> 0..1 {
    uses []; requires a[i] != a[j]; ensures result == 0;
}
fn apart implements Apart { return [i,j] = (j == i ? 1 : 0); }
"""
    for comparison in ["!=", "<", ">"]:
        src.write_text(distinct.replace("!=", comparison))
        invoke(clc, "check", src, "--strict")
    for comparison in ["==", "<=", ">="]:
        src.write_text(distinct.replace("!=", comparison))
        invoke(clc, "check", src, "--strict", error="proof-required")
    src.write_text(distinct.replace("a[2]: 0..9,", "a[2]: 0..9, b[2]: 0..9,").replace("a[j]", "b[j]"))
    invoke(clc, "check", src, "--strict", error="proof-required")
    # Updating may make a previously read value differ at the very same
    # address. The disjointness cannot be assumed across the update.
    src.write_text("""intent Versions(a[2]: 0..9, i: 0..1, j: 0..1) -> 0..0 {
    uses []; updates a[i] = 9; ensures result == 0;
}
proc versions implements Versions {
    [a,i] var before = a[i];
    [a,i] a[i] = 9;
    [a,j,before] if (a[j] != before) { [i,j] assert i != j; }
    [] return 0;
}""")
    invoke(clc, "check", src, "--strict", error="assertion")

    src.write_text((root / "examples/inventory.cl").read_text(encoding="utf-8"))
    assert invoke(clc, "run", src, "take", "0", "1", "12", "6", "2", "5", "--strict").split() == [
        b"7", b"0", b"1", b"7", b"6"]
    assert int(invoke(clc, "run", src, "twoOrders", "12", "5", "7", "--strict")) == 0
    invoke(clc, "run", src, "take", "0", "1", "12", "6", "2", "13", "--strict", error="precondition")
    invoke(clc, "run", src, "take", "0", "1", "12", "6", "4", "1", "--strict", error="precondition")
    src.write_text(src.read_text().replace("initial >= first + second", "initial >= first"))
    invoke(clc, "check", src, "--strict", error="assertion")


def check_loop_updates():
    src, graph = work / "rotate.cl", work / "rotate.json"
    rotate = (root / "examples/rotate.cl").read_text()
    src.write_text(rotate)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    roundtrip = work / "rotated.cl"
    roundtrip.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert json.loads(invoke(clc, "graph", roundtrip, "--strict")) == json.loads(graph.read_bytes())
    (work / "rotate.c").write_bytes(invoke(clc, "emit-c", graph, "rotate", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "rotate.c", "/Ferotate.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "rotate.c", "-o", "rotate.exe")
    for cells in [(11, 22, 33, 44), (-(1 << 63), 0, -10, (1 << 63) - 1)]:
        args = list(map(str, cells))
        expected = [cells[-1], cells[-1], *cells[:-1]]
        for command in [(clc, "run", src, "rotate"), (clc, "run", graph, "rotate"), (work / "rotate.exe",)]:
            assert list(map(int, invoke(*command, *args).split())) == expected

    # The same number of writes in the wrong order destroys the entry values.
    wrong = rotate.replace("data[i] = data[i-1]", "data[4-i] = data[3-i]")
    for program, error in [
        (wrong, "update-value"),
        (rotate.replace("i > 0", "i > 1"), "update-required"),
        (rotate.replace("data[i] = data[i-1]", "data[3] = data[i-1]"), "update-index"),
        (rotate.replace("i >= 0", "i > 0"), "loop-invariant"),
        (rotate.replace("decreases [i] i;", "decreases [i] 3-i;"), "loop-decreases"),
        (rotate.replace("i = i-1;", "i = i == 1 ? i : i-1;"), "loop-decreases"),
        (rotate.replace("data[i-1]", "data[i-2]"), "index-range"),
    ]:
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)
        invoke(clc, "emit-c", src, "rotate", error=error)
    bad = json.loads(graph.read_bytes())
    bad["functions"][0]["body"][2][4][0][3][2] = "i"
    graph.write_text(json.dumps(bad))
    invoke(clc, "check", graph, "--strict", error="update-value")

    # Each dynamic store (including a forwarded one) needs a fresh row,
    # even when both nested loops visit a single syntactic assignment.
    nested = """intent Put(x[1]: 0..4, value: 0..4) -> 0..4 {
    uses []; updates x[0] = value; ensures result == x[0];
}
proc putOne implements Put {
    [x] var old = x[0];
    [x,value] x[0] = value;
    [old] return old;
}
intent Fill(a[4]: 0..4) -> 0..4 {
    uses [Put];
    updates a[0] = 1; updates a[1] = 2; updates a[2] = 3; updates a[3] = 4;
    ensures result == a[3];
}
proc fill implements Fill {
    [a] var last = a[3];
    [] var k: 0..2 = 0;
    [k] while (k < 2) invariant [k] k <= 2; decreases [k] 2-k; {
        [] var j: 0..2 = 0;
        [j] while (j < 2) invariant [j] j <= 2; decreases [j] 2-j; {
            [k,j] var i: 0..3 = k*2+j;
            [a,i,putOne] var prior = putOne(a[i,1],i+1);
            [i] if (i == 3) { [prior,last] assert prior == last; }
            [a,i] assert a[i] == i+1;
            [j] j = j+1;
        }
        [k] k = k+1;
    }
    [last] return last;
}
"""
    src.write_text(nested)
    assert invoke(clc, "run", src, "fill", "2", "4", "1", "3", "--strict").split() == b"3 1 2 3 4".split()
    src.write_text(nested.replace("a[i,1]", "a[0,1]"))
    invoke(clc, "check", src, "--strict", error="assertion")

    # An inner induction may be visited twice by an exact outer loop.
    # The dynamic subscript masks the whole local array. Reusing the
    # inner statement number as its version would equate different reads.
    mixed = """intent Mixed(data[2]: 0..1, n: 0..1000000000) -> 0..1 {
    uses []; updates data[0] = 0; updates data[1] = 1; ensures result == 1;
}
proc mixed implements Mixed {
    [] var tmp[2]: 0..1 = 0;
    [] var saved: 0..1 = 0;
    [] var i: 0..2 = 0;
    [i] while (i < 2) invariant [i] i <= 2; decreases [i] 2-i; {
        [] var j: 0..1000000000 = 0;
        [j,n] while (j < n) invariant [j,n] j <= n; decreases [j,n] n-j; {
            [tmp,i,j] tmp[j%2] = i;
            [j] j = j+1;
        }
        [i] if (i == 1) { [saved,tmp] assert saved <= 1 && tmp[0] <= 1; }
        [tmp] saved = tmp[0];
        [data,i] data[i] = i;
        [i] i = i+1;
    }
    [data] return data[1];
}
"""
    src.write_text(mixed)
    assert invoke(clc, "run", src, "mixed", "1", "0", "1", "--strict").strip() == b"1 0 1"
    src.write_text(mixed.replace("saved <= 1 && tmp[0] <= 1", "saved == tmp[0]"))
    invoke(clc, "check", src, "--strict", error="assertion")

    # The sixteenth body is legal. The seventeenth must fail even when
    # the caller's only promised write was already completed.
    limit = """intent Late(data[1]: 0..1) -> 0..1 {
    uses []; updates data[0] = 1; ensures result == 1;
}
proc late implements Late {
    [] var i: 0..17 = 0;
    [i] while (i < 16) invariant [i] i <= 17; decreases [i] 17-i; {
        [i] if (i == 0) { [data] data[0] = 1; }
        [i] i = i+1;
    }
    [data] return data[0];
}
"""
    src.write_text(limit)
    assert invoke(clc, "run", src, "late", "0", "--strict").strip() == b"1 1"
    src.write_text(limit.replace("i < 16", "i < 17"))
    invoke(clc, "check", src, "--strict", error="update-loop")
    src.write_text(limit.replace("i == 0", "i <= 1"))
    invoke(clc, "check", src, "--strict", error="update-multiple")


def check_read_hints():
    src, graph = work / "read-hints.cl", work / "read-hints.json"
    # The two positions differ by 64, and adjacent owners mix 17 slots
    # apart. A hint cannot substitute one position or owner for another.
    program = """intent Pick(a[66]:0..99, b[66]:0..99, i:0..65) -> 0..99 {
    uses []; ensures result == a[1];
}
proc pick implements Pick {
    [a] var pad = a[0];
    [a] var saved = a[1];
    [a] var other = a[65];
    [a] var first = a[18];
    [b] var second = b[1];
    [a,saved] assert a[1] == saved;
    [a,first] assert a[18] == first;
    [b,second] assert b[1] == second;
    [a,i] var dynamic = a[i];
    [a,other] assert a[65] == other;
    [i] if (i == 1) { [dynamic,saved] assert dynamic == saved; }
    [a] return a[1];
}
"""
    src.write_text(program)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    for path in (src, graph):
        for index in (1, 65):
            data = [*range(66), *reversed(range(66)), index]
            assert int(invoke(clc, "run", path, "pick", *map(str, data), "--strict")) == 1
    for wrong in ("a[65]", "b[1]", "a[i]"):
        args = "a,i" if wrong == "a[i]" else wrong[0]
        src.write_text(program.replace("[a] return a[1];", f"[{args}] return {wrong};"))
        invoke(clc, "emit-c", src, "pick", "--strict", error="proof-required")


def check_updates():
    src, graph = work / "update.cl", work / "update.json"
    replace = """intent Replace(data[4]: 0..100, i: 0..3, v: 0..100) -> 0..100 {
    uses []; updates data[i] = v; ensures result == data[i];
}
proc replace implements Replace {
    [data,i] var old = data[i];
    [data,i,v] data[i] = v;
    [old] return old;
}
"""
    # Both exits return the original cell. The assertion reads the live cell.
    reflect = """intent Reflect(i: 0..3, data[4]: 0..100) -> 0..100 {
    uses [Replace]; requires i > 0; updates data[i] = 100 - data[i]; ensures result == data[i];
}
proc reflect implements Reflect {
    [data,i] var old = data[i];
    [i] if (i == 1) {
        [data,i,old] data[i+0] = 100 - old;
        [data,i,old] assert data[i] == 100 - old;
        [old] return old;
    }
    [replace,data,i,old] return replace(data,i,100-old);
}
"""
    # The second call starts with the first call's updated array.
    local = """intent Twice(i: 0..3, v: 0..100) -> 0..100 {
    uses [Replace]; ensures result == v;
}
proc twice implements Twice {
    [] var buf[4]: 0..100 = 0;
    [replace,buf,i,v] var prior = replace(buf,i,v);
    [prior] assert prior == 0;
    [replace,buf,i] prior = replace(buf,i,1);
    [buf,i] assert buf[i] == 1;
    [prior] return prior;
}
"""
    # At index zero the write changes the cell used to compute the index.
    indexed = """intent Redirect(a[4]: 0..3) -> 0..3 {
    uses []; updates a[a[0]] = 1; ensures result == a[0];
}
proc redirect implements Redirect {
    [a] var k = a[0]; [a,k] a[k] = 1; [k] return k;
}
"""
    # Equality is learned after the original reads. It applies to those
    # snapshots only and cannot establish that the current cell is unchanged.
    snapshots = """intent Snap(a[4]: 0..9, i: 0..3, j: 0..3) -> 0..9 {
    uses []; updates a[i] = 0; ensures result == a[i];
}
proc snap implements Snap {
    [a,i] var x = a[i];
    [a,j] var y = a[j];
    [a,i] a[i] = 0;
    [i,j] if (i == j) { [x,y] assert x == y; }
    [x] return x;
}
"""
    # Neither equality nor disjointness follows from the interval alone.
    offsets = """intent Offset(a[4]: 0..9, i: 0..100, j: 0..3) -> 0..9 {
    uses []; updates a[i%4] = 9; ensures result == (i%4 == j ? 9 : a[j]);
}
proc offset implements Offset {
    [a,i] a[i%4] = 9;
    [a,j] return a[j];
}
"""
    guarded = reflect.replace("i: 0..3", "i: 0..4").replace("i > 0;", "i > 0 && i < 4 && data[i] > 0;")
    src.write_text(replace + guarded + local + indexed + snapshots + offsets)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    data = json.loads(graph.read_bytes())
    assert data["functions"][0]["updates"] == ["data", "i", "v"]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    assert int(invoke(clc, "run", src, "twice", "2", "77", "--strict")) == 77
    assert invoke(clc, "run", src, "redirect", "0", "2", "1", "3", "--strict").splitlines() == [b"0 1 2 1 3"]
    (work / "update.c").write_bytes(invoke(clc, "emit-c", src, "reflect", "--strict"))
    (work / "update.h").write_bytes(invoke(clc, "emit-header", src, "reflect", "--strict"))
    (work / "update_api.c").write_bytes(invoke(clc, "emit-module", src, "reflect", "--strict"))
    (work / "update_driver.c").write_text("""#include "update.h"
int main(void) {
    struct cl_arg_reflect_1 arg = {{5,8,9,42}};
    struct cl_result_reflect r = cl_api_reflect(3, arg);
    if (r.status || r.value != 42 || arg.data[3] != 42) return 1;
    if (r.updated.data[0] != 5 || r.updated.data[1] != 8 ||
        r.updated.data[2] != 9 || r.updated.data[3] != 58) return 2;
    if (cl_api_reflect(0, arg).status != 2 || cl_api_reflect(4, arg).status != 2) return 3;
    arg.data[3] = 0;
    return cl_api_reflect(3, arg).status != 2 || cl_api_reflect(5, arg).status != 1;
}
""")
    for name, files in [("update", ["update.c"]), ("update_api", ["update_api.c", "update_driver.c"])]:
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", *files, "/Fe" + name + ".exe")
        else:
            invoke(cc, "-std=c11", "-O2", *files, "-o", name + ".exe")
    invoke(work / "update_api.exe")
    for i, expected in [("1", b"8 5 92 9 42"), ("3", b"42 5 8 9 58")]:
        args = i, "5", "8", "9", "42"
        assert invoke(clc, "run", graph, "reflect", *args, "--strict").splitlines() == [expected]
        assert invoke(work / "update.exe", *args).splitlines() == [expected]
    for args in [("4", "5", "8", "9", "42"), ("3", "5", "8", "9", "0")]:
        invoke(clc, "run", graph, "reflect", *args, "--strict", error="precondition")
        r = subprocess.run([work / "update.exe", *args], capture_output=True, timeout=10)
        assert r.returncode == 2 and not r.stdout, r

    # Changing the graph to promise an unchanged cell must fail even though
    # the new value would trivially equal a read of the post-state.
    data["functions"][0]["updates"][2] = ["at", "data", "i"]
    graph.write_text(json.dumps(data))
    invoke(clc, "check", graph, "--strict", error="update-value")
    write = "[data,i,v] data[i] = v;"
    call = "replace(data,i,100-old)"
    relay = "[replace,data,i,old] return " + call + ";"
    site = "[replace,buf,i,v] var prior"
    loop = "[i] var n = i; [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; "
    # This returning loop may call a writer once. Its guard follows from the contract.
    src.write_text(replace + reflect.replace(relay, loop + "{ " + relay + " } [old] return old;"))
    invoke(clc, "check", src, "--strict")
    # A write through a call in the loop invalidates the initial zeroes.
    stale = """intent Stale(n: 0..1) -> 0..100 { uses [Replace]; ensures result == 0; }
proc stale implements Stale {
    [] var a[4]: 0..100 = 0;
    [n] var left: 0..1 = n;
    [left] while (left > 0) invariant [left] left >= 0; decreases [left] left; {
        [a,replace] var before = replace(a,0,1);
        [] left = 0;
    }
    [a] return a[0];
}"""
    for text, error in [
        (replace.split("proc replace")[0] + "fn replace implements Replace { return [data,i] = data[i]; }",
         "update-context"),
        (replace.replace(write, "[i] if (i == 0) { [old] return old; } " + write), "update-required"),
        (replace.replace(write, write + write), "update-multiple"),
        (replace.replace(write, "[data,i,v] data[3-i] = v;"), "update-index"),
        (replace.replace(write, "[data,i,v] data[i] = 100-v;"), "update-value"),
        (replace.replace("[old] return old;", "[data,i] return data[i];"), "proof-required"),
        (indexed.replace("[a,k] a[k] = 1;", "[a] a[0] = 0;").replace("a[a[0]] = 1", "a[a[0]] = 0"),
         "update-index"),
        (replace + reflect.replace(relay, "[data,i,old] data[i] = 100-old; " + relay), "update-multiple"),
        (replace + reflect.replace(call, "replace(data,i-1,100-old)"), "update-index"),
        (replace + reflect.replace(call, "replace(data,i,old)"), "update-value"),
        (replace + reflect.replace(call, call + "+0"), "update-context"),
        (replace + local.replace(site, "[replace,buf,i,v] assert replace(buf,i,v)==0; " + site), "update-context"),
        (replace + local.replace(site, "[replace,buf,i,v] if (replace(buf,i,v)==0) { [] return 0; } " + site),
         "update-context"),
        (replace + local.replace("buf[4]: 0..100", "buf[4]: 0..99"), "array-range"),
        (replace + local.replace(site, "[buf] seal buf; " + site), "read-only"),
        # A narrow read fits the input range. On write, sealing must win
        # before the stricter range equality required for write-back.
        (replace + local.replace("buf[4]: 0..100", "buf[4]: 0..99").replace(site, "[buf] seal buf; " + site), "read-only"),
        (replace.replace("v: 0..100)", "v: 0..100, other[4]: 0..100)")
         + local.replace("buf,i,v)", "buf,i,v,buf)").replace("buf,i,1)", "buf,i,1,buf)"), "update-alias"),
        (replace.replace(write, loop + "{ " + write + " [n] n = n - 1; }"), "update-required"),
        (replace + stale, "proof-required"),
        (snapshots.replace("if (i == j)", "if (i != j)"), "assertion"),
        (snapshots.replace("[x,y] assert x == y", "[a,j,y] assert a[j] == y"), "assertion"),
        (snapshots.replace("i: 0..3", "b[4]: 0..9, i: 0..3")
         .replace("[a,j] var y = a[j]", "[b,j] var y = b[j]"), "assertion"),
        (offsets.replace("i%4 == j ?", "i%4 != j ?"), "proof-required"),
        (snapshots.replace("result == a[i]", "result >= a[i] && result <= a[i]")
         .replace("[x,y] assert x == y;", "[a,i] return a[i];"), "proof-required"),
    ]:
        src.write_text(text)
        invoke(clc, "check", src, "--strict", error=error)

    # Proving uniqueness must use the same snapshot as the original result.
    src.write_text(snapshots.replace("result == a[i]", "result >= a[i] && result <= a[i]")
                   .replace("[x,y] assert x == y;", "[y] return y;"))
    invoke(clc, "check", src, "--strict")
    # Exclude the direct-write branch so even a failing postcondition
    # has to go through the caller's interpretation of the child contract.
    forward_only = reflect.replace("requires i > 0", "requires i > 1")
    for relation in ("2*result == data[i]+data[i]", "data[i]+1 == result+1",
                     "9 - result == 9 - data[i]", "result*3 == data[i]*3",
                     "3*result == data[i]+data[i]+data[i]",
                     "(result+1)+1 == (data[i]+1)+1", "2*result+3 == data[i]+data[i]+3"):
        program = replace.replace("result == data[i]", relation) + forward_only
        src.write_text(program)
        invoke(clc, "check", src, "--strict")
        src.write_text(program.replace("ensures result == data[i]", "ensures result == 100-data[i]"))
        invoke(clc, "check", src, "--strict", error="proof-required")

    # Each call reads its own entry snapshot. The second replacement
    # must see the first replacement's value and return it before writing.
    triple = replace.replace("result == data[i]", "3*result == data[i]+data[i]+data[i]")
    src.write_text(triple + local)
    invoke(clc, "check", src, "--strict")
    assert invoke(clc, "run", src, "twice", "2", "37", "--strict").strip() == b"37"
    src.write_text(triple + local.replace("ensures result == v", "ensures result == 0"))
    invoke(clc, "check", src, "--strict", error="proof-required")
    src.write_text(triple.replace("[old] return old;", "[data,i] return data[i];"))
    invoke(clc, "check", src, "--strict", error="proof-required")
    src.write_text(triple + forward_only.replace("updates data[i] = 100 - data[i]", "updates data[i] = data[i]"))
    invoke(clc, "check", src, "--strict", error="update-value")

    # Zero cannot be cancelled. A caller cannot assume a result when the
    # public contract deliberately permits every value in the return range.
    src.write_text(replace.replace("result == data[i]", "0*(result+1) == 0*(data[i]+1)"))
    invoke(clc, "check", src, "--strict", error="intent-uniqueness-unproved")
    src.write_text(replace.replace("ensures result == data[i]", "allows result*0 == data[i]*0")
                   .replace("[old] return old;", "[] return 0;") + forward_only)
    invoke(clc, "check", src, error="proof-required")

    # Read once after a possible write, then overwrite the same cell again.
    # A delayed comparison must use the first chain, never the second one.
    chain = """intent Chain(i: 0..3,j: 0..3) -> 0..9 {
    uses []; ensures result == (i == j ? 5 : 0);
}
proc chain implements Chain {
    [] var a[4]: 0..9 = 0;
    [a,i] a[i] = 5;
    [a,j] var saved = a[j];
    [a,i] a[i] = 7;
    [saved] return saved;
}"""
    src.write_text(chain)
    invoke(clc, "check", src, "--strict")
    src.write_text(chain.replace("? 5", "? 7"))
    invoke(clc, "check", src, "--strict", error="postcondition")
    # The last read depends on two earlier unresolved reads. Resolve all
    # three against their own versions, even after every array has changed.
    layers = chain.replace("    [a,i] a[i] = 7;", """    [] var b[4]: 0..9 = 0;
    [] var c[4]: 0..9 = 0;
    [b,i,saved] b[i] = saved;
    [b,j] var middle = b[j];
    [c,i,middle] c[i] = middle;
    [c,j] var last = c[j];
    [a,i] a[i] = 7;
    [b,i] b[i] = 8;
    [c,i] c[i] = 9;""").replace("[saved] return saved;", "[last] return last;")
    src.write_text(layers)
    invoke(clc, "check", src, "--strict")
    for wrong in (layers.replace("? 5", "? 7"), layers.replace("[last] return last;", "[c,j] return c[j];")):
        src.write_text(wrong)
        invoke(clc, "check", src, "--strict", error="postcondition")
    # Two external arrays occupy the entire argument block. The last cell
    # is writable and must not alias the last element of the first input.
    src.write_text("""intent End(src[512]: 0..9, dst[512]: 0..9) -> 0..9 {
    uses []; updates dst[511] = src[511]; ensures result == dst[511];
}
proc end implements End {
    [dst] var saved = dst[511];
    [dst,src] dst[511] = src[511];
    [saved] return saved;
}""")
    inputs = ["0"]*511 + ["7"] + ["1"]*511 + ["3"]
    assert invoke(clc, "run", src, "end", *inputs, "--strict").split() == [b"3"] + [b"1"]*511 + [b"7"]
    via_call = chain.replace("uses []", "uses [Replace]").replace("0..9", "0..100").replace(
        "[a,j] var saved = a[j];", "[a,j,replace] var saved = replace(a,j,9);")
    for bounds in ("result >= data[i] && result <= data[i]",
                   "result <= data[i] && data[i] <= result"):
        src.write_text(replace.replace("result == data[i]", bounds) + via_call)
        invoke(clc, "check", src, "--strict")
    for bounds in ("result >= data[i] && data[i] <= result",
                   "result <= data[i] && result <= data[i]",
                   "result >= data[i] && result <= 100"):
        src.write_text(replace.replace("ensures result == data[i]", "allows " + bounds) + via_call)
        invoke(clc, "check", src, error="proof-required")

    # A loop has a fresh array at its induction point. Repeated reads
    # agree there, but a different loop must start with a different array.
    induction = """intent Loop(n: 0..2) -> 0..9 { uses []; ensures result == 0; }
proc loop implements Loop {
    [] var a[1]: 0..9 = 0;
    [n] var w: 0..2 = n;
    [w] while (w > 0) invariant [a] a[0] == 0; decreases [w] w; {
        [a] var x = a[0];
        [a] var y = a[0];
        [x,y] assert x == y;
        [a] assert a[0] == 0;
        [a] a[0] = 0;
        [w] w = w-1;
    }
    [a] return a[0];
}"""
    src.write_text(induction)
    invoke(clc, "check", src, "--strict")
    src.write_text(induction.replace("a[0] = 0;", "a[0] = 1;"))
    invoke(clc, "check", src, "--strict", error="loop-invariant")
    src.write_text(induction.replace("[a] return a[0];", """[a] var previous = a[0];
    [n] w = n;
    [w] while (w > 0) invariant [w] w >= 0; decreases [w] w; {
        [a] a[0] = 1;
        [w] w = w-1;
    }
    [a,previous] assert a[0] == previous;
    [] return 0;"""))
    invoke(clc, "check", src, "--strict", error="assertion")


def check_loop_history():
    src = work / "loop_history.cl"

    def check(program, error=None):
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)

    # Preserve a previous nonzero store across writes to either neighbor.
    loop = """intent Loop(n: 0..2, k: 0..2) -> 0..9 { uses []; ensures result == 7; }
proc loop implements Loop {
    [] var a[3]: 0..9 = 0; [a] a[1] = 7;
    [n] var w: 0..2 = n;
    [w] while (w > 0) invariant [w] w >= 0; decreases [w] w; {
        [a] a[0] = 1;
        [w] w = w - 1;
    }
    [a] return a[1];
}
"""
    store = "[a] a[0] = 1;"
    check(loop)
    check(loop.replace(store, store + " [a] a[2] = 2;"))
    conflict = loop.replace(store, "[a] a[1] = 1;")
    check(conflict, "proof-required")
    check(loop.replace(store, store + " [a,k] a[k] = 1;"), "proof-required")
    touch = """intent Touch(x[1]: 0..9) -> 0..0 { uses []; updates x[0] = 1; ensures result == 0; }
proc touch implements Touch { [x] x[0] = 1; [] return 0; }
"""
    borrowed = touch + loop.replace("uses []", "uses [Touch]").replace(
        store, "[a,touch] var prior = touch(a[2,1]); " + store)
    check(borrowed)
    check(borrowed.replace("a[2,1]", "a[1,1]"), "proof-required")

    # A loan grants access to a window but only the declared cells change.
    whole = touch.replace("x[1]", "x[3]") + loop.replace("uses []", "uses [Touch]").replace(
        store, "[a,touch] var prior = touch(a);")
    check(whole)
    check(whole.replace("x[0]", "x[1]"), "proof-required")
    window = whole.replace("x[3]", "x[2]").replace("x[0]", "x[1]").replace("touch(a)", "touch(a[1,2])")
    check(window)
    assert int(invoke(clc, "run", src, "loop", "2", "0", "--strict")) == 7
    check(window.replace("x[1]", "x[0]"), "proof-required")
    check(window.replace("a[1,2]", "a[0,2]"), "proof-required")

    # A dynamic relative index can touch either cell, but never a neighbor.
    dynamic = window.replace("x[2]: 0..9", "x[2]: 0..9, i: 0..1").replace("x[1]", "x[i]").replace(
        "[x] x[i]", "[x,i] x[i]").replace("k: 0..2", "k: 0..1").replace(
        "[a,touch] var prior = touch(a[1,2])", "[a,touch,k] var prior = touch(a[1,2],k)")
    check(dynamic, "proof-required")
    check(dynamic.replace("a[1]", "a[0]"))
    check(dynamic.replace("a[1,2]", "a[k,2]"), "proof-required")

    # Parameter i selects the second argument, independently of the array.
    # The call writes a[2] on every iteration, leaving a[1] unchanged.
    fixed = dynamic.replace("[a,touch,k]", "[a,touch]").replace("a[1,2],k", "a[1,2],1")
    check(fixed)
    assert int(invoke(clc, "run", src, "loop", "2", "0", "--strict")) == 7
    check(fixed.replace("a[1,2],1", "a[1,2],0"), "proof-required")
    check(fixed.replace("a[1,2],1", "a[0,2],1"), "proof-required")
    # A local's initial value does not constrain later iterations.
    varying = dynamic.replace("[n] var w:", "[] var j: 0..1 = 1; [n] var w:").replace("[a,touch,k]", "[a,touch,j]").replace(
        "a[1,2],k);", "a[1,2],j); [] j = 0;")
    check(varying, "proof-required")

    # The order of updates can differ from the order of arguments. The
    # disjointness obligation still covers the two entire borrowed windows.
    several = """intent Touch(x[3]: 0..9, y[1]: 0..9) -> 0..0 {
    uses []; updates y[0] = 3; updates x[2] = 2; updates x[0] = 1; ensures result == 0;
}
proc touch implements Touch { [x] x[0] = 1; [x] x[2] = 2; [y] y[0] = 3; [] return 0; }
""" + loop.replace("var a[3]", "var a[4]").replace("uses []", "uses [Touch]").replace(
        store, "[a,touch] var prior = touch(a[0,3],a[3,1]);")
    check(several)
    check(several.replace("x[0]", "x[1]"), "proof-required")
    check(several.replace("x[2]", "x[1]"), "proof-required")
    check(several.replace("a[1]", "a[3]"), "proof-required")
    check(several.replace("a[3,1]", "a[1,1]").replace("[a] return a[1];", "[] return 7;"), "update-alias")

    # Both the outer and inner loop summaries must include nested writes.
    nested = loop.replace(store, store + """
        [k] var t: 0..2 = k;
        [t] while (t > 0) invariant [t] t >= 0; decreases [t] t; {
            [a] a[2] = 1;
            [t] t = t - 1;
        }""")
    check(nested)
    check(nested.replace("a[2] = 1", "a[1] = 1"), "proof-required")

    # Resolving the saved index must skip both the store after the loop
    # and the loop's write region. The final overwrite came after the read.
    seen = loop.replace("[a] return a[1];", """[a] a[0] = 2;
    [a,k] var saved = a[k];
    [a] a[1] = 0;
    [k] if (k == 1) { [saved] return saved; }
    [] return 7;""")
    check(seen)
    check(seen.replace("a[0] = 2", "a[1] = 2"), "proof-required")

    # No store reaches the tail on zero iterations or when every body path returns.
    zero = conflict.replace("n: 0..2", "n: 0..0")
    check(zero)
    check(zero.replace("w >= 0", "w > 0"), "loop-invariant entry")
    early = conflict.replace("[w] w = w - 1;", "[] return 7;")
    check(early)
    check(early.replace("[] return 7;", "[a] return a[1];"), "proof-required")

    # The guard resolves a saved read after its source was overwritten.
    # Reversing the two values catches accidental use of the latest store.
    for step, error in [("[old] assert old + 1 == 2;", "assertion"),
                        ("[old] var exact: 1..1 = old;", "local-range"),
                        ("[old,b] assert b[old - 1] == 1;", "index-range"),
                        ("[b] assert b[0] + 1 == 2;", "assertion")]:
        for first in (1, 0):
            check(f"""intent Saved(i: 0..1, j: 0..1) -> 0..2 {{
    uses []; ensures result == (i == j ? 2 : 1);
}}
proc saved implements Saved {{
    [] var a[2]: 0..1 = 0; [a,i] a[i] = {first};
    [a,j] var old = a[j]; [a,i] a[i] = {1-first};
    [] var b[1]: 0..1 = 0; [old,b] b[0] = old;
    [i,j] if (i == j) {{ {step} [old] return old + 1; }}
    [] return 1;
}}
""", None if first else error)


def check_array_regions():
    src, graph = work / "regions.cl", work / "regions.json"

    def accepted(program):
        src.write_text(program)
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        invoke(clc, "check", graph, "--strict")
        return json.loads(graph.read_bytes())

    def rejected(program, error, data=None):
        src.write_text(program)
        invoke(clc, "check", src, "--strict", error=error)
        if data is not None:
            graph.write_text(json.dumps(data))
            invoke(clc, "check", graph, "--strict", error=error)

    # Both loop write ranges miss cell 2. The guard resolves the saved read
    # only after a later assignment has overwritten that same cell.
    direct = """intent Keep(p:0..1, k:0..4) -> 0..9 { uses []; ensures result == 7; }
proc keep implements Keep {
    [] var a[5]:0..9 = 0; [a] a[2] = 7;
    [] var i:3..4 = 4; [] var n:0..2 = 2;
    [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; {
        [a,p] a[p] = 1; [a,i] a[i] = 2; [] i = 3; [n] n = n-1;
    }
    [a,k] var saved = a[k]; [a] a[2] = 0;
    [k] if (k == 2) { [saved] return saved; }
    [] return 7;
}"""
    data = accepted(direct)
    data["functions"][0]["inputs"][0][1] = [0, 2]
    rejected(direct.replace("p:0..1", "p:0..2"), "proof-required Keep", data)
    # The second iteration uses 2, even though the initial value was 4.
    rejected(direct.replace("i:3..4", "i:2..4").replace("i = 3", "i = 2"), "proof-required Keep")
    rejected(direct.replace("a[2] = 7", "a[2] = 6").replace("a[2] = 0", "a[2] = 7"), "proof-required Keep")

    # At starts 1 and 2, relative cell 1 touches only 2..3. With a dynamic
    # relative index the union is 1..4. Both ends of each union matter.
    loan = """intent Touch(v[3]:0..9, r:0..2) -> 0..0 { uses []; updates v[1] = 1; ensures result == 0; }
proc touch implements Touch { [v] v[1] = 1; [] return 0; }
intent Borrow(start:1..2, r:0..2) -> 0..0 { uses [Touch]; ensures result == 0; }
proc borrow implements Borrow {
    [] var a[6]:0..9 = 0; [] var n:0..1 = 1;
    [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; {
        [a,start,touch,r] var ignored = touch(a[start,3],r); [] n = 0;
    }
    [a] assert a[1] == 0 && a[4] == 0; [] return 0;
}"""
    dynamic = loan.replace("v[1]", "v[r]").replace("[v] v[r]", "[v,r] v[r]").replace(
        "a[1]", "a[0]").replace("a[4]", "a[5]")
    for program in (loan, dynamic):
        data = accepted(program)
        for lo, hi in [(0, 2), (1, 3)]:
            data["functions"][1]["inputs"][0][1] = [lo, hi]
            rejected(program.replace("start:1..2", f"start:{lo}..{hi}"), "assertion", data)

    # Both the base and the index vary. Only cells 2 through 4 can
    # change, even though the borrowed view can span cells 1 through 5.
    ranged = """intent Stamp(v[4]:0..9, i:0..3) -> 0..0 {
    uses []; updates v[i] = 9; ensures result == 0;
}
proc stamp implements Stamp { [v,i] v[i] = 9; [] return 0; }
intent Keep(start:1..2, r:1..2) -> 0..9 { uses [Stamp]; ensures result == 7; }
proc keep implements Keep {
    [] var a[6]:0..9 = 0; [a] a[1] = 7; [a] a[5] = 8;
    [] var n:0..2 = 2;
    [n] while (n > 0) invariant [n] n >= 0; decreases [n] n; {
        [a,start,stamp,r] var ignored = stamp(a[start,4],r);
        [n] n = n-1;
    }
    [a] assert a[5] == 8; [a] return a[1];
}"""
    data = accepted(ranged)
    for start in ("1", "2"):
        for index in ("1", "2"):
            assert int(invoke(clc, "run", graph, "keep", start, index, "--strict")) == 7
    for lo, hi, error in ((0, 2, "proof-required Keep"), (1, 3, "assertion")):
        data["functions"][1]["inputs"][1][1] = [lo, hi]
        rejected(ranged.replace("r:1..2", f"r:{lo}..{hi}"), error, data)
    rejected(ranged.replace("start,4],r)", "start,4],r-1)").replace("[a] assert a[5] == 8;", ""), "proof-required Keep")
    rejected(ranged.replace("start,4],r)", "start,4],r+1)"), "assertion")
    # The second iteration can use an index outside the initial value.
    local = ranged.replace("[] var n:", "[r] var j:1..2 = r; [] var n:").replace(
        "stamp,r]", "stamp,j]").replace("start,4],r);", "start,4],j); [] j = 2;")
    accepted(local)
    rejected(local.replace("j:1..2", "j:0..2").replace("j = 2", "j = 0"), "proof-required Keep")
    rejected(local.replace("j:1..2", "j:1..3").replace("j = 2", "j = 3"), "assertion")

    # The relative index is the first formal, but its actual argument is
    # a compound expression using the second input of the caller.
    bounded = ranged.replace("v[4]:0..9, i:0..3", "i:1..2, v[4]:0..9").replace(
        "r:1..2", "r:0..1").replace("a[start,4],r)", "r+1,a[start,4])")
    data = accepted(bounded)
    for start in ("1", "2"):
        for index in ("0", "1"):
            assert int(invoke(clc, "run", graph, "keep", start, index, "--strict")) == 7
    data["functions"][1]["inputs"][1][1] = [0, 2]
    rejected(bounded.replace("r:0..1", "r:0..2"), "argument-range stamp", data)
    rejected(bounded.replace("r+1", "r"), "argument-range stamp")
    rejected(bounded.replace("uses []; updates", "uses []; requires i == 1; updates"), "precondition Stamp")
    rejected(bounded.replace("a[1]", "a[2]"), "proof-required Keep")
    rejected(bounded.replace("a[5]", "a[4]"), "assertion")
    # An expression in the update itself or in the base cannot inherit
    # the index parameter's range. All other declared writes still count.
    rejected(bounded.replace("v[i]", "v[i+1]"), "assertion")
    rejected(bounded.replace("a[start,4]", "a[start+0,4]"), "assertion")
    rejected(bounded.replace("updates v[i] = 9;", "updates v[i] = 9; updates v[3] = 1;").replace(
        "v[i] = 9; [] return", "v[i] = 9; [v] v[3] = 1; [] return"), "assertion")
    repeats = bounded.replace("[] var n:", "[r] var j:0..1 = r; [] var n:").replace(
        "stamp,r]", "stamp,j]").replace("stamp(r+1,a[start,4]);", "stamp(j+1,a[start,4]); [] j = 1;")
    accepted(repeats)
    rejected(repeats.replace("j:0..1", "j:0..2").replace("j = 1;", "j = 2;"), "argument-range stamp")

    # Neither range alone excludes both neighbors. The local supplies
    # the upper bound; every successful call must meet the formal lower bound.
    crossed = ranged.replace("i:0..3", "i:1..3").replace("[] var n:", "[r] var j:0..2 = r; [] var n:").replace(
        "invariant [n] n >= 0;", "invariant [j] j >= 1;").replace("stamp,r]", "stamp,j]").replace(
        "start,4],r);", "start,4],j); [] j = 2;")
    accepted(crossed)
    rejected(crossed.replace("j:0..2", "j:0..3").replace("j = 2;", "j = 3;"), "assertion")
    loose = crossed.replace("j >= 1", "j >= 0").replace("j = 2;", "j = 0;")
    rejected(loose, "argument-range stamp")
    rejected(loose.replace("i:1..3", "i:0..3"), "proof-required Keep")

    apart = """intent Apart(a[3]:0..1, i:0..2, j:0..2, k:0..2) -> 0..1 {
    uses []; requires a[i]!=a[j] && i==k;
    updates a[j] = 1; ensures result == a[k];
}
proc apart implements Apart {
    [j,k] assert k+1 != j+1 && k != j;
    [a,j] a[j] = 1; [a,k] return a[k];
}"""
    data = accepted(apart)
    data["functions"][0]["body"][0][2] = ["&&", ["!=", ["+", "k", 1], "j"], ["!=", "k", "j"]]
    rejected(apart.replace("j+1", "j"), "assertion", data)
    rejected(apart.replace("k+1", "k"), "assertion")
    # Prove the update independently of facts acquired in the assertion.
    update = apart.replace("[j,k] assert k+1 != j+1 && k != j;", "")
    accepted(update)
    rejected(update.replace("i==k", "j==k"), "proof-required Apart")


def check_multi_updates():
    src, graph = work / "multi.cl", work / "multi.json"
    # Reverse the clauses at full arity. The public layout and result
    # members still follow the original parameter positions.
    inputs = ", ".join(f"a{i}[1]: 0..9" for i in range(8))
    clauses = " ".join(f"updates a{i}[0] = {i+1};" for i in reversed(range(8)))
    stores = " ".join(f"[a{i}] a{i}[0] = {i+1};" for i in range(8))
    src.write_text(f"intent Full({inputs}) -> 0..0 {{ uses []; {clauses} ensures result == 0; }}\n"
                   f"proc full implements Full {{ {stores} [] return 0; }}\n")
    exported = invoke(clc, "emit-module", src, "full", "--strict")
    assert b"CL_LAYOUT_v3_8_0_1_2_3_4_5_6_7_8_1_1_1_1_1_1_1_1_full" in exported
    assert b"cl_arg_full_7 updated7;" in exported and b"r.updated7 = input7;" in exported

    # The implementation writes in reverse order. The second clause must
    # still read the input, even when a caller imports both writes at once.
    swap = """intent Swap(a[3]: 0..9, i: 0..2, j: 0..2) -> 0..9 {
    uses []; requires i != j;
    updates a[i] = a[j]; updates a[j] = a[i];
    ensures result == a[i];
}
proc swap implements Swap {
    [a,j] var hold = a[j];
    [a,i,j] a[j] = a[i];
    [a,i,hold] a[i] = hold;
    [a,j] return a[j];
}
"""
    # The branch distinguishing the saved read's address comes after
    # another call to the same procedure has restored the original values.
    history = """intent History(k: 0..2) -> 0..9 {
    uses [Swap]; ensures result == (k == 0 ? 7 : k == 1 ? 2 : 0);
}
proc history implements History {
    [] var t[3]: 0..9 = 0;
    [t] t[0] = 2; [t] t[1] = 7;
    [swap,t] var first = swap(t,0,1);
    [t,k] var saved = t[k];
    [swap,t] var second = swap(t,0,1);
    [first,second] assert first == 2 && second == 7;
    [t] assert t[0] == 2 && t[1] == 7;
    [saved] return saved;
}
"""
    # The first update changes the value used to locate the second.
    redirect = """intent Route(a[3]: 0..2) -> 0..2 {
    uses []; requires a[0] > 0;
    updates a[0] = 0; updates a[a[0]] = 2; ensures result == a[0];
}
proc route implements Route {
    [a] var k = a[0]; [a] a[0] = 0; [a,k] a[k] = 2; [k] return k;
}
intent Forward(a[3]: 0..2) -> 0..2 {
    uses [Route]; requires a[0] > 0;
    updates a[a[0]] = 2; updates a[0] = 0; ensures result == a[0];
}
proc forward implements Forward { [route,a] return route(a); }
"""
    pair = """intent Exchange(a[2]: 0..9, i: 0..1, b[2]: 0..9) -> 0..9 {
    uses []; requires a[i] != b[i];
    updates b[i] = a[i]; updates a[i] = b[i]; ensures result == b[i];
}
proc exchange implements Exchange {
    [a,i] var old = a[i]; [a,b,i] a[i] = b[i]; [b,i,old] b[i] = old;
    [a,i] return a[i];
}
"""
    relay = """intent Relay(a[2]: 0..9, i: 0..1, b[2]: 0..9) -> 0..9 {
    uses [Exchange]; requires a[i] != b[i];
    updates b[i] = a[i]; updates a[i] = b[i]; ensures result == b[i];
}
proc relay implements Relay {
    [a,i] var old = a[i];
    [exchange,a,i,b] var r = exchange(a,i,b);
    [b,i,old] assert b[i] == old;
    [a,i,r] assert a[i] == r;
    [r] return r;
}
"""
    src.write_text(swap + history + redirect + pair + relay)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    data = {f["fn"]: f for f in json.loads(graph.read_bytes())["functions"]}
    assert data["swap"]["updates"] == [["a", "i", ["at", "a", "j"]], ["a", "j", ["at", "a", "i"]]]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    effects = {f["name"]: f for f in json.loads(invoke(clc, "effects", src))["functions"]}
    assert effects["swap"]["updates"] == "a" and effects["relay"]["updates"] == ["a", "b"]
    context = json.loads(invoke(clc, "context", src, "relay", "--locals"))
    ids = {b["name"]: b["id"] for b in context["bindings"]}
    assert [s["targets"] for s in context["sites"] if s["kind"] == "updates"] == [[ids["b"]], [ids["a"]]]
    call, = (s for s in context["sites"] if s["calls"] == ["exchange"])
    assert set(call["writes"]) == {ids["a"], ids["b"], ids["r"]}
    assert b" updated;" in invoke(clc, "emit-header", src, "swap", "--strict")
    assert invoke(clc, "run", graph, "swap", "2", "7", "8", "2", "0").splitlines() == [b"8 8 7 2"]
    assert invoke(clc, "run", graph, "forward", "2", "1", "0").splitlines() == [b"2 0 1 2"]
    assert [int(invoke(clc, "run", src, "history", str(k))) for k in range(3)] == [7, 2, 0]

    # Malformed or ambiguous update lists cannot bypass the source parser.
    invalid = work / "invalid-updates.json"
    document = json.loads(graph.read_bytes())
    fn = next(f for f in document["functions"] if f["fn"] == "swap")
    a, b = fn["updates"]
    for bad, reason in [
        ([], "graph-string"), ([a], "expected"), ([a[:2], b], "expected"),
        ([a, b + [0]], "expected"), ([a, b, 4], "expected"), (a + [b], "expected"),
        ([a, b] * 9, "update-limit"), ([a, a], "update-overlap"),
        ([[a[0], a[1], "result"], b], "contract"),
    ]:
        fn["updates"] = bad
        invalid.write_text(json.dumps(document))
        invoke(clc, "emit-c", invalid, "swap", "--strict", error=reason)

    # Both outputs must be zero on failure, including untouched elements.
    # The fields use parameter positions 0 and 2, regardless of clause order.
    (work / "pair.h").write_bytes(invoke(clc, "emit-header", src, "relay", "--strict"))
    (work / "pair_api.c").write_bytes(invoke(clc, "emit-module", src, "relay", "--strict"))
    (work / "pair_driver.c").write_text("""#include "pair.h"
static int failed(struct cl_result_relay r, int code) {
    return r.status != code || r.value || r.updated0.data[0] || r.updated0.data[1]
        || r.updated2.data[0] || r.updated2.data[1];
}
int main(void) {
    struct cl_arg_relay_0 a = {{2,7}};
    struct cl_arg_relay_2 b = {{6,9}};
    struct cl_result_relay r = cl_api_relay(a,1,b);
    if (r.status || r.value != 9 || a.data[1] != 7 || b.data[1] != 9) return 1;
    if (r.updated0.data[0] != 2 || r.updated0.data[1] != 9 ||
        r.updated2.data[0] != 6 || r.updated2.data[1] != 7) return 2;
    b.data[1] = 7;
    if (failed(cl_api_relay(a,1,b), 2)) return 3;
    b.data[0] = 10;
    return failed(cl_api_relay(a,1,b), 1);
}
""")
    (work / "pair_cli.c").write_bytes(invoke(clc, "emit-c", src, "relay", "--strict"))
    raw = """buffer left[2];
buffer right[2];
unverified proc change() uses [relay,left,right] {
    [relay,left,right] return relay(left,1,right);
}
unverified proc main() uses [change,left,right,num] {
    [left] left[1] = 7; [right] right[1] = 9;
    [change] var old = change();
    [num,old,left,right] num(old*100 + left[1]*10 + right[1]); [] return 0;
}"""
    src.write_text(pair + relay + raw)
    effects = {f["name"]: f for f in json.loads(invoke(clc, "effects", src))["functions"]}
    assert effects["change"]["reads"] == effects["change"]["writes"] == ["left", "right"]
    (work / "pair_raw.c").write_bytes(invoke(clc, "emit-c", src, "main"))
    include = str(root / "bootstrap")
    for exe, files in [("pair_api", ["pair_api.c", "pair_driver.c"]),
                       ("pair_cli", ["pair_cli.c"]), ("pair_raw", ["pair_raw.c"])]:
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", "/I" + include, *files, "/Fe" + exe + ".exe")
        else:
            invoke(cc, "-std=c11", "-O2", "-I", include, *files, "-o", exe + ".exe")
    invoke(work / "pair_api.exe")
    args = "2", "7", "1", "6", "9"
    assert invoke(clc, "run", graph, "relay", *args).splitlines() == [b"9 2 9 6 7"]
    assert invoke(work / "pair_cli.exe", *args).splitlines() == [b"9 2 9 6 7"]
    assert invoke(work / "pair_raw.exe") == b"997"
    invoke(clc, "check", src, "--strict", error="unverified-forbidden")
    src.write_text(pair + relay + raw.replace("relay,left,right", "relay,left").replace("left,1,right", "left,1,left"))
    invoke(clc, "check", src, error="update-alias")
    # Neither writable argument may also occupy a read-only position.
    with_view = pair.replace("b[2]: 0..9)", "b[2]: 0..9, other[2]: 0..9)")
    for name in ("a", "b"):
        src.write_text(with_view + relay.replace("exchange(a,i,b)", f"exchange(a,i,b,{name})"))
        invoke(clc, "check", src, "--strict", error="update-alias")

    # A loop call invalidates both local arrays, including the second one.
    stale = """intent Stale(n: 0..1) -> 0..9 { uses [Exchange]; ensures result == 0; }
proc stale implements Stale {
    [] var x[2]: 0..9 = 0; [] var y[2]: 0..9 = 0;
    [x] x[0] = 1; [n] var count: 0..1 = n;
    [count] while (count > 0) invariant [count] count >= 0; decreases [count] count; {
        [exchange,x,y] var old = exchange(x,0,y);
        [] count = 0;
    }
    [y] return y[0];
}"""
    last = "[a,i,hold] a[i] = hold;"
    for text, error in [
        (swap.replace("requires i != j;", ""), "update-overlap"),
        (swap.replace(last, "[i] if (i == 0) { [a,j] return a[j]; } " + last), "update-required"),
        (swap.replace(last, last + last), "update-multiple"),
        (swap.replace(last, "[a,i,j] a[i] = a[j];"), "update-value"),
        (swap.replace("ensures result == a[i]", "ensures result == a[j]"), "proof-required"),
        (swap + history.replace("[saved] return saved;", "[k] if (k == 1) { [saved] assert saved == 7; } [saved] return saved;"),
         "assertion"),
        (pair + relay.replace("exchange(a,i,b)", "exchange(a,i,a)").replace("exchange,a,i,b", "exchange,a,i"),
         "update-alias"),
        (pair + relay.replace("[r] return r;", "[b,i] b[i] = 0; [r] return r;"), "update-multiple"),
        (pair + relay.replace("[r] return r;", "[b,i] return b[i];"), "proof-required"),
        (pair.replace("requires a[i] != b[i];", "") + stale, "proof-required"),
    ]:
        src.write_text(text)
        invoke(clc, "check", src, "--strict", error=error)

    # The deciding condition is known only when checking the contract.
    # Revisit u[0], then t[0], without consulting either array's latest state.
    copies = """intent Two(a[2]: 0..9, k: 0..1) -> 0..9 {
    uses []; updates a[0] = k == 1 ? 0 : 4; updates a[1] = 1; ensures result == 0;
}
proc two implements Two {
    [] var t[2]: 0..9 = 0; [t,k] t[k] = 3;
    [] var u[2]: 0..9 = 0; [u,t] u[0] = t[0]; [u,k] u[k] = 4;
    [a,u] a[0] = u[0]; [a] a[1] = 1;
    [t] t[0] = 8; [u] u[0] = 9;
    [] return 0;
}
"""
    src.write_text(copies)
    for k, expected in [("0", b"0 4 1"), ("1", b"0 0 1")]:
        assert invoke(clc, "run", src, "two", "0", "0", k, "--strict").strip() == expected
    for wrong in (3, 8, 9):
        src.write_text(copies.replace("? 0 : 4", f"? {wrong} : 4"))
        invoke(clc, "check", src, "--strict", error="update-value")

    # A repeated affine expression has a fresh value ID. Reuse disjointness
    # only if its origin and every coefficient agree with the earlier one.
    affine = """intent Offset(a[3]: 0..9, k: 0..1, j: 0..1) -> 0..9 {
    uses []; requires a[k+1] != a[j+1];
    updates a[k+1] = 1; updates a[j+1] = 2; ensures result == 0;
}
proc offset implements Offset {
    [a,k] a[k+1] = 1; [a,j] a[j+1] = 2; [] return 0;
}
"""
    src.write_text(affine)
    invoke(clc, "check", src, "--strict")
    for wrong in ("a[k+1] = 2", "a[j] = 2", "a[2-j] = 2"):
        # All three alternatives can overlap on a legal path.
        src.write_text(affine.replace("a[j+1] = 2", wrong).replace("[a,j] a[k+1]", "[a,k] a[k+1]"))
        invoke(clc, "check", src, "--strict", error="update-overlap")

    # Separate guards can resolve both indices after the read. The last
    # store must not affect a value saved before the guards.
    guarded = """intent Saved(k: 0..1, j: 0..1) -> 0..0 {
    uses []; ensures result == 0;
}
proc saved implements Saved {
    [] var t[2]: 0..9 = 0; [t,k] t[k] = 3; [t,j] var old = t[j]; [t,j] t[j] = 6;
    [k,j] if (k==0 && j==1) { [old] assert old==0; }
    [k,j] if (k==1 && j==1) { [old] assert old==3; }
    [] return 0;
}
"""
    src.write_text(guarded)
    invoke(clc, "check", src, "--strict")
    for wrong in ("old==0", "old==3"):
        src.write_text(guarded.replace(wrong, "old==6"))
        invoke(clc, "check", src, "--strict", error="assertion")

    # Neither recorded index is known to be 0 at entry. The second
    # pass can match either the newest store or its predecessor.
    dynamic = """intent Fill(a[2]: 0..2, k: 0..1) -> 0..0 {
    uses [];
    updates a[0] = 1;
    updates a[1] = 1;
    ensures result == 0;
}
proc fill implements Fill {
    [a,k] a[k] = 1;
    [a,k] a[1-k] = 1;
    [] return 0;
}
"""
    src.write_text(dynamic)
    assert b"(2 symbolic paths)" in invoke(clc, "check", src, "--strict")
    for k in ("0", "1"):
        assert invoke(clc, "run", src, "fill", "0", "2", k, "--strict").strip() == b"0 1 1"
    # Distinct values make it observable which of the two records won.
    varied = dynamic.replace("a[0] = 1;", "a[0] = k;").replace("a[1] = 1;", "a[1] = 1-k;")
    varied = varied.replace("a[k] = 1;", "a[k] = 0;")
    src.write_text(varied)
    assert b"(2 symbolic paths)" in invoke(clc, "check", src, "--strict")
    for k in (0, 1):
        result = invoke(clc, "run", src, "fill", "2", "2", str(k), "--strict")
        assert list(map(int, result.split())) == [0, k, 1-k]
    for text, error in [
        (varied.replace("a[1-k] = 1;", "a[1-k] = 0;"), ":3: update-value a"),
        (varied.replace("a[k] = 0;", "a[k] = 1;"), ":4: update-value a"),
        (dynamic.replace("a[1-k] = 1;", "a[1-k] = 2;"), ":3: update-value a"),
        (dynamic.replace("a[1-k] = 1;", "a[k] = 1;"), ":4: update-index a"),
        (dynamic.replace("a[0] = 1;", "a[0] = 2;").replace("a[1] = 1;", "a[0] = 1;"),
         ":4: update-overlap a"),
    ]:
        src.write_text(text)
        invoke(clc, "check", src, "--strict", error=error)

    clauses = "".join(f"updates a[{i}] = {i}; " for i in range(16))
    stores = "".join(f"[a] a[{i}] = {i}; " for i in reversed(range(16)))
    limit = ("intent Fill(a[17]: 0..16) -> 0..0 { uses []; " + clauses + "ensures result == 0; }"
             "proc fill implements Fill { " + stores + "[] return 0; }")
    src.write_text(limit)
    assert list(map(int, invoke(clc, "run", src, "fill", *(["0"]*17)).split())) == [0, *range(16), 0]
    src.write_text(limit.replace("a[15] = 15;", "a[16] = 15;", 1))
    invoke(clc, "check", src, "--strict", error="update-index")
    src.write_text(limit.replace("ensures", "updates a[16] = 16; ensures"))
    invoke(clc, "check", src, "--strict", error="update-limit")


def check_buffer_calls():
    src = work / "buffer_calls.cl"
    program = """intent Replace(data[2]: 0..9, i: 0..1, other[2]: 0..9) -> 0..9 {
    uses []; requires other[i] == 3; updates data[i] = other[i]; ensures result == data[i];
}
proc replace implements Replace {
    [data,i] var old = data[i];
    [data,i,other] data[i] = other[i];
    [old] return old;
}
intent Pick(data[2]: 0..9) -> 0..9 { uses []; ensures result == data[1]; }
fn pick implements Pick { return [data] = data[1]; }
buffer slots[2];
buffer values[2];
unverified proc change() uses [replace,slots,values] {
    [replace,slots,values] return replace(slots,1,values);
}
unverified proc observe() uses [pick,slots] {
    [pick,slots] return pick(slots);
}
unverified proc main() uses [slots,values,number,arg,change,observe,num] {
    [slots] slots[1] = 7;
    [values,number,arg] values[0] = number(arg(1));
    [values,number,arg] values[1] = number(arg(2));
    [change] var old = change();
    [num,old,observe] num(old*10 + observe());
    [] return 0;
}"""
    src.write_text(program)
    # Keep initialization in main so only calls account for these effects.
    effects = {f["name"]: f for f in json.loads(invoke(clc, "effects", src))["functions"]}
    assert effects["change"]["reads"] == ["slots", "values"] and effects["change"]["writes"] == ["slots"]
    assert effects["observe"]["reads"] == ["slots"] and effects["observe"]["writes"] == []
    (work / "buffer_calls.c").write_bytes(invoke(clc, "emit-c", src, "main"))
    include = str(root / "bootstrap")
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "/I" + include, "buffer_calls.c", "/Febuffer_calls.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "-I", include, "buffer_calls.c", "-o", "buffer_calls.exe")
    assert invoke(work / "buffer_calls.exe", "0", "3") == b"73"
    invoke(work / "buffer_calls.exe", "0", "2", error="precondition")
    # Even the cell the callee never reads must satisfy the input contract.
    invoke(work / "buffer_calls.exe", "10", "3", error="argument-range")
    call = "replace(slots,1,values)"
    for statement in ["var r = " + call + "; [r] return r;",
                      "var r = " + call + "; [replace,slots,values] r = " + call + "; [r] return r;",
                      call + "; [] return 0;"]:
        src.write_text(program.replace("return " + call + ";", statement))
        invoke(clc, "check", src)
    for text, error in [
        (program.replace(call, call + "+0"), "update-context"),
        (program.replace(call, "replace(slots," + call + ",values)"), "update-context"),
        (program.replace("return " + call + ";", "if (" + call + ") { [] return 1; } [] return 0;"),
         "update-context"),
        (program.replace("return " + call + ";", "slots[0] = " + call + "; [] return 0;"), "update-context"),
        (program.replace("return " + call + ";", "slots[" + call + "] = 0; [] return 0;"), "update-context"),
        (program.replace(call, "replace(slots,1,slots)").replace("[replace,slots,values]", "[replace,slots]"),
         "update-alias"),
        (program.replace("buffer values[2]", "buffer values[3]"), "array-length"),
        (program.replace(call, "replace(slots,1,values[0])"), "array-boundary"),
        (program.replace("uses [replace,slots,values]", "uses [replace,values]"), "missing-dependency"),
        (program.replace("[replace,slots,values] return", "[replace,slots] return"), "missing-dependency"),
    ]:
        src.write_text(text)
        invoke(clc, "check", src, error=error)


    # A guard mask still contains all 28 positions. A zero can represent
    # a compile-time separation, including a gap between two local shifts.
    params = ",".join(f"a{i}[1]: 0..7" for i in range(8))
    clauses = " ".join(f"updates a{i}[0] = {i};" for i in range(8))
    stores = " ".join(f"[a{i}] a{i}[0] = {i};" for i in range(8))

    def fill(offsets, expected, error=None):
        variables = sorted(set(re.findall(r"\bv\d\b", ",".join(offsets))))
        declarations = "\n".join(f"    [] var {name} = {int(name[1])};" for name in variables)
        deps = ",".join(["cells", "fill", "input", *variables])
        args = ",".join(f"cells[{value},1]" for value in offsets)
        src.write_text(f"""intent Fill({params}) -> 0..0 {{ uses []; {clauses} ensures result == 0; }}
proc fill implements Fill {{ {stores} [] return 0; }}
buffer cells[8];
unverified proc main() uses [cells,fill,number,arg,num] {{
    [number,arg] var input = number(arg(1));
{declarations}
    [{deps}] var r = fill({args});
    [num,cells] num(cells[7]); [r] return r;
}}""")
        code = invoke(clc, "emit-c", src, "main", error=error)
        if not error:
            assert code.count(b'cl_stop("update-alias")') == expected
            assert code.count(b"sizeof(b_cells)/sizeof(b_cells[0])-1+1") == 8
        return code

    def compile_fill(code):
        (work / "guards.c").write_bytes(code)
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", "/I" + include, "guards.c", "/Feguards.exe")
        else:
            invoke(cc, "-std=c11", "-O2", "-I", include, "guards.c", "-o", "guards.exe")

    dynamic = [f"v{i}" for i in range(7)] + ["input"]
    fixed = [str(i) for i in range(7)] + ["input"]
    for offsets, pairs in ((dynamic, 28), (fixed, 7)):
        compile_fill(fill(offsets, pairs))
        assert invoke(work / "guards.exe", "7") == b"7"
        for conflict in ("0", "3", "6"):
            invoke(work / "guards.exe", conflict, error="update-alias")
        invoke(work / "guards.exe", "8", error="buffer bounds")
    common = ["input-2", "input-1", "input", "1+input", "input+2", "input+3", "4+input", "input+5"]
    compile_fill(fill(common, 0))
    assert invoke(work / "guards.exe", "2") == b"7"
    for bad in ("1", "3"):
        invoke(work / "guards.exe", bad, error="buffer bounds")
    fill([*common[:-1], "input+4"], 1)
    fill([*common[:-1], "5-input"], 7)
    fill([*common[:-1], "input+1048576"], 7)
    fill([*common[:-1], "cells[0]"], 7)
    fill([*fixed[:5], "6", "6", "input"], None, error="update-alias")


def check_literal_order():
    src = work / "literals.cl"
    src.write_text("""unverified proc word() uses [] { [] return "inner"; }
unverified proc show(a,b,c) uses [num] {
    [num,a] num(a); [num,b] num(b); [num,c] num(c); [] return 0;
}
unverified proc main() uses [nargs,num,show,part,word] {
    [nargs] var extra = nargs() > 1;
    [extra] if (extra) { [num] num("branch"); }
    [show,extra] show(extra && "and", !extra || "or", "");
    [show,part] show(part("unpacked",2,4), "pack", "unpacked");
    [show,word] show("left", word(), "right");
    [show,word] show(word(), "left", "last");
    [] return 0;
}
""")
    (work / "literals.c").write_bytes(invoke(clc, "emit-c", src, "main"))
    include = str(root / "bootstrap")
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "/I" + include, "literals.c", "/Feliterals.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "-I", include, "literals.c", "-o", "literals.exe")
    # Only the second run evaluates "branch", "and" and "or". Empty text
    # stays zero. The substring gets the ID for "pack" before the literal.
    exe = work / "literals.exe"
    assert invoke(exe) == b"010" b"221" b"345" b"436"
    assert invoke(exe, "extra") == b"1" b"110" b"554" b"678" b"769"

    # Fill the entire 65,535-node arena. Even the unevaluated arms
    # need distinct, consecutive cells in the generated procedure.
    expr = '"word"'
    for _ in range(15):
        expr = f"({expr}||{expr})"
    program = 'unverified proc main() uses [] { [] return ' + expr + '; }'
    src.write_text(program)
    code = invoke(clc, "emit-c", src, "main")
    assert b"static V l[32768];" in code
    slots = re.findall(rb'cl_literal\(&l\[(\d+)\],"word"\)', code)
    assert list(map(int, slots)) == list(range(32768))
    src.write_text(program.replace("return ", "return !"))
    invoke(clc, "emit-c", src, "main", error="limit expressions")


def check_deep_source():
    # Four spaces at every level used to push this output over the 1 MiB input limit.
    src = work / "deep-source.cl"
    src.write_text("unverified proc test(x) uses [] {" + "[] if(1){" * 48 +
                   "[] x=0;" * 5110 + "}" * 48 + "[] return 0;}")
    graph = invoke(clc, "graph", src)
    source = invoke(clc, "source", src)
    lines = [line for line in source.splitlines() if line.lstrip().startswith(b"[] if")]
    assert [len(line) - len(line.lstrip()) for line in lines] == [
        4 * min(level, 8) + max(0, level - 8) for level in range(1, 49)]
    assert len(source) <= 1024 * 1024
    src.write_bytes(source)
    assert invoke(clc, "graph", src) == graph


def check_depth_and_roundtrip():
    src = work / "depth.cl"
    base = "intent I(x: 0..1) -> 0..1 { uses []; ensures result == x; }"
    # Nested arguments are evaluated in the caller's frame.
    program = [base, "fn ident implements I { return [x] = x; }"]
    for i in range(3):
        prior = f",I{i-1}" if i else ""
        expr, deps = (f"f{i-1}(x)", f",f{i-1}") if i else ("x", "")
        program.append(f"intent I{i}(x: 0..1) -> 0..1 {{ uses [I{prior}]; ensures result == x; }}")
        program.append(f"fn f{i} implements I{i} {{ return [x,ident{deps}] = " +
                       "ident(" * 55 + expr + ")" * 55 + "; }")
    src.write_text("\n".join(program))
    assert int(invoke(clc, "run", src, "f2", "1", "--strict")) == 1
    # Graph traversal and expression binding must not multiply stack depth.
    chain = [base, "fn deep implements I {"]
    prev = "x"
    for i in range(9):
        chain.append(f"let y{i} [{prev}] = " + "0+(" * 54 + prev + ")" * 54 + ";")
        prev = f"y{i}"
    src.write_text("\n".join(chain) + f"return [{prev}] = {prev}; }}")
    assert int(invoke(clc, "run", src, "deep", "1", "--strict")) == 1
    # The loop back-edges, both arms and the call following a short
    # circuit must all survive resumption without executing 1000/0.
    src.write_text("""intent Loop(n: 0..1000) -> 0..1000 {
    uses [];
    ensures result == n;
}
proc nested implements Loop {
    [] var i: 0..1000 = 0;
    [i,n] while (i<n)
        invariant [i,n] i<=n;
        decreases [n,i] n-i;
    {
        [] var j: 0..2 = 0;
        [j] while (j<2)
            invariant [j] j<=2;
            decreases [j] 2-j;
        {
            [j] if (j==0) { [] j=1; } else { [j] j=j+1; }
        }
        [j] assert j==2;
        [i] i=i+1;
    }
    [i] return i;
}
intent Safe(n: 0..1000) -> 0..1000 {
    uses [Loop];
    ensures result == n;
}
fn safe implements Safe {
    return [n,nested] = n==0 || 1000/n>0 ? nested(n) : 1000/n;
}""")
    for n in ("0", "11"):
        assert int(invoke(clc, "run", src, "safe", n, "--strict")) == int(n)
    for text in [
        base + "proc test implements I { [] var if = 0; [x] (if) = x; [if] return if; }",
        """unverified proc return() uses [] { [] return 1; }
unverified proc var() uses [] { [] return 2; }
buffer while[2];
unverified proc main() uses [while,return,var] {
    [] var if = 0;
    [if] (if) = if+2;
    [if,while] (while[0]) = if;
    [return] (return());
    [var] (var());
    [if] if (if) {} else { [while] (while[0]) = 0; }
    [if] while (if) { [if] (if) = if-1; }
    [while] return while[0];
}""",
        "unverified proc return() uses [] { [] return 1; } "
        "unverified proc main() uses [return] { [return] (return()); [] return 0; }",
    ]:
        src.write_text(text)
        graph = invoke(clc, "graph", src)
        src.write_bytes(invoke(clc, "source", src))
        assert invoke(clc, "graph", src) == graph


def check_name_binding():
    src, graph = work / "names.cl", work / "names.json"
    # Check all four published cells at the first and final available rows.
    register = [clc, "run", root / "compiler/core.cl", "registerSymbol"]
    for id_, key, pos in ((1, 1, 1), (512, 53, 2000003), (1024, 65535, 129048577)):
        values = ["0", "0", str(id_ - 1), "0", str(key), str(id_), str(pos)]
        out = invoke(*register, *values, "--strict")
        assert list(map(int, out.split())) == [id_, id_, key, id_, pos]
        if id_ > 1:
            values[0] = "1"
            out = invoke(*register, *values, "--strict")
            assert list(map(int, out.split())) == [0, 1, 0, id_ - 1, 0]
        values[3] = "1"
        invoke(*register, *values, "--strict", error="precondition")

    # The same spelling can denote an intent and a callable or a buffer.
    # In source, identity implements intent 2 despite being function 1.
    program = """intent Twice(x: 0..4) -> 0..8 { uses [cell]; ensures result == x+x; }
intent cell(x: 0..4) -> 0..4 { uses []; ensures result == x; }
fn identity implements cell { return [x] = x; }
fn Twice implements Twice { return [x,identity] = identity(x) + identity(x); }
buffer cell[1];
unverified proc main() uses [Twice,cell] { [Twice,cell] return Twice(cell[0]); }
"""
    src.write_text(program)
    graph.write_bytes(invoke(clc, "graph", src))
    for path in (src, graph):
        assert int(invoke(clc, "run", path, "Twice", "4")) == 8
        ctx = json.loads(invoke(clc, "context", path, "Twice"))
        assert [d["name"] for d in ctx["dependencies"]] == ["identity"]
        ctx = json.loads(invoke(clc, "context", path, "cell"))
        assert ctx["symbol"]["kind"] == "buffer"
        assert [d["name"] for d in ctx["dependents"]] == ["main"]
    invoke(clc, "context", src, "", error="unknown-symbol")
    invoke(clc, "run", graph, "", error="unknown-entry")

    for before, after, code in [
        ("intent cell", "intent Twice", "duplicate"),
        ("proc main", "proc identity", "duplicate"),
        ("implements Twice", "implements cell", "duplicate"),
        ("implements Twice", "implements identity", "unknown-intent"),
        ("uses [cell]", "uses [cell,cell]", "duplicate"),
        ("uses [cell]", "uses [identity]", "missing-dependency"),
    ]:
        src.write_text(program.replace(before, after))
        invoke(clc, "check", src, error=code)
    data = json.loads(graph.read_bytes())
    data["buffers"].append(["cell", 1])
    graph.write_text(json.dumps(data))
    invoke(clc, "check", graph, error="duplicate")


def check_frame_entry():
    def run(name, *args):
        result = invoke(clc, "run", root / "compiler/core.cl", name, *map(str, args), "--strict")
        return list(map(int, result.split()))

    # Entry parameters keep their decoded values. A nested frame copies
    # the argument before validation. Borrowed bases are not scalar data.
    assert run("frameArgument", -2, 0, 7, 0, -2, 3) == [1, -2]
    assert run("frameArgument", 9, 65472, 3, 0, -2, 3) == [1, 3]
    assert run("frameArgument", 0, 64, 4, 0, -2, 3) == [0, 4]
    assert run("frameArgument", 0, 64, 1048576, 1, -2, 3) == [1, 1048576]
    assert run("enterNode", 0, 131071, 8, 999999) == [131071, 8, 1000000]
    assert run("enterNode", 0, 131071, 8, 1000000) == [0, 0, 1000000]

    # countTo visits 6*n+5 nodes. The two paths in limit add 11 and
    # 12 nodes respectively, including the call but not the untaken arm.
    src = work / "meter.cl"
    src.write_text(sample + """
intent Limit(n: 0..1000000000, x: 0..1) -> 0..1000000000 {
    uses [Count]; ensures result == n;
}
proc limit implements Limit {
    [countTo,n,x] return countTo(n) + (x == 0 ? -x : x-1) + 0;
}
""")
    assert int(invoke(clc, "run", src, "limit", "166664", "0", "--strict")) == 166664
    invoke(clc, "run", src, "limit", "166664", "1", "--strict", error="runtime-budget")


def check_local_schedule():
    # Execution uses absolute row IDs in a function-local order table.
    # A full table must finish without needing a 33rd entry.
    def publish(cursor, count, row_id, value, *, error=None):
        # Unused cells need no range check, even on the last step.
        rows = [-(1 << 63)] * 32
        if cursor + 1 < count:
            rows[cursor + 1] = row_id
        args = [cursor, 91, value, count, *rows, 1024]
        out = invoke(clc, "run", root / "compiler/core.cl", "publishPure", *map(str, args), "--strict", error=error)
        if error is None:
            assert list(map(int, out.split())) == [row_id, cursor + 1, value]

    publish(0, 1, 0, -(1 << 63))
    publish(0, 2, 32768, 7)
    publish(30, 32, 32799, (1 << 63) - 1)
    publish(31, 32, 0, 0)
    publish(32, 32, 0, 0, error="precondition PublishPure")
    publish(0, 2, 32767, 7, error="precondition PublishPure")
    publish(0, 2, 32770, 7, error="precondition PublishPure")

    src, graph = work / "schedule.cl", work / "schedule.json"
    # Fill all 32 nodes. The edges run opposite to declaration and expression
    # order, with one callee, one parameter and two references to v0.
    leaves = [f"v{i}" for i in range(30)]
    deps = [leaves[-1], "step", "y", *leaves[-2::-1]]
    lets = "\n".join(f"    let {v} [x] = x+{i};" for i, v in enumerate(leaves))
    # Both branches reuse the last live slot (63) with different bindings.
    names = ["x"] + [f"p{i}" for i in range(1, 63)]
    chain = "\n".join(f"    [{a}] var {b} = {a};" for a, b in zip(names, names[1:]))
    program = f"""intent Fold(x:0..5, y:0..5) -> 436..596 {{
    uses [Step]; ensures result == 31*x + y + 436;
}}
fn fold implements Fold {{
    let total [{','.join(deps)}] = step(v0) + y + {'+'.join(leaves)};
{lets}
    return [total] = total;
}}
intent Step(x:0..5) -> 1..6 {{ uses []; ensures result == x+1; }}
proc step implements Step {{
{chain}
    [p62] if (p62 == 0) {{
        [] var v29 = 1;
        [v29] return v29;
    }} else {{
        [p62] var v29 = p62+1;
        [v29] return v29;
    }}
}}"""
    src.write_text(program)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert invoke(clc, "graph", graph, "--strict") == graph.read_bytes()
    step, fold = json.loads(graph.read_bytes())["functions"]
    assert [step["fn"], fold["fn"]] == ["step", "fold"]
    assert [n["id"] for n in fold["nodes"]] == leaves[::-1] + ["total", "result"]
    assert fold["nodes"][-2]["depends"] == deps
    for path, order in ((src, leaves), (graph, leaves[::-1])):
        ctx = json.loads(invoke(clc, "context", path, "fold", "--strict"))
        assert ctx["waves"] == [order, ["total"], ["result"]]
        assert int(invoke(clc, "run", path, "fold", "0", "5", "--strict")) == 441
        assert int(invoke(clc, "run", path, "fold", "5", "1", "--strict")) == 592

    def assignments(mode):
        code = invoke(clc, mode, src, "fold", "--strict")
        body = code.split(b"f_fold(", 1)[1].split(b"return v", 1)[0]
        return [int(slot) for slot in re.findall(rb"\bv(\d+)\s*=", body)]

    assert assignments("emit-c") == [*range(32, 2, -1), 2, 33]
    assert assignments("emit-parallel") == [*range(3, 33), 2, 33]
    view = json.loads(invoke(clc, "context", src, "step", "v29", "--links", "--strict"))
    left, read_left, right, read_right = view["sites"]
    assert left["writes"] == read_left["reads"] == [65]
    assert right["writes"] == read_right["reads"] == [66]
    for before, after, error in [
        ("v29,step,", "step,", "missing-dependency v29"),
        ("[v29,step", "[x,v29,step", "unused-dependency x"),
        ("let v29 [x] = x+29;", "let v29 [total] = total;", "cycle total"),
        ("let v29", "let v28", "duplicate v28"),
        ("var v29 = p62+1", "var other = p62+1", "unknown-value v29"),
        ("[] var v29", "[] var more = 0; [] var v29", "limit v29"),
    ]:
        src.write_text(program.replace(before, after))
        invoke(clc, "check", src, "--strict", error=error)

    # Reject the 33rd row before names, edges or expressions are consumed.
    # This should work at the final declaration as well as in the first.
    src.write_text(program.replace("return [total] = total;", "let extra [total] = total; return [extra] = extra;"))
    invoke(clc, "emit-c", src, "fold", "--strict", error="limit")
    expanded = json.loads(graph.read_bytes())
    expanded["functions"][-1]["nodes"].append({})
    graph.write_text(json.dumps(expanded))
    invoke(clc, "emit-c", graph, "fold", "--strict", error="limit")

    # The checked transition returns its absolute row plus both updated
    # parameters. Never overwrite another node, including on rejection.
    lines = [str(n) for n in range(1, 33)]
    for owner, used in ((1, 0), (317, 17), (1024, 31), (1024, 32)):
        out = invoke(clc, "run", root / "compiler/core.cl", "node", str(owner), str(used),
                     *lines, "129048577", "--strict")
        expected = lines.copy()
        if used < 32:
            expected[used] = "129048577"
        assert out.decode().split() == [str(32 * owner + used if used < 32 else 0),
                                        str(min(used + 1, 32)), *expected]

    # A split must resolve only against the parameters of its own function.
    # Reuse x in a different position before requesting the dependency graph.
    split = """intent Pick(buf[2]:-1..1, x:-1..1) -> -1..1 { uses []; ensures result == x; }
fn pick implements Pick {
    let tmp [x] = x;
    return [tmp] = tmp;
    proof { split x at 0; }
}
intent Echo(x:-1..1) -> -1..1 { uses []; ensures result == x; }
fn echo implements Echo { return [x] = x; }
"""
    src.write_text(split)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    for path in (src, graph):
        view = json.loads(invoke(clc, "context", path, "pick", "x", "--links", "--strict"))
        assert view["sites"][-1]["kind"] == "split" and view["sites"][-1]["reads"] == [2]
    for name in ("tmp", "buf", "missing"):
        src.write_text(split.replace("split x at", f"split {name} at"))
        invoke(clc, "check", src, "--strict", error=f"invalid-proof {name}")


def check_dependency_lists():
    # A call and each buffer need independent entries in uses and at
    # each site. Alternate 9, 8 and 10 names in different orders.
    src, graph = work / "edges.cl", work / "edges.json"
    buffers = [f"b{i}" for i in range(9)]
    uses = buffers[::-1] + ["one"]
    sites = [buffers[:8] + ["one"], buffers[7::-1], ["one"] + buffers]
    lines = [f"buffer {b}[1];" for b in buffers + ["spare"]]
    lines.append("unverified proc one() uses [] { [] return 1; }")
    lines.append(f"unverified proc main() uses [{','.join(uses)}] {{")
    for deps, action in zip(sites, ["b0[0] =", "b0[0] =", "return"]):
        expr = "+".join("one()" if b == "one" else f"{b}[0]" for b in reversed(deps))
        lines.append(f"    [{','.join(deps)}] {action} {expr};")
    src.write_text("\n".join(lines + ["}"]))
    baseline = invoke(clc, "graph", src)
    graph.write_bytes(baseline)
    assert invoke(clc, "graph", graph) == baseline
    doc = json.loads(baseline)
    main = doc["procedures"][-1]
    lists = [main["uses"]] + [stmt[0] for stmt in main["body"]]
    declared = [uses, *sites]
    assert lists == declared

    # Mutate only one list in the graph, leaving all expressions intact.
    for index, changed, error in [
        (0, uses[:-1], "missing-dependency one"),
        (1, sites[0][:-1], "missing-dependency one"),
        (3, sites[2][1:], "missing-dependency one"),
        (1, buffers[:8] + ["b0"], "duplicate b0"),
        (0, uses[:-1] + ["b0"], "duplicate b0"),
        (2, sites[1] + ["b8"], "unused-dependency b8"),
        (0, uses + ["spare"], "unused-dependency spare"),
        (0, uses[:8] + ["first", uses[8], "second", uses[9]], "unused-dependency first"),
        (1, ["first", *sites[0], "second"], "unused-dependency first"),
    ]:
        lists[index][:] = changed
        graph.write_text(json.dumps(doc))
        invoke(clc, "check", graph, error=error)
        lists[index][:] = declared[index]

    # Traversal starts at the return, so the previous query for y left a
    # later position in the index. It cannot satisfy the earlier list.
    earlier = """intent F(x:0..1,g:0..1,h:0..1,m:0..1,n:0..1,o:0..1,z:0..1,y:0..1)->0..16 {
        uses []; ensures result==(x+g+h+m+n+o+z+y)*2;
    }
    fn f implements F {
        let p []=0; let q []=0;
        let a [x,g,h,m,n,o,z,p,q]=x+g+h+m+n+o+z+p+q+y;
        return [a,x,g,h,m,n,o,z,y]=a+x+g+h+m+n+o+z+y;
    }"""
    src.write_text(earlier)
    invoke(clc, "check", src, error="missing-dependency y")
    src.write_text(earlier.replace("p,q]", "p,q,y]"))
    invoke(clc, "check", src, "--strict")

    # 255 * (127 + 65 + 65) = 65535, including the three terminators
    # per procedure. Check both a long and an empty final list.
    names = [f"f{i}" for i in range(126)]
    left, right = names[:63], names[63:]

    def chain(group, value):
        return "(".join(group + [value]) + ")" * len(group)

    tail = f"[{','.join(right)},v] return {chain(right, 'v')}; }}"
    body = (f" uses [{','.join(names)}] {{ "
            f"[{','.join(left)},t] var v={chain(left, 't')}; " + tail)
    full = "\n".join(f"unverified proc f{i}(t)" + body for i in range(255))
    src.write_text(full)
    invoke(clc, "check", src)
    # Keep all 65535 slots occupied. Only the name at the very last
    # real position becomes unused, immediately before the sentinel.
    src.write_text(full[:-len(tail)] + tail.replace("(v)", "(0)"))
    invoke(clc, "check", src, error="unused-dependency v")
    src.write_text(full + "\nunverified proc extra() uses [] { [] return 0; }")
    invoke(clc, "check", src, error="limit")
    src.write_text(full[:-len(tail)] + f"[{','.join(right)}] {chain(right, '0')}; [] return 0; }}")
    invoke(clc, "check", src)


def check_expression_capacity():
    src, graph = work / "expressions.cl", work / "expressions.json"

    # Both inner calls have eight arguments in different orders. The first
    # branch reaches height 64 (two calls, 61 negations and a literal).
    # Appending the shallower siblings must preserve that maximum.
    branch = "-(" * 61 + "1" + ")" * 61
    nested = """intent Pick(a:-1..8,b:-1..8,c:-1..8,d:-1..8,e:-1..8,f:-1..8,g:-1..8,h:-1..8) -> -1..8 {
    uses []; ensures result == a;
}
fn pick implements Pick { return [a] = a; }
intent Outer() -> -1..8 { uses [Pick]; ensures result == -1; }
fn outer implements Outer {
    return [pick] = pick(pick(EXPR,2,3,4,5,6,7,8),2,3,4,5,6,7,pick(8,7,6,5,4,3,2,1));
}""".replace("EXPR", branch)
    src.write_text(nested)
    encoded = invoke(clc, "graph", src, "--strict")
    data = json.loads(encoded)
    outer = data["functions"][-1]["nodes"][-1]["expr"]
    deep = 1
    for _ in range(61):
        deep = ["-", deep]
    assert outer == ["call", "pick", ["call", "pick", deep, *range(2, 9)],
                     *range(2, 8), ["call", "pick", *range(8, 0, -1)]]
    graph.write_bytes(encoded)
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == encoded
    assert int(invoke(clc, "run", src, "outer", "--strict")) == -1

    outer[-1].append(9)
    graph.write_text(json.dumps(data))
    src.write_text(nested.replace("2,1)", "2,1,9)"))
    for path in (src, graph):
        invoke(clc, "check", path, "--strict", error="arity too many arguments")
    outer[-1].pop()
    outer[2][2] = ["-", deep]
    graph.write_text(json.dumps(data))
    src.write_text(nested.replace(branch, f"-({branch})"))
    for path in (src, graph):
        invoke(clc, "check", path, "--strict", error="limit expression height")

    # Both branches can nest. Equally strong binary operators group
    # left, while quoted punctuation remains an ordinary string.
    src.write_text("""intent Mix(x: 0..2) -> 1..3 {
    uses []; ensures result == 3-x;
}
fn mix implements Mix {
    return [x] = x==0 || x==1 && x>0 ?
        x==0 ? 9-2*2-2 : 8/2/2 :
        #""==0 ? #"?" : #"?:";
}""")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    expr = json.loads(graph.read_bytes())["functions"][0]["nodes"][0]["expr"]
    assert expr == [
        "?:", ["||", ["==", "x", 0], ["&&", ["==", "x", 1], [">", "x", 0]]],
        ["?:", ["==", "x", 0], ["-", ["-", 9, ["*", 2, 2]], 2], ["/", ["/", 8, 2], 2]],
        ["?:", ["==", ["#", ["text", ""]], 0], ["#", ["text", "?"]], ["#", ["text", "?:"]]]]
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()

    # The next token distinguishes an assertion from a write to a
    # scalar or array named assert. Both readers must agree.
    src.write_text("""intent Mark(x: 0..1) -> 0..1 { uses []; ensures result == x; }
proc mark implements Mark {
    [x] var assert = x;
    [x] assert = x;
    [assert,x] assert assert == x;
    [assert] return assert;
}
intent Update(assert[1]: 0..1) -> 0..1 { uses []; updates assert[0] = 1; ensures result == 1; }
proc update implements Update {
    [assert] assert[0] = 1;
    [assert] return assert[0];
}""")
    encoded = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(encoded)
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == encoded
    assert int(invoke(clc, "run", graph, "mark", "1", "--strict")) == 1

    # The ternary node belongs to the '?' token, before either arm.
    src.write_text("""intent A(x:0..1) -> 0..1 { uses []; ensures result == x; }
fn a implements A {
    return [x] = x
        ?
        1 : 0;
}""")
    invoke(clc, "check", src, "--strict", error=":4: type ?:")

    # A balanced sum of n zeros has 2*n-1 nodes. Adding x and the
    # postcondition brings each identity to 2*n+4, well below the
    # per-path proof limit even when all sixteen share one syntax table.
    def zeros(n):
        if n == 1:
            return "0"
        return f"({zeros(n//2)}+{zeros(n-n//2)})"

    # 15*8192 + 8174 + 17 = 131071. In postorder the final call owns
    # node 131071, so its eighth operand occupies child[1048575].
    trees = [zeros(4094)] * 15 + [zeros(4085)]
    extra = "".join(f"{name}:0..10," for name in "abcdefg")
    program = "".join(
        f"intent I{i}({extra if i == 15 else ''}x:0..20) -> 0..20 {{ uses []; ensures result == x; }}\n"
        f"fn f{i} implements I{i} {{ return [x] = x+{tree}; }}\n"
        for i, tree in enumerate(trees)
    ) + """intent Last(x:0..10) -> 0..20 { uses [I15]; ensures result == x+x; }
fn last implements Last { return [x,f15] = f15(0,1,2,3,4,5,6,x - -x); }
"""
    src.write_text(program)
    assert b"VERIFIED last implements Last" in invoke(clc, "check", src, "--strict")
    encoded = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(encoded)
    assert invoke(clc, "graph", graph, "--strict") == encoded
    for path in (src, graph):
        assert int(invoke(clc, "run", path, "last", "7", "--strict")) == 14
        context = json.loads(invoke(clc, "context", path, "last", "x", "--links", "--strict"))
        call = context["sites"][-1]["links"]["nodes"][-1]
        assert call["id"] == 131071 and call["callee"] == "f15"
        assert call["inputs"] == [*range(131060, 131067), 131070]

    # A single unary negation adds one node without changing the result.
    src.write_text(program.replace("f15(0,", "f15(-(0),"))
    graph.write_bytes(encoded.replace(b'["call","f15",0', b'["call","f15",["-",0]'))
    for path in (src, graph):
        invoke(clc, "check", path, "--strict", error="limit expressions")

    # An abandoned three-arm query must not leave a large expression ID
    # among the symbolic rows consumed by the next two-arm query.
    src.write_text(program.split("intent I13(")[0] + """
intent Probe(x:0..1, y:0..1, z:0..1) -> 0..1 {
    uses [];
    requires (x>=0 || y>=0 || z>=0) && (z==x || z==y);
    ensures result==z;
}
fn probe implements Probe { return [z] = z; }
""")
    assert int(invoke(clc, "run", src, "probe", "0", "1", "1", "--strict")) == 1


def check_statement_capacity():
    src, graph = work / "statements.cl", work / "statements.json"
    # Keep each path inside its separate proof row budget. The last
    # assertion jumps to row 16383, where the call writes two cells.
    def padding(i, count):
        return (f"intent Pad{i}() -> 0..0 {{ uses []; ensures result == 0; }}\n"
                f"proc pad{i} implements Pad{i} {{ " + "[] assert 0<1;\n" * (count - 1) + "[] return 0; }\n")

    tail = (root / "examples/segments.cl").read_text(encoding="utf-8")
    tail = tail.replace("[copyPair,data,to,from] return", "[] assert 0<1;\n    [copyPair,data,to,from] return")
    program = "".join(padding(i, n) for i, n in enumerate([4095, 4094, 4094, 4094])) + tail
    src.write_text(program)
    encoded = invoke(clc, "graph", src, "--strict")
    graph.write_bytes(encoded)
    model = json.loads(encoded)
    assert sum(len(f["body"]) for f in model["functions"]) == 16383
    result = invoke(clc, "emit-c", src, "movePair", "--strict")
    assert result == invoke(clc, "emit-c", graph, "movePair", "--strict")
    for path in (src, graph):
        args = ("1", "2", "3", "4", "5", "6", "0", "3")
        assert invoke(clc, "run", path, "movePair", *args, "--strict").strip() == b"1 4 5 3 4 5 6"
    # Both readers reject before writing any C. Keep all later indices legal.
    src.write_text(program.replace("[] return 0;", "[] assert 0<1; [] return 0;", 1))
    model["functions"][0]["body"].insert(0, [[], "assert", ["<", 0, 1]])
    graph.write_text(json.dumps(model, separators=(",", ":")))
    for path in (src, graph):
        invoke(clc, "emit-c", path, "movePair", "--strict", error="limit")

    # The last raw statement needs an actual dynamic overlap guard.
    padding_text = "".join(padding(i, n) for i, n in enumerate([4094, 4094, 4094, 4095]))
    src.write_text(padding_text + tail.split("intent MovePair")[0] + """buffer data[5];
unverified proc main() uses [number,arg,data,copyPair] {
    [number,arg] var x = number(arg(1));
    [data,x,copyPair] return copyPair(data[x,2],data[0,2]);
}
""")
    code = invoke(clc, "emit-c", src, "main")
    assert code.count(b'cl_stop("update-alias")') == 1

    # Scopes can reuse a physical local slot, never a graph binding ID.
    block = "".join(f"[] var val{i} = {i};" for i in range(60))
    src.write_text("unverified proc main() uses [] { " + ("[] if(1) { " + block + " }\n")*268 +
                   "[] return 0; }\n")
    context = json.loads(invoke(clc, "context", src, "main", "--locals"))
    assert len(context["bindings"]) == 16080 and len(context["sites"]) == 16349
    assert all(b["id"] == i+1 and b["name"] == f"val{i%60}" and b["location"]["line"] == i//60+1
               for i, b in enumerate(context["bindings"]))

    # The eighth parameter of signature 1024 uses descriptor 24583.
    prefix = "".join(f"intent I{i}() -> 0..0 {{ uses []; ensures result == 0; }}\n"
                     f"fn f{i} implements I{i} {{ return [] = 0; }}\n" for i in range(1023))
    last = """intent End(a:0..1,b:0..1,c:0..1,d:0..1,e:0..1,f:0..1,x:0..9,box[2]:0..9) -> 0..9 {
    uses []; updates box[0] = x; ensures result == box[1];
}
proc last implements End {
    [box] var old = box[1];
    [box,x] box[0] = x;
    [old] return old;
}
"""
    src.write_text(prefix + last)
    assert invoke(clc, "run", src, "last", *(["0"]*6), "8", "3", "5", "--strict").strip() == b"5 8 5"
    src.write_text(prefix + last.replace("updates box", "updates missing"))
    invoke(clc, "check", src, "--strict", error="update-parameter")


def check_tables():
    def forward(i, target):
        return (f"intent I{i}(v: 0..1) -> 0..1 {{ uses [I{target}]; ensures result == v; }} "
                f"proc f{i} implements I{i} {{ [v,f{target}] return 0 + (0 + f{target}(v)); }}")

    # Forward references force a single traversal to visit all 1024 frames.
    declarations = [forward(i, i+1) for i in range(1023)]
    declarations.append("""intent I1023(v: 0..1) -> 0..1 { uses []; ensures result == v; }
proc f1023 implements I1023 {
    [] var a[1024]: 0..1 = 0;
    [a,v] a[1023] = v;
    [a] return a[1023];
}""")
    src = work / "table.cl"
    chain = "\n".join(declarations)
    src.write_text(chain)
    invoke(clc, "check", src, "--strict")
    names = [row["fn"] for row in json.loads(invoke(clc, "contracts", src, "--strict"))["contracts"]]
    assert names == sorted(f"f{i}" for i in range(1024))
    ctx = json.loads(invoke(clc, "context", src, "f0", "--strict"))
    assert ctx["directEffects"]["peakCells"] == 1024
    assert invoke(clc, "run", src, "f0", "1", "--strict").strip() == b"1"
    (work / "table.c").write_bytes(invoke(clc, "emit-c", src, "f0", "--strict"))
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "/Od", "table.c", "/Fetable.exe")
    else:
        invoke(cc, "-std=c11", "-O0", "table.c", "-o", "table.exe")
    assert invoke(work / "table.exe", "1").strip() == b"1"
    # Reverse the declarations so every child is already complete, then
    # repeat in one deep descent. Every local frame reaches its 1024-cell cap.
    frames = [decl.replace("{ [v,f", "{ [] var scratch[1024]: 0..1 = 0; [v,f") for decl in declarations]
    for order in (frames, frames[::-1]):
        src.write_text("\n".join(order))
        effects = json.loads(invoke(clc, "effects", src, "--strict"))["functions"]
        assert len(effects) == 1024
        for i, row in enumerate(reversed(effects)):
            assert row["name"] == f"f{i}" and row["localCells"] == 1024
            assert row["peakCells"] == (1024-i) * 1024
    src.write_text("\n".join(declarations[:-1] + [forward(1023, 0)]))
    invoke(clc, "check", src, "--strict", error="cycle")
    src.write_text(chain + "\nintent Z() -> 0..0 { uses []; ensures result == 0; } fn z implements Z { return [] = 0; }")
    invoke(clc, "check", src, error="limit")

    # Reborrow the root's first local cell and the last entry cell. Keep
    # both absolute addresses live through 1024 frames and a full last frame.
    swaps = ["""intent I0(data[1024]: 0..9, n: 0..512) -> -5..4 {
    uses [I1]; requires n == 512; updates data[1023] = 5; ensures result == data[1023] - 5;
}
proc f0 implements I0 {
    [n] var a[n]: 0..9 = 0;
    [a] a[0] = 5;
    [a,data,f1] var old = f1(a,data[512,512]);
    [a,old] return a[0] - old;
}
intent I1(x[512]: 0..9, y[512]: 0..9) -> 0..9 {
    uses [I2]; updates x[0] = y[511]; updates y[511] = x[0]; ensures result == x[0];
}
proc f1 implements I1 { [x,y,f2] return f2(x[0,1],y[511,1]); }"""]
    for i in range(2, 1023):
        swaps.append(f"""intent I{i}(x[1]: 0..9, y[1]: 0..9) -> 0..9 {{
    uses [I{i+1}]; updates x[0] = y[0]; updates y[0] = x[0]; ensures result == x[0];
}}
proc f{i} implements I{i} {{ [x,y,f{i+1}] return f{i+1}(x,y); }}""")
    swaps.append("""intent I1023(x[1]: 0..9, y[1]: 0..9) -> 0..9 {
    uses []; updates x[0] = y[0]; updates y[0] = x[0]; ensures result == x[0];
}
proc f1023 implements I1023 {
    [] var own[1024]: 0..9 = 0;
    [own,x] own[0] = x[0];
    [own,y] own[1023] = y[0];
    [x,own] x[0] = own[1023];
    [y,own] y[0] = own[0];
    [own] return own[0];
}""")
    src.write_text("\n".join(swaps))
    prefix = ["1"] * 1023
    out = invoke(clc, "run", src, "f0", *prefix, "8", "512", "--strict")
    assert out.decode().split() == ["3", *prefix, "5"]

    # Last signature, last parameter, final node and deepest scalar frame.
    slots = [f"a{i}" for i in range(8)]
    args = ",".join(f"{a}: 0..1" for a in slots)
    path = declarations[:-1]
    path[-1] = path[-1].replace("f1023(v)", "f1023(0,0,0,0,0,0,0,v)")
    names = ["a7"] + [f"v{i}" for i in range(31)]
    lets = " ".join(f"let {b} [{a}] = {a};" for a, b in zip(names, names[1:]))
    path.append(f"intent I1023({args}) -> 0..1 {{ uses []; ensures result == a7; }} "
                f"fn f1023 implements I1023 {{ {lets} return [v30] = v30; }}")
    src.write_text("\n".join(path))
    assert invoke(clc, "run", src, "f0", "1", "--strict").strip() == b"1"
    links = json.loads(invoke(clc, "context", src, "f1022", "--links", "--strict"))
    nodes = links["sites"][-1]["links"]["nodes"]
    assert [p["name"] for n in nodes if n["op"] == "call" for p in n["parameters"]] == slots

    # One site can name every procedure, including itself. Only inspect
    # this cyclic graph. The reachable closure must visit each owner once.
    names = [f"p{i}" for i in range(1024)]
    calls = [f"{name}()" for name in names]
    while len(calls) > 1:
        calls = [f"({a}+{b})" for a, b in zip(calls[::2], calls[1::2])]
    deps = ",".join(names)
    src.write_text("\n".join([f"unverified proc {name}() uses [] {{ [] return 0; }}" for name in names[:-1]]
                             + [f"unverified proc p1023() uses [{deps}] {{ [{deps}] return {calls[0]}; }}"]))
    ctx = json.loads(invoke(clc, "context", src, "p1023"))
    assert ctx["reachableEffects"]["exemptions"] == names
    site = json.loads(invoke(clc, "context", src, "p1023", "--links"))["sites"][0]
    assert site["calls"] == names

    # Adjacent names share a row. A repeated call stays in the operand
    # graph but never displaces the first occurrence in the site summary.
    # A filtered-out site must clear all flags before the next site.
    callees = [f"callee{i}" for i in range(64)] + ["nargs"]
    order = callees[::-1] + callees + callees[::-1]
    def tree(items):
        if len(items) == 1:
            return items[0] + "()"
        middle = len(items) // 2
        return f"({tree(items[:middle])}+{tree(items[middle:])})"

    uses = ",".join(callees)
    prefix = [f"unverified proc {name}() uses [] {{ [] return 0; }}" for name in callees[:-1]]
    src.write_text("\n".join(prefix + [f"""unverified proc traceMain(y) uses [{uses}] {{
    [{uses}] var x = {tree(callees)};
    [x,y,{uses}] return x + y + {tree(order)};
}}"""]))
    all_sites = json.loads(invoke(clc, "context", src, "traceMain", "--links"))["sites"]
    chosen = json.loads(invoke(clc, "context", src, "traceMain", "y", "--links"))["sites"]
    assert chosen == [all_sites[1]]
    assert all_sites[0]["calls"] == callees and chosen[0]["calls"] == callees[::-1]
    assert [n["callee"] for n in chosen[0]["links"]["nodes"] if n["op"] == "call"] == order

    # The first 32 names fill a row. The last row lacks its high bit.
    # A duplicate preserves the next slot and the count even at capacity.
    def mark(key, flags, mask):
        out = invoke(clc, "run", root / "compiler/core.cl", "traceCall", str(flags), str(mask),
                     "1055", "91", str(key), "1056", "--strict")
        return list(map(int, out.split()))

    full = (1 << 32) - 1
    for key in (1, 32, 33, 65504, 65535):
        mask = 1 << ((key - 1) % 32)
        assert mark(key, full - mask, mask) == [0, full, 1056, key]
        assert mark(key, full, mask) == [1, full, 1055, 91]
    invoke(clc, "run", root / "compiler/core.cl", "traceCall", "0", "2147483648", "0", "0", "65535", "1",
           "--strict", error="precondition")

    # Call targets share a table with buffer bindings. The last 512
    # function IDs are valid even in the argument of another raw call.
    rows = range(512, 1025)
    names = ",".join(f"f{i}" for i in rows)
    calls = "".join(f"[num,f{i}] num(f{i}());" for i in rows)
    nested = f"unverified proc main() uses [num,{names}] {{ {calls} [] return 0; }}\n"
    nested += "\n".join(f"unverified proc f{i}() uses [] {{ [] return {i}; }}" for i in range(2, 1025))
    src.write_text(nested)
    raw = invoke(clc, "emit-c", src, "main")
    src.write_bytes(invoke(clc, "graph", src))
    assert invoke(clc, "emit-c", src, "main") == raw
    (work / "nested_ids.c").write_bytes(raw)
    include = str(root / "bootstrap")
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "/I" + include, "nested_ids.c", "/Fenested_ids.exe")
    else:
        invoke(cc, "-std=c11", "-I" + include, "nested_ids.c", "-o", "nested_ids.exe")
    assert invoke(work / "nested_ids.exe") == "".join(map(str, rows)).encode()

    # Function 1024 writes buffer 512 and reads all buffers at one site.
    # Balance the sum to stay below the expression height limit.
    names = [f"b{i}" for i in range(512)]
    terms = [f"{name}[0]" for name in names]
    while len(terms) > 1:
        terms = [f"({a}+{b})" for a, b in zip(terms[::2], terms[1::2])]
    deps = ",".join(names)
    mixed = "\n".join(declarations[1:] + [f"buffer {name}[1];" for name in names] + [
        f"unverified proc main() uses [{deps}] {{ [b511] b511[0] = 1; [{deps}] return {terms[0]}; }}"])
    src.write_text(mixed)
    baseline = invoke(clc, "effects", src)
    effects = json.loads(baseline)["functions"]
    assert len(effects) == 1024 and effects[-1]["reads"] == names and effects[-1]["writes"] == ["b511"]
    src.write_bytes(invoke(clc, "graph", src))
    assert invoke(clc, "effects", src) == baseline
    view = json.loads(invoke(clc, "context", src, "main", "b511"))
    store, read = view["sites"]
    assert view["matches"] == store["writes"] == [512]
    assert read["reads"] == list(range(1, 513))
    listing = json.loads(invoke(clc, "context", src, "--locals"))["functions"]
    assert len(listing) == 1024 and listing[-1]["function"] == "main"
    assert listing[-1]["bindings"] == view["bindings"] and listing[-1]["sites"] == view["sites"]
    src.write_text(mixed + "\nbuffer excess[1];")
    invoke(clc, "check", src, error="limit")
    src.write_text(mixed + "\nunverified proc oneTooMany() uses [] { [] return 0; }")
    invoke(clc, "check", src, error="limit")


def check_dimensions():
    src, ir = work / "dimension.cl", work / "dimension.json"
    base = (root / "examples/dimensions.cl").read_text(encoding="utf-8")
    text = base + """
intent Frequency(n: 1..2 @Second) -> 0..1 @1/Second { uses []; ensures result == 1 / n; }
fn frequency implements Frequency { return [n] = 1 / n; }
intent Product(a: 0..2 @Z, b: 0..3 @A) -> 0..6 @Z*A { uses []; ensures result == a * b; }
fn product implements Product { return [a,b] = a * b; }
"""
    src.write_text(text)
    ir.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert b'"A*Z"' in ir.read_bytes()
    for name, inputs, answer in [("speed", ("15", "3"), 5), ("distanceFor", ("5", "3"), 15),
                                 ("area", ("9", "8"), 72), ("frequency", ("1",), 1)]:
        assert int(invoke(clc, "run", ir, name, *inputs, "--strict")) == answer
    src.write_bytes(invoke(clc, "source", ir))
    assert invoke(clc, "graph", src) == ir.read_bytes()
    for bad in [base.replace("0..100 @Meter*Meter", "0..100 @Meter"),
                base.replace("0..1000 @Meter/Second", "0..1000 @Second/Meter"),
                base.replace("rate * duration", "rate / duration")]:
        src.write_text(bad)
        invoke(clc, "check", src, error="unit-mismatch")
    src.write_text(base.replace("Meter*Meter", "*".join(["Meter"] * 17)))
    invoke(clc, "check", src, error="unit-limit")
    data = json.loads(ir.read_bytes())
    data["functions"][0]["output"][2] = "Meter//Second"
    ir.write_text(json.dumps(data))
    invoke(clc, "check", ir, error="unit")

    # The marker can adapt to an expected type. A plain integer of
    # the same value cannot. Check both operand orders and both readers.
    typed = """intent Label(flag: 0..1, x: 0..5 @Item) -> 0..5 @Item {
    uses []; ensures result == (flag == 1 ? x : 0);
}
fn label implements Label { return [flag,x] = flag == 1 ? x : 0; }
"""
    src.write_text(typed)
    ir.write_bytes(invoke(clc, "graph", src, "--strict"))
    for condition, expected in (("0", b"0"), ("1", b"4")):
        assert invoke(clc, "run", ir, "label", condition, "4", "--strict").strip() == expected
    for expr in ("flag == 1 ? x : flag", "flag == 1 ? flag : x", "flag + x", "x % flag"):
        src.write_text(typed.replace("= flag == 1 ? x : 0;", f"= {expr};"))
        invoke(clc, "emit-c", src, "label", "--strict", error="unit-mismatch")
    data = json.loads(ir.read_bytes())
    data["functions"][0]["nodes"][0]["expr"][-1] = "flag"
    ir.write_text(json.dumps(data))
    invoke(clc, "emit-c", ir, "label", "--strict", error="unit-mismatch")

    # Cancellation precedes the 16-factor limit. Division must invert
    # every factor on the right, including an initial reciprocal.
    def product(left, op, right, unit, error=None):
        src.write_text(f"""intent Mix(a: 1..1 @{left}, b: 1..1 @{right}) -> 1..1{unit} {{
    uses []; ensures result == 1;
}}
fn mix implements Mix {{ return [a,b] = a {op} b; }}
""")
        if error:
            invoke(clc, "emit-c", src, "mix", "--strict", error=error)
            return
        ir.write_bytes(invoke(clc, "graph", src, "--strict"))
        assert invoke(clc, "run", ir, "mix", "1", "1", "--strict").strip() == b"1"
        src.write_bytes(invoke(clc, "source", ir, "--strict"))
        assert invoke(clc, "graph", src, "--strict") == ir.read_bytes()

    full = "*".join(["A"] * 16)
    reciprocal = "1" + "/A" * 16
    longest = "_" + "9" * 62
    # Sixteen maximum names in a pure denominator need 1 + 16 * 64 bytes.
    denominator = "1" + ("/" + longest) * 16
    product(denominator, "*", longest, " @" + denominator[:-64])
    product("string", "*", "Time", " @Time*string")
    product(longest + "/B", "*", "B", " @" + longest)
    product(longest + "*B", "/", "B", " @" + longest)
    product("1/" + longest, "*", longest, "")
    template = json.loads(ir.read_bytes())
    for malformed, reason in (("", "unit "), ("1/", "unit "), ("A/", "unit "), ("A**B", "unit "),
                              ("A/1", "unit "), ("A-B", "unit "), (longest + "a", "unit-limit"),
                              ('M"Q', "unit "), ("M\\Q", "unit "), ("M\nQ", "unit "), ("$string", "unit ")):
        template["functions"][0]["inputs"][0][1][2] = malformed
        ir.write_text(json.dumps(template))
        invoke(clc, "emit-c", ir, "mix", "--strict", error=reason)
    product("1/A/B", "/", "1/B/C", " @C/A")
    product("A/B", "/", "A/B", "")
    # Move both a cancelled row and a negative row before reusing them.
    product("Z/Z/Y/Y*B*Y*Z", "*", "A", " @A*B*Z/Y")
    # Fill all 32 slots in descending groups before enforcing the output limit.
    high = "*".join(f"Z{i:02d}" for i in reversed(range(16)))
    low = "*".join(f"A{i:02d}" for i in reversed(range(16)))
    product(high, "*", low, "", "unit-limit")
    # The first eight insertions grow the table to 24. Eight cancellations
    # then bring the number of surviving factors back to the legal limit.
    added = "*".join(f"A{i:02d}" for i in range(8, 16))
    removed = "".join(f"/Z{i:02d}" for i in range(8))
    kept = "*".join(f"Z{i:02d}" for i in range(8, 16))
    product(high, "*", added + removed, f" @{added}*{kept}")
    product(full, "*", reciprocal, "")
    product(full, "/", "A", " @" + "*".join(["A"] * 15))
    product("*".join(["A"] * 15), "*", "B", " @" + "*".join(["A"] * 15 + ["B"]))
    product(full, "*", "B", "", "unit-limit")
    product(full, "*", full, "", "unit-limit")
    product(reciprocal, "/", full, "", "unit-limit")


def check_lengths():
    src = work / "length.cl"
    text = (root / "examples/length.cl").read_text(encoding="utf-8")
    src.write_text(text)
    graph = work / "length.json"
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for n, i, expected in [(0, 0, 0), (1, 0, -4), (1, 1, 0), (64, 63, -4)]:
        assert int(invoke(clc, "run", src, "readBack", str(n), str(i), "-4", "--strict")) == expected
    for old, new, err in [
        ("index >= n", "index > n", "index-range"),
        ("[n] var data[n]", "[] var data[n]", "missing-dependency"),
        ("[n] var data[n]", "[item] var data[item]", "array-size"),
        ("[n] var data[n]", "[other] var data[other]", "unknown-value"),
        ("0..64,", "0..1025,", "array-size"),
        ("0..64,", "0..64 @Money,", "index-unit"),
    ]:
        src.write_text(text.replace(old, new))
        invoke(clc, "emit-module", src, "readBack", "--strict", error=err)

    # The declaration uses the scalar upper bound, and retains the order
    # of diagnostics even when a parameter violates more than one rule.
    lengths = """intent Size(n: 0..1024 @Slot) -> 0..0 { uses []; ensures result == 0; }
proc size implements Size { [n] var cells[n @Slot]: 0..1 = 0; [] return 0; }"""
    for domain in ("0..1024 @Slot", "0..1", "1..1 @Slot"):
        src.write_text(lengths.replace("0..1024 @Slot", domain))
        invoke(clc, "check", src, "--strict")
    for decl, reason in [("n: 0..0 @Other", "array-size"), ("n: 0..1 @Other", "index-unit"),
                         ("n[1]: -1..1025 @Other", "array-length")]:
        src.write_text(lengths.replace("n: 0..1024 @Slot", decl))
        invoke(clc, "check", src, "--strict", error=reason + " n")

    # A dynamic length may refer to the last parameter, never to a
    # local name in the same scope. Missing edges take precedence.
    last = ", ".join([f"a{j}: 0..0" for j in range(7)] + ["n: 0..1024 @Slot"])
    eighth = lengths.replace("n: 0..1024 @Slot", last)
    src.write_text(eighth)
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert invoke(clc, "emit-c", src, "size", "--strict") == invoke(clc, "emit-c", graph, "size", "--strict")
    src.write_text(eighth.replace("n: 0..1024 @Slot", "n[1]: 0..1"))
    invoke(clc, "check", src, "--strict", error="array-length n")
    for edge, reason in [("[m]", "unknown-value m"), ("[]", "missing-dependency m")]:
        src.write_text(lengths.replace("[n] var cells[n", "[] var m = 1; " + edge + " var cells[m"))
        invoke(clc, "check", src, "--strict", error=reason)


def check_assertions():
    src = work / "assert.cl"
    original = "[i] return i;"
    proved = sample.replace(original, "[n,i] assert i == n; " + original)
    src.write_text(proved)
    graph = work / "assert.json"
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert b'"assert"' in graph.read_bytes()
    assert b"assert" in invoke(clc, "source", graph, "--strict")
    assert invoke(clc, "emit-c", graph, "store", "--strict") == invoke(
        clc, "emit-c", root / "examples/count.cl", "store", "--strict")
    assert invoke(clc, "run", src, "store", "7", "3").strip() == b"7"
    for text, err in [
        (proved.replace("assert i == n", "assert i < n"), "assertion"),
        (proved.replace("[n,i] assert", "[i] assert"), "missing-dependency"),
        (proved.replace("assert i == n", "assert n - i"), "type"),
        (proved.replace("assert i == n", "assert i / n == 1"), "division-by-zero"),
    ]:
        src.write_text(text)
        invoke(clc, "emit-c", src, "store", "--strict", error=err)


def check_scaled_ranges():
    src = work / "scaled.cl"
    program = (root / "examples/scaled_index.cl").read_text(encoding="utf8")
    src.write_text(program)
    values = list(map(str, range(100)))
    assert int(invoke(clc, "run", src, "second", *values, "25", "24", "--strict")) == 99
    invoke(clc, "run", src, "second", *values, "25", "25", "--strict", error="precondition Second")
    graph = work / "scaled.json"
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert invoke(clc, "emit-c", src, "second", "--strict") == invoke(clc, "emit-c", graph, "second", "--strict")
    src.write_text(program.replace("< 50", "<= 50"))
    invoke(clc, "emit-c", src, "second", "--strict", error="index-range data")

    def prove(guard, expr, low, high, error=None):
        src.write_text(f"""intent Range(x:0..100, y:0..100) -> {low}..{high} {{
    uses []; requires {guard}; ensures result == {expr};
}}
fn r implements Range {{ return [x,y] = {expr}; }}
""")
        invoke(clc, "check", src, "--strict", error=error)

    for guard in ("3*x+3*y<50", "-3*x-3*y>-50"):
        prove(guard, "x+y", 0, 16)
        prove(guard, "x+y", 0, 15, "output-range r")
    for guard in ("3*x+3*y>50", "-3*x-3*y<-50"):
        prove(guard, "x+y", 17, 200)
        prove(guard, "x+y", 18, 200, "output-range r")
    prove("x+y<50", "100-2*x-2*y", 2, 100)
    prove("x+y<50", "100-2*x-2*y", 3, 100, "output-range r")
    prove("3*x+3*y==51", "x+y", 17, 17)
    prove("3*x+3*y==50", "x+y", 16, 16, "output-range r")
    prove("x+y==49", "2*x+2*y+1", 99, 99)

    # The first fifteen axes propose a valid ratio even in the bad program.
    axes = "+".join(f"a[{i}]" for i in range(16))
    for last in (2, 3):
        expr = "+".join(f"2*a[{i}]" for i in range(15)) + f"+{last}*a[15]"
        src.write_text(f"""intent Last(a[16]:0..1) -> 0..2 {{
    uses []; requires {axes} < 2; ensures result == {expr};
}}
fn last implements Last {{ return [a] = {expr}; }}
""")
        invoke(clc, "check", src, "--strict", error=None if last == 2 else "output-range last")


def check_procedure_splits():
    src, graph = work / "split.cl", work / "split.json"
    program = (root / "examples/split_index.cl").read_text(encoding="utf8")
    suffix = "proof { split x at 2; }"
    src.write_text(program)
    assert b"2 symbolic paths, checked split" in invoke(clc, "check", src, "--strict")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    assert json.loads(graph.read_bytes())["functions"][0]["split"] == ["x", 2]
    code = invoke(clc, "emit-c", src, "pick", "--strict")
    for path in (src, graph):
        sites = json.loads(invoke(clc, "context", path, "pick", "--links", "--strict"))["sites"]
        assert [s["kind"] for s in sites] == ["ensures", "var", "return", "split"]
        assert sites[-1]["reads"] == [2] and sites[-1]["arm"] == "proof" and not sites[-1]["writes"]
        assert not sites[-1]["links"]["nodes"]
        assert invoke(clc, "emit-c", path, "pick", "--strict") == code
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    for x in range(5):
        result = invoke(clc, "run", src, "pick", *map(str, range(21)), str(x), "--strict")
        assert int(result) == x*x + (4-x)*(4-x)
    for clause, error in [("", "index-range"), ("proof { split x at 1; }", "index-range"),
                          ("proof { split x at 0; }", "invalid-proof x"),
                          ("proof { split x at 5; }", "invalid-proof x"),
                          ("proof { split values at 2; }", "invalid-proof values"),
                          ("proof { split index at 2; }", "invalid-proof index"),
                          (suffix + suffix, "expected")]:
        src.write_text(program.replace(suffix, clause))
        invoke(clc, "emit-c", src, "pick", "--strict", error=error)
    src.write_text(program.replace("at 2;", "at 3;"))
    assert invoke(clc, "emit-c", src, "pick", "--strict") == code

    # The entire union shares a single nonempty-domain requirement.
    # Both halves must still be proved, including the cut and endpoints.
    base = """intent Value(x: -2..2) -> -2..2 { uses []; ensures result == x; }
proc value implements Value {
    [x] return x;
    proof { split x at 0; }
}
"""
    for guard in ("x < 0", "x >= 0"):
        src.write_text(base.replace("ensures", f"requires {guard}; ensures"))
        invoke(clc, "check", src, "--strict")
    src.write_text(base.replace("ensures", "requires x > 2; ensures"))
    invoke(clc, "check", src, "--strict", error="empty-domain")
    for x in (-2, -1, 0, 1, 2):
        src.write_text(base.replace("[x] return x;", f"[x] assert x != {x}; [x] return x;"))
        invoke(clc, "emit-c", src, "value", "--strict", error="assertion")

    # Each independent predicate doubles the paths within each half.
    # The second check must consume the same 1024-path allowance.
    branches = """intent Branch(a[10]:0..1, x:0..1) -> 0..1 { uses []; ensures result == x; }
proc branch implements Branch {
"""
    for j in range(10):
        branches += f"    [a] if (a[{j}] == 1) {{ [] assert 0 == 0; }}\n"
        if j == 8:
            src.write_text(branches + "    [x] return x; proof { split x at 1; } }")
            assert b"1024 symbolic paths" in invoke(clc, "check", src, "--strict")
    src.write_text(branches + "    [x] return x; }")
    assert b"1024 symbolic paths" in invoke(clc, "check", src, "--strict")
    src.write_text(branches + "    [x] return x; proof { split x at 1; } }")
    invoke(clc, "emit-c", src, "branch", "--strict", error="budget paths")

    # Updating the only cell is valid on either side. A wrong write on
    # either side must fail even if the other half has already succeeded.
    change = """intent Write(a[1]:-2..2, x:-2..2) -> -2..2 {
    uses []; updates a[0] = x; ensures result == x;
}
proc write implements Write {
    [a,x] a[0] = x;
    [x] return x;
    proof { split x at 0; }
}
"""
    src.write_text(change)
    invoke(clc, "check", src, "--strict")
    for cond in ("x < 0", "x >= 0"):
        src.write_text(change.replace("[a,x] a[0] = x;", f"[a,x] a[0] = {cond} ? x : 0;"))
        invoke(clc, "emit-c", src, "write", "--strict", error="update-value")

    lo, hi = -(1 << 63), (1 << 63) - 1
    wide = base.replace("Value(x:", "Value<i64>(x:").replace("-2..2", f"{lo}..{hi}")
    for point in (lo+1, hi):
        src.write_text(wide.replace("at 0;", f"at {point};"))
        assert b"checked split" in invoke(clc, "check", src, "--strict")
        graph.write_bytes(invoke(clc, "graph", src, "--strict"))
        assert int(json.loads(graph.read_bytes())["functions"][0]["split"][1]) == point
        invoke(clc, "check", graph, "--strict")
    src.write_text(wide.replace("at 0;", f"at {lo};"))
    invoke(clc, "check", src, "--strict", error="invalid-proof x")


def check_proof_continuations():
    src, graph = work / "resume.cl", work / "resume.json"
    bare, bare_graph = work / "bare.cl", work / "bare.json"
    # A dataflow caller enters a guarded procedure. The loop calls back
    # into a guarded dataflow function whose first let is a forward use.
    program = """intent Step(i:0..9) -> 1..9 {
    uses []; requires i < 9; ensures result == i+1;
}
fn step implements Step {
    let next [i,one] = i+one;
    let one [] = 1;
    return [next] = next;
}
intent Walk(n:0..9) -> 0..9 {
    uses [Step]; requires n < 9; ensures result == n;
}
proc walk implements Walk {
    [n] assert n < 9;
    [n,step] assert step(n) == n+1;
    [] var data[1]:0..9 = 0;
    [data] seal data;
    [data] release data;
    [] var i:0..9 = 0;
    [i,n] while (i < n)
        invariant [i,n] i <= n;
        decreases [n,i] n-i;
    {
        [i,n] assert i < n;
        [i] if (i == 0) {
            [i] assert i == 0;
        } else {
            [i] assert i > 0;
        }
        [i,step] assert step(i) == i+1;
        [i,n] if (i+1 < n) {
            [i,step] i = step(i)+1;
            [i] assert i > 0;
        } else {
            [i] i = i+1;
            [i] assert i > 0;
        }
        [i,n] assert i <= n;
    }
    [i,n] assert i == n;
    [i] return i;
}
intent Outer(n:0..8) -> 1..9 {
    uses [Walk,Step]; ensures result == n+1;
}
fn outer implements Outer {
    let total [step,count] = step(count);
    let count [walk,n] = walk(n);
    return [total] = total;
}"""
    src.write_text(program)
    bare.write_text("\n".join(line for line in program.splitlines()
                              if not re.search(r"\] (?:assert|seal|release) ", line)))
    for text, ir in ((src, graph), (bare, bare_graph)):
        ir.write_bytes(invoke(clc, "graph", text, "--strict"))

    # Both arms of the first if become empty. Both arms of the second
    # must jump back to the loop header across their own and the loop's tail.
    for entry, path, stripped, offset in (("walk", src, bare, 0), ("outer", graph, bare_graph, 1)):
        code = invoke(clc, "emit-c", path, entry, "--strict")
        assert code == invoke(clc, "emit-c", stripped, entry, "--strict")
        (work / "resume.c").write_bytes(code)
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", "resume.c", "/Feresume.exe")
        else:
            invoke(cc, "-std=c11", "-O2", "resume.c", "-o", "resume.exe")
        for n in (0, 1, 5, 8):
            actual = int(invoke(work / "resume.exe", str(n)))
            assert actual == n + offset
            for input_file in (src, graph):
                assert int(invoke(clc, "run", input_file, entry, str(n), "--strict")) == actual


def check_token_cursor():
    # Empty members have their own EOF. The next two tails must resume
    # with the right first token even after overwriting the manifest.
    project = work / "cursor.clproj"
    project.write_text('project ["empty.cl","first.cl","last.cl"];')
    (work / "empty.cl").write_text("")
    first = work / "first.cl"
    first.write_text('unverified proc first() uses [put] { [put] put(""); [put] put("unverified"); [] return 0; }')
    last = work / "last.cl"
    last.write_text('\n\nunverified proc last() uses [put,first] { [first] first(); [put] put("proc"); [] return 0; }')
    emitted = invoke(clc, "graph", project)
    left, right = json.loads(emitted)["procedures"]
    assert (left["proc"], right["proc"]) == ("first", "last")
    assert [s[2][-1] for s in left["body"][:2]] == [["text", ""], ["text", "unverified"]]
    assert right["body"][1][2][-1] == ["text", "proc"]
    graph = work / "cursor.json"
    graph.write_bytes(emitted)
    assert invoke(clc, "graph", graph) == emitted
    # Keys are quoted words. A mismatch is reported after the key, a
    # missing delimiter at the still-current token.
    for prefix, detail in (('{\n"wrong"\n:1', '3: expected-field version'),
                           ('{\nversion\n:1', '2: graph-string version'),
                           ('{\n"version"\n1', '3: expected :'),
                           ('{"version":1,"functions":[\n{"fn":"id"\n"intent":', '3: expected ,'),
                           ('{"version":1,"functions":[\n"fn":', '2: expected {')):
        graph.write_text(prefix)
        invoke(clc, "check", graph, error="cursor.json:" + detail)

    # Matching punctuation or keywords must never consume quoted data.
    for token in ("", "if", "return", ")", ";", ",", "string", "$string"):
        first.write_text(f'unverified proc first() uses [put] {{ [put] put("{token}"); [] return 0; }}')
        raw = invoke(clc, "graph", project)
        assert json.loads(raw)["procedures"][0]["body"][0][2][-1] == ["text", token]
        graph.write_bytes(raw)
        assert invoke(clc, "graph", graph) == raw
    last.write_text("\n\nunverified proc last() uses [] { [] return")
    invoke(clc, "emit-c", project, "last", error="last.cl:3: expected-name")
    first.write_text("unverified proc first() uses [] { [] return 0;")
    last.write_text("unverified proc last() uses [] { [] return 1; }")
    invoke(clc, "emit-c", project, "last", error="first.cl:1: expected [")

    def read(name, *values):
        return list(map(int, invoke(clc, "run", root / "compiler/core.cl", name,
                                    *map(str, values), "--strict").split()))

    # Width failures and empty ranges preserve all three input cells.
    for low, high, wide, ok in [
            (-(1 << 31), (1 << 31)-1, 0, 1), (-(1 << 31)-1, 0, 0, 0),
            (0, 1 << 31, 0, 0), (-(1 << 63), (1 << 63)-1, 1, 1), (4, 3, 1, 0)]:
        actual = read("storeBounds", 1, 2, 3, low, high, 65535, wide)
        assert actual == ([1, low, high, 65535] if ok else [0, 1, 2, 3]), actual
    assert read("nextToken", 25, 524288) == [25]  # non-final member EOF
    assert read("nextToken", 1048574, 589824) == [1048575]
    assert read("nextToken", 1048575, 589824) == [1048575]
    assert read("setToken", 12, 524331, 13, 720896) == [43, 13, 720896]
    # The same zero return can be a failed match or the spelling of "".
    # Only the second case advances, even immediately before a member EOF.
    eof, following = 524288, 589888
    quoted, syntax = 720896 + 16, 589824 + 16
    assert read("pop", 25, eof, following, 0, -1) == [-1, 25, eof]
    assert read("pop", 25, eof, following, 16, -1) == [0, 25, eof]
    assert read("pop", 25, 720896, eof, 0, -1) == [0, 26, eof]
    assert read("pop", 25, quoted, following, 16, -1) == [0, 25, quoted]
    assert read("pop", 25, quoted, following, 0, -1) == [16, 26, following]
    assert read("pop", 25, syntax, following, 16, -1) == [1, 26, following]
    assert read("pop", 25, syntax, following, 17, -1) == [0, 25, syntax]
    assert read("pop", 1048574, syntax, eof, 0, -1) == [16, 1048575, eof]
    assert read("pop", 1048575, syntax, following, 16, -1) == [-1, 1048575, syntax]
    # Quoted text, source identifiers and graph identifiers are explicit
    # requests. Failed validation preserves both cells even at EOF.
    assert read("pop", 25, 720896, eof, -1, -1) == [0, 26, eof]
    assert read("pop", 25, syntax, following, -2, -1) == [16, 26, following]
    assert read("pop", 25, quoted, following, -2, -1) == [16, 26, following]
    for reason in (-5, -4, -3, -2):
        assert read("pop", 25, quoted, following, -2, reason) == [reason, 25, quoted]
    assert read("pop", 25, eof, following, -1, -5) == [-5, 25, eof]
    assert read("peek", 720896, 77) == [77]  # quoted empty string
    assert read("peek", 524288, 77) == [0]
    assert read("row", 67658620665855) == [129048577]


def check_capacity():
    src = work / "large.cl"
    limit = 1024 * 1024
    program = sample.encode("utf-8")
    src.write_bytes(b"\n" * (limit - len(program)) + program)
    ctx = json.loads(invoke(clc, "context", src, "countTo", "--strict"))
    assert ctx["symbol"]["location"]["line"] == limit - len(program) + 6
    src.write_bytes(src.read_bytes() + b"\n")
    invoke(clc, "check", src, error="1 MiB")

    # Approach the new bound without exhausting the statement or tree tables.
    def assignment(depth):
        return b"[x] x = -" + b"(" * depth + b"x" + b")" * depth + b";\n"

    tokens = (b"unverified proc main() uses [] { [] var x = -1;\n" +
              assignment(125) * 4000 + b"[x] return x; }")  # 1,032,024 tokens
    assert len(tokens) <= limit
    src.write_bytes(tokens)
    invoke(clc, "check", src)
    # Every file needs a final EOF cell. At the limit, syntax analysis
    # still runs. One more token must fail before any out-of-bounds store.
    src.write_bytes(b";" * (limit - 1))
    invoke(clc, "check", src, error="expected fn")
    src.write_bytes(b";" * limit)
    invoke(clc, "check", src, error="limit tokens")

    # The old 393216-token ceiling rejected this graph despite fitting
    # within the input size limit with over 200 KiB to spare.
    src.write_bytes(b"unverified proc f(x) uses [] {[x] return x;} unverified proc m() uses [f] {" +
                    (b"[f] " + b"f(" * 7 + b"0" + b")" * 7 + b";") * 7600 + b"[] return 0;}")
    graph = invoke(clc, "graph", src)
    assert len(graph) <= limit
    src.write_bytes(graph)
    assert invoke(clc, "graph", src) == graph

    # Verify that file and line information remain disjoint in a project.
    assert int(invoke(clc, "run", root / "compiler/contracts.cl", "sourceBase", "64", "--strict")) == 64 * 2000000
    manifest = work / "large.clproj"
    manifest.write_text('project ["large.cl","tail.cl"];')
    tail = work / "tail.cl"
    src.write_bytes(b"\n")
    tail.write_bytes(b"\n" * (limit - len(program) - 1) + program)
    ctx = json.loads(invoke(clc, "context", manifest, "countTo", "--strict"))
    assert ctx["symbol"]["location"]["line"] == limit - len(program) - 1 + 6
    assert ctx["symbol"]["location"]["file"].endswith("tail.cl")
    src.write_bytes(b"\n\n")
    invoke(clc, "check", manifest, error="limit project bytes")


def check_diagnostics():
    wrong = root / "examples/wrong.cl"
    r = subprocess.run([clc, "diagnose", wrong], capture_output=True, timeout=10)
    assert r.returncode == 1
    d = json.loads(r.stdout)
    assert not d["ok"] and d["code"] == "postcondition"
    assert d["function"] == "absolute" and d["intent"] == "Absolute"
    assert d["location"]["line"] == 3 and d["counterexample"] == {"x": -2}
    src = work / "diagnose.cl"
    src.write_text(sample.replace("n - i;", "i - n;"))
    r = subprocess.run([clc, "diagnose", src, "--strict"], capture_output=True, timeout=10)
    d = json.loads(r.stdout)
    assert r.returncode == 1 and d["function"] == "countTo" and d["code"] == "loop-decreases"
    assert "counterexample" not in d
    src.write_text(sample)
    assert json.loads(invoke(clc, "diagnose", src)) == dict(ok=True, contracted=2, exemptions=[])

    # A raw definition or an opted-out relation is listed only once.
    # Compare effects first to exercise both output modes in one command.
    src.write_text("""intent A() -> 0..1 { uses []; allows result>=0; }
fn last implements A { return [] = 0; }
intent B() -> 0..1 { uses []; allows result<=1; }
unverified fn skipped implements B { return [] = 1; }
intent C() -> 0..1 { uses []; allows result>=0; }
fn first implements C { return [] = 0; }
unverified proc bare() uses [] { [] return 0; }
""")
    lock = work / "diag-effects.json"
    lock.write_bytes(invoke(clc, "effects", src))
    expected = b'{"ok":true,"contracted":3,"exemptions":["skipped","bare"],"relations":["last","first"]}'
    assert invoke(clc, "diagnose", src, "--require-effects", lock).rstrip() == expected
    assert invoke(clc, "diagnose", src).rstrip() == expected

    # A diagnostic can enumerate twice as many functions as there are
    # access slots. Function rows must not be used as buffer indices.
    # Fill the eighth argument of the last row (8199).
    last = "unverified proc f1023(a,b,c,d,e,f,g,h) uses [] { [] return 0; }"
    src.write_text("".join(f"unverified proc f{i}() uses [] {{ [] return 0; }}\n" for i in range(1023)) + last)
    result = json.loads(invoke(clc, "diagnose", src))
    assert result == dict(ok=True, contracted=0, exemptions=[f"f{i}" for i in range(1024)])

    # A repeated eighth name is a duplicate. With eight names already
    # reserved the capacity check must win before reading the ninth.
    src.write_text(last)
    wire = json.loads(invoke(clc, "graph", src))
    for tail, code in (("a", "duplicate a"), ("h,a", "arity")):
        src.write_text(last.replace("h)", tail + ")"))
        invoke(clc, "check", src, error=code)
        wire["procedures"][0]["args"] = list("abcdefg") + tail.split(",")
        src.write_text(json.dumps(wire))
        invoke(clc, "check", src, error=code)


def check_parallel():
    def run_module(code, driver, parallel):
        (work / "scheduled.c").write_bytes(code + driver)
        if msvc in ("1", "TRUE", "ON"):
            invoke(cc, "/nologo", "/std:c11", "scheduled.c", "/Fescheduled.exe")
        else:
            invoke(cc, "-O2", "-std=c11", "scheduled.c", "-o", "scheduled.exe")
        invoke(work / "scheduled.exe")
        if parallel and len(sys.argv) > 4 and sys.argv[4] == "openmp":
            invoke(cc, "-O2", "-fopenmp", "-std=c11", "scheduled.c", "-o", "parallel.exe")
            invoke(work / "parallel.exe")
    src = root / "examples/parallel.cl"
    ctx = json.loads(invoke(clc, "context", src, "combined", "--strict"))
    assert ctx["waves"] == [["partX", "partY"], ["a", "b"], ["result"]]
    code = invoke(clc, "emit-parallel", src, "combined", "--strict")
    assert code.count(b"#pragma omp parallel sections") == 2
    assert code.count(b"#pragma omp section") == 4
    driver = b"""
int main(void) {
    for (int i = 0; i <= 100; ++i) {
        struct cl_result_combined r = cl_api_combined(i, 100 - i);
        if (r.status || r.value != 200 + i) return 1;
    }
    return cl_api_combined(101, 0).status != 1;
}
"""
    run_module(code, driver, True)

    # Eight inputs and 32 nodes reach slot 39. The first declaration
    # depends on two later strings. Only intermediate strings need aliases.
    source = work / "wave-strings.cl"
    tail = ["choice"] + [f"copy{i}" for i in range(28)]
    copies = "\n".join(f"    let {b} [{a}] = {a};" for a, b in zip(tail, tail[1:]))
    source.write_text(f"""intent Pick(a: string, b: string, c:0..1, d:0..1, e:0..1, f:0..1, g:0..1, h:0..1) -> string {{
    uses []; ensures result == (a == "" ? b : a);
}}
fn pick implements Pick {{
    let choice [first,other] = first == "" ? other : first;
    let other [b] = b;
    let first [a] = a;
{copies}
    return [copy27] = copy27;
}}""", encoding="utf-8")
    waves = json.loads(invoke(clc, "context", source, "pick", "--strict"))["waves"]
    assert waves == [["other", "first"], *([name] for name in tail), ["result"]]
    for mode in ("emit-module", "emit-parallel"):
        code = invoke(clc, mode, source, "pick", "--strict")
        aliases = re.findall(rb"const char \*v(\d+) = s(\d+)\.data;", code)
        assert sorted((int(x), int(y)) for x, y in aliases) == [(i, i) for i in range(8, 39)]
        assert b"return s39;" in code and b"v39 = s39.data" not in code
        assert code.count(b"#pragma omp section") == (2 if mode == "emit-parallel" else 0)
        run_module(code, b"""
#include <string.h>
int main(void) {
    struct cl_string left = {{0}}, right = {{"fallback"}};
    struct cl_result_pick r = cl_api_pick(left, right, 0, 0, 0, 0, 0, 0);
    if (r.status || strcmp(r.value.data, "fallback")) return 1;
    memset(left.data, 'x', 4096);
    r = cl_api_pick(left, right, 0, 0, 0, 0, 0, 0);
    return r.status || memcmp(r.value.data, left.data, 4097);
}
""", mode == "emit-parallel")


def check_lifetimes():
    src = work / "lifetime.cl"
    typed = (root / "examples/units.cl").read_text(encoding="utf-8")
    seal = "[inventory] seal inventory;"
    release = "[inventory] release inventory;"
    for a, b, err in [
        (seal, "[] seal inventory;", "missing-dependency"),
        # Name and kind errors precede edge checks. Once the destination
        # is an array, the required edge precedes a late access error.
        (seal, "[] seal missing;", "unknown-value missing"),
        (release, "[] release amount;", "resource amount"),
        (seal, seal + " [] seal inventory;", "missing-dependency inventory"),
        (release, release + " [] release inventory;", "missing-dependency inventory"),
        (seal, seal + seal, "read-only"),
        (seal, seal + " [inventory] inventory[0] = 1;", "read-only"),
        (seal, release, "released"),
        (release, release + " [inventory] inventory[0] = 1;", "released"),
        (release, release + release, "released"),
        (release, "[amount] release amount;", "resource"),
        (seal, "[packs] if (packs>0) {" + seal + "}", "state-merge"),
        (seal, "[packs] if (packs>0) {" + seal + "} else {" + release + "}", "state-merge"),
    ]:
        src.write_text(typed.replace(a, b), encoding="utf-8")
        invoke(clc, "emit-c", src, "onShelf", error=err)
    for transition in ["[packs] if (packs>0) {" + seal + "} else {" + seal + "}",
                       "[packs] if (packs==0) {" + release + " [] return 0; } else {" + seal + "}"]:
        src.write_text(typed.replace(seal, transition), encoding="utf-8")
        assert invoke(clc, "run", src, "onShelf", "1", "3", "--strict").strip() == b"6"
    # The outer left arm must survive a nested merge in the right arm.
    # An exiting right arm cannot replace a continuing sealed state.
    nested = ("[packs] if (packs>1) {" + seal + "} else { [packs] if (packs>0) {" +
              seal + "} else {" + release + " [] return 0; } }")
    src.write_text(typed.replace(seal, nested), encoding="utf-8")
    for packs in (0, 1, 3):
        assert int(invoke(clc, "run", src, "onShelf", "1", str(packs), "--strict")) == packs * 2
    src.write_text(typed.replace(seal, nested.replace(seal, release, 1)), encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="state-merge inventory")

    # Multiple conflicts must name the first outer slot in declaration
    # order. The arm visits a before z, but z owns the earlier slot.
    probe = """intent Probe(x: 0..1) -> 0..1 { uses []; ensures result == x; }
proc probe implements Probe {
    [] var z[1] = 0;
    [] var a[1] = 0;
    BODY
}"""
    src.write_text(probe.replace("BODY", "[x] if (x==1) { [a] seal a; [z] seal z; } [x] return x;"), encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="state-merge z")
    # An exiting loop body does not affect the zero-trip path. Two
    # returning arms need no continuing state, even when they disagree.
    for statement in (
        "[x] while (x==1) invariant [x] x>=0; decreases [x] x; "
        "{ [a] release a; [] return 1; } [a] a[0] = 0; [a] return a[0];",
        "[x] if (x==1) { [a] release a; [] return 1; } else { [a] seal a; [] return 0; }",
    ):
        src.write_text(probe.replace("BODY", statement), encoding="utf-8")
        for x in (0, 1):
            assert int(invoke(clc, "run", src, "probe", str(x), "--strict")) == x

    # The last visible local of the deepest legal branch occupies row 3071.
    locals_ = "".join(f"[] var v{j} = 0; " for j in range(63))
    depth = ("intent Last() -> 0..0 { uses []; ensures result == 0; } "
             "proc last implements Last { " + locals_ + "[] var a[1] = 0; " +
             "[] if (1==1) {" * 48 + "[a] seal a; " + "} else { [a] seal a; }" * 48 + " [] return 0; }")
    src.write_text(depth, encoding="utf-8")
    graph = work / "deep-state.json"
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    invoke(clc, "check", graph, "--strict")

    invalid = sample.replace("[] var i:", "[] var data[1] = 0; [] var i:").replace(
        "[i] i = i + 1;", "[data] seal data; [i] i = i + 1;")
    src.write_text(invalid, encoding="utf-8")
    invoke(clc, "check", src, error="state-merge")

    # Sibling scopes need one region. Re-declaration must zero the region.
    reuse = """intent Clear(x: 0..1) -> 0..0 { uses []; ensures result == 0; }
proc clear implements Clear {
    [x] if (x==1) {
        [] var first[1024] = 0;
        [first] first[1023] = 7;
    }
    [] var second[1024] = 0;
    [second] return second[1023];
}"""
    src.write_text(reuse, encoding="utf-8")
    assert invoke(clc, "run", src, "clear", "1", "--strict").strip() == b"0"
    ctx = json.loads(invoke(clc, "context", src, "clear"))
    assert ctx["directEffects"]["localCells"] == 1024
    # A scalar can reuse the slot of a released array. It must remain
    # assignable, but it cannot inherit the array's resource identity.
    scalar = reuse.replace("first[1023] = 7;", "release first;").replace(
        "second[1024] = 0;", "second = 1; [] second = 0;").replace("second[1023]", "second")
    src.write_text(scalar, encoding="utf-8")
    assert invoke(clc, "run", src, "clear", "1", "--strict").strip() == b"0"
    src.write_text(scalar.replace("[] second = 0;", "[second] seal second;"), encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="resource second")
    src.write_text(reuse.replace("[x] if", "[] var outer[1] = 0; [x] if"), encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="array-size")


def check_module():
    src = work / "module.cl"
    text = """intent Identity(v: 0..10) -> 0..10 { uses []; ensures result == v; }
fn identity implements Identity { return [v] = v; }
intent Positive(n: 0..10) -> 1..10 { uses [Identity]; requires n > 0; ensures result == n; }
proc positive implements Positive {
    [] var data[2]: 0..10 = 0;
    [data,identity,n] data[1] = identity(n);
    [data,n] return data[1] > 0 ? data[1] : n;
}
unverified proc other() uses [] { [] return 0; }
"""
    src.write_text(text, encoding="utf-8")
    header = invoke(clc, "emit-header", src, "positive")
    module = invoke(clc, "emit-module", src, "positive")
    assert module.startswith(header)
    for fragment in (b"#include", b"main(", b"other", b"cl_runtime"):
        assert fragment not in module
    (work / "part.h").write_bytes(header)
    (work / "part.c").write_bytes(module)
    (work / "use.c").write_text("""#include "part.h"
#include "part.h"
int main(void) {
    struct cl_result_positive ok = cl_api_positive(10);
    if (ok.status != 0 || ok.value != 10) return 1;
    if (cl_api_positive(0).status != 2) return 2;
    if (cl_api_positive(-1).status != 1 || cl_api_positive(11).status != 1) return 3;
    return 0;
}
""")
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "part.c", "use.c", "/Fetestmodule.exe")
    else:
        invoke(cc, "-std=c11", "-ffreestanding", "-fno-builtin", "-nostdinc", "-O2",
               "-c", "part.c", "-o", "part.o")
        invoke(cc, "-std=c11", "part.o", "use.c", "-o", "testmodule.exe")
    invoke(work / "testmodule.exe")
    invoke(clc, "emit-module", src, "other", error="unverified-forbidden")
    invoke(clc, "emit-module", src, "positive", "--strict", error="unverified-forbidden")
    # Exempt but range-checked child, no assumptions about its postcondition.
    src.write_text(text.replace("fn identity", "unverified fn identity").replace(
        "-> 1..10", "-> 0..10").replace("ensures result == n", "allows result >= 0").replace(
        "[data,n] return data[1] > 0 ? data[1] : n;", "[data] return data[1];"))
    for cmd in ("emit-header", "emit-module"):
        invoke(clc, cmd, src, "positive", error="unverified-forbidden")


def check_local_context():
    src = work / "locals.cl"
    # Intent and implementation order differ. The first checked local also
    # occupies the slot used by result when evaluating the postcondition.
    src.write_text("""intent Forward(x: 0..1) -> 0..1 { uses []; ensures result == x; }
intent Swap(a[2]: 0..1, i: 0..1) -> 0..1 {
    uses [];
    requires a[i] == 0;
    updates a[i] = 1;
    ensures result == a[i];
}
proc swap implements Swap {
    [a,i] var old = a[i];
    [a,i] a[i] = 1;
    [old] return old;
}
fn forward implements Forward {
    let later [early] = early;
    let early [x] = x;
    return [later] = later;
}
intent Use(n: 2..2, i: 0..1) -> 0..1 { uses [Swap]; ensures result == 0; }
proc use implements Use {
    [n] var data[n]: 0..1 = 0;
    [swap,data,i] var saved = swap(data,i);
    [data] seal data;
    [data] release data;
    [saved] return saved;
}
buffer cells[2];
unverified proc raw(result) uses [cells,swap] {
    [result] if (result) {
        [] var t = 0; [] t = 1;
        [cells,t] cells[t] = 1;
    } else {
        [] var t = 1; [t] result = t;
    }
    [swap,cells,result] return swap(cells,result);
}""", encoding="utf-8")

    def inspect(fn, name, *flags):
        full = json.loads(invoke(clc, "context", src, fn, "--locals", *flags))
        view = json.loads(invoke(clc, "context", src, fn, name, *flags))
        bindings, sites = full["bindings"], full["sites"]
        ids = {b["id"] for b in bindings}
        assert len(ids) == len(bindings) and len({s["id"] for s in sites}) == len(sites)
        assert full["function"] == fn and full["unverified"] is (fn == "raw")
        assert full["variable"] is None and set(full["matches"]) == ids
        results = [b["kind"] for b in bindings if b["name"] == "result"]
        assert results == (["parameter"] if fn == "raw" else ["result"])
        if fn == "raw":
            assert sorted(b["kind"] for b in bindings) == ["buffer", "local", "local", "parameter"]
        if fn == "forward":
            assert sorted(b["kind"] for b in bindings) == ["let", "let", "parameter", "result"]
        for item in bindings + sites:
            assert type(item["id"]) is int and item["location"]["line"] > 0
            assert Path(item["location"]["file"]) == src
        for site in sites:
            assert set(site["reads"] + site["writes"] + site["targets"]) <= ids
        matches = {b["id"] for b in bindings if b["name"] == name}
        assert matches and set(view["matches"]) == matches and view["variable"] == name
        assert view["bindings"] == bindings
        assert view["sites"] == [s for s in sites if matches.intersection(
            s["reads"] + s["writes"] + s["targets"])]
        return sites, {b["name"]: b["id"] for b in bindings}, matches

    def one(sites, kind):
        site, = (s for s in sites if s["kind"] == kind)
        return site

    sites, ids, _ = inspect("forward", "early")
    early, later = [s for s in sites if s["kind"] == "let"]
    assert early["location"]["line"] > later["location"]["line"]
    assert early["reads"] == [ids["x"]] and early["writes"] == [ids["early"]]
    assert later["reads"] == [ids["early"]] and later["writes"] == [ids["later"]]
    assert one(sites, "return")["writes"] == [ids["result"]]

    sites, ids, _ = inspect("swap", "a")
    a, i = ids["a"], ids["i"]
    assert set(one(sites, "requires")["reads"]) == {a, i}
    assert set(one(sites, "ensures")["reads"]) == {a, i, ids["result"]}
    update = one(sites, "updates")
    assert update["targets"] == [a] and update["reads"] == [i]
    store = one(sites, "set")
    assert set(store["depends"]) == {"a", "i"} and store["reads"] == [i] and store["writes"] == [a]
    ret = one(sites, "return")
    assert ret["reads"] == [ids["old"]] and ret["writes"] == [ids["result"]]

    sites, ids, _ = inspect("use", "data")
    decl, call = [s for s in sites if s["kind"] == "var"]
    assert decl["reads"] == [ids["n"]] and decl["writes"] == [ids["data"]]
    assert call["calls"] == ["swap"] and set(call["reads"]) == {ids["data"], ids["i"]}
    assert set(call["writes"]) == {ids["data"], ids["saved"]}
    for k in ("seal", "release"):
        assert one(sites, k)["targets"] == [ids["data"]]

    # Both branches reuse a slot. The first assignment has no read edge.
    # The raw parameter named result is mutable and is not a synthetic return.
    sites, ids, matches = inspect("raw", "t")
    branch = one(sites, "if")
    left, right = [s for s in sites if s["kind"] == "var"]
    assert left["parent"] == right["parent"] == branch["id"] and left["arm"] != right["arm"]
    x, y = left["writes"][0], right["writes"][0]
    assert x != y and matches == {x, y}
    assign, store, copy = [s for s in sites if s["kind"] == "set"]
    assert assign["depends"] == assign["reads"] == [] and assign["writes"] == [x]
    assert store["reads"] == [x] and store["writes"] == [ids["cells"]]
    assert copy["reads"] == [y] and copy["writes"] == [ids["result"]]
    ret = one(sites, "return")
    assert ret["calls"] == ["swap"] and set(ret["reads"]) == {ids["cells"], ids["result"]}
    assert ret["writes"] == [ids["cells"]]

    # A later graph may reuse a slot, an identifier or a buffer. No
    # declaration, callee, or access from the previous owner can survive.
    src.write_text("""intent Read(n: 0..1) -> 0..1 { uses []; ensures result == n; }
intent Replace(x: 0..9, a[2]:0..9, b[1]:0..9) -> 0..9 {
    uses []; updates a[1] = x; ensures result == a[1];
}
proc replace implements Replace {
    [a] var old = a[1];
    [a,x] a[1] = x;
    [old] return old;
}
fn take implements Read { return [n] = n; }
buffer data[4];
buffer index[2];
buffer source[1];
unverified proc raw(t) uses [source,index,data,replace,take] {
    [data,index,t,replace,take,source] var old = replace(t,data[index[take(t)],2],source);
    [data,index,t,old] data[index[t]] = old;
    [old] return old;
}
unverified proc other(k,t) uses [index,data] {
    [k,t,data,index] data[index[k]] = t;
    [k] return k;
}
unverified proc empty() uses [] { [] return 0; }
""")
    invoke(clc, "context", src, "--locals", "--strict", error="unverified-forbidden")
    batch = json.loads(invoke(clc, "context", src, "--locals"))
    assert batch["version"] == 1
    assert [f["function"] for f in batch["functions"]] == ["replace", "take", "raw", "other", "empty"]
    raw, other, empty = batch["functions"][2:]
    call = raw["sites"][0]
    assert call["calls"] == ["replace", "take"] and call["reads"] == [1, 4, 3, 2]
    assert call["writes"] == [4, 5]
    store = other["sites"][0]
    assert not store["calls"] and store["reads"] == [3, 1, 2] and store["writes"] == [4]
    assert not empty["bindings"] and not empty["matches"]
    last, = empty["sites"]
    assert last["id"] == 1 and not any(last[k] for k in ("reads", "writes", "calls", "targets"))

    src.write_text(sample, encoding="utf-8")
    sites, ids, _ = inspect("countTo", "n", "--strict")
    for k in ("while", "invariant", "decreases"):
        assert set(one(sites, k)["reads"]) == {ids["i"], ids["n"]}

    # Keep the name token distinct from the start of a multiline statement.
    src.write_text("""intent Keep(
    x: 0..1) -> 0..1 {
    uses [];
    requires x
        >= 0;
    ensures
        result == x;
}
proc keep implements Keep {
    [x] var
        y = x;
    [y] y = y + y - y;
    [y] return y;
}""", encoding="utf-8")
    view = json.loads(invoke(clc, "context", src, "keep", "--locals", "--strict"))
    lines = {b["name"]: b["location"]["line"] for b in view["bindings"]}
    assert lines["x"] == 2 and lines["y"] == 11
    for k, line in (("requires", 4), ("ensures", 6), ("var", 10)):
        assert one(view["sites"], k)["location"]["line"] == line
    saved = one(view["sites"], "set")
    assert len(saved["writes"]) == 1 and saved["reads"] == saved["writes"]
    graph = work / "locals.json"
    graph.write_text(json.dumps(json.loads(invoke(clc, "graph", src)), indent=2), encoding="utf-8")
    for path in (src, graph):
        batch = json.loads(invoke(clc, "context", path, "--locals", "--strict"))
        assert batch == {"version": 1, "functions": [
            json.loads(invoke(clc, "context", path, "keep", "--locals", "--strict"))]}
        data = json.loads(invoke(clc, "context", path, "keep", "y", "--strict"))
        loc, = [b["location"] for b in data["bindings"] if b["name"] == "y"]
        assert Path(loc["file"]) == path and "y" in path.read_text().splitlines()[loc["line"]-1]
        assert [s["kind"] for s in data["sites"]] == ["var", "set", "return"]


def check_expression_links():
    src, graph = work / "links.cl", work / "links.json"
    src.write_text(r"""intent Copy(dst[2]:0..9, src[2]:0..9, i:0..1) -> 0..9 {
    uses []; updates dst[i] = src[i]; ensures result == dst[i];
}
proc copy implements Copy {
    [dst,i] var old = dst[i];
    [dst,src,i] dst[i] = src[i];
    [old] return old;
}
intent Pick(x:-1..1) -> -1..1 { uses []; ensures result == x; }
fn pick implements Pick {
    let value [x] = x;
    return [value] = value;
    proof { split x at 0; }
}
intent Temp(n:2..2) -> 0..9 { uses []; ensures result == 0; }
proc temp implements Temp {
    [n] var data[n]:0..9 = 0;
    [data] seal data;
    [data] release data;
    [] return 0;
}
buffer a[5];
unverified proc raw(i) uses [pick,copy,a,put] {
    [pick,i] if (pick(i) ||
                 pick(pick(i))) {
        [i] var x = i;
        [copy,a,x] return copy(a[x,2],a[x+2,2],x);
    } else {
        [] var x = -9223372036854775808;
        [put] put("a\"b");
        [x,i] return x == -i;
    }
}""", encoding="utf-8")
    graph.write_text(json.dumps(json.loads(invoke(clc, "graph", src)), indent=2), encoding="utf-8")
    invoke(clc, "context", src, "--links", "--strict", error="unverified-forbidden")
    invoke(clc, "context", src, "raw", "missing", "--links", error="unknown-variable")

    def expect(site, *expected, destination=0, index=0, length=0, defines=0):
        links = site["links"]
        # Compare by position in this site's postorder, independent of parser IDs.
        order, actual = {}, []
        for j, node in enumerate(links["nodes"], 1):
            assert node["id"] > 0 and node["id"] not in order and 1 <= node["line"] <= len(lines)
            op, args = node["op"], [order[child] for child in node["inputs"]]
            order[node["id"]] = j
            if op == "call":
                name = node["callee"]
                assert node["builtin"] is (name == "put")
                params = {"pick": ["x"], "copy": ["dst", "src", "i"], "put": []}[name]
                assert node["parameters"] == [
                    dict(binding=k, name=p, access="readwrite" if p == "dst" else "read")
                    for k, p in enumerate(params, 1)]
                actual.append((op, name, *args))
            elif op in ("id", "at", "slice", "span"):
                actual.append((op, node["binding"], node["access"], *args))
            elif op in ("num", "text"):
                actual.append((op, node["value"], *args))
            else:
                actual.append((op, *args))
        assert actual == list(expected), (site, expected)
        order[0] = 0
        assert [order[links[key]] for key in ("value", "destination", "index")] == [
            len(expected), destination, index]
        assert (links["length"], links["defines"]) == (length, defines)

    for path in (src, graph):
        lines = path.read_text(encoding="utf-8").splitlines()
        batch = json.loads(invoke(clc, "context", path, "--links"))
        assert batch["version"] == 2
        copy, pick, temp, raw = batch["functions"]
        assert raw == json.loads(invoke(clc, "context", path, "raw", "--links"))
        view = json.loads(invoke(clc, "context", path, "raw", "x", "--links"))
        cond, first, borrow, second, output, ret = raw["sites"]
        assert view == dict(raw, variable="x", matches=[3, 4], sites=[first, borrow, second, ret])

        # Contract and store have separate roots. Only the store writes a cell.
        update, _, old, store, result = copy["sites"]
        i = ("id", 3, "read")
        expect(update, i, i, ("at", 2, "read", 2), index=1)
        expect(store, i, ("at", 1, "write", 1), i, ("at", 2, "read", 3), destination=2)
        expect(old, i, ("at", 1, "read", 1), defines=5)
        expect(result, ("id", 5, "read"), defines=4)
        _, let, result, split = pick["sites"]
        expect(let, ("id", 1, "read"), defines=2)
        expect(result, ("id", 2, "read"), defines=3)
        _, data, seal, release, _ = temp["sites"]
        expect(data, ("num", 0), length=1, defines=3)
        for site in (split, seal, release):
            expect(site)

        # Three calls, including a nested pair on the short-circuit branch.
        arg = ("id", 1, "read")
        expect(cond, arg, ("call", "pick", 1), arg, ("call", "pick", 3),
               ("call", "pick", 4), ("||", 2, 5))
        calls = [n["line"] for n in cond["links"]["nodes"] if n["op"] == "call"]
        if path == src:
            line = cond["location"]["line"]
            assert calls == [line, line + 1, line + 1]
        else:
            # The outer call starts before its nested argument in the JSON.
            assert calls[0] < calls[2] < calls[1]
            assert all(lines[n - 1].strip() == "[" and lines[n].strip() == '"call",' for n in calls)
        expect(first, arg, defines=3)
        # Same buffer, distinct offsets and different access at each argument.
        x, two = ("id", 3, "read"), ("num", 2)
        expect(borrow, x, two, ("slice", 2, "readwrite", 1, 2),
               x, two, ("+", 4, 5), two, ("slice", 2, "read", 6, 7),
               x, ("call", "copy", 3, 8, 9))
        expect(second, ("num", "-9223372036854775808"), defines=4)
        expect(output, ("text", 'a"b'), ("call", "put", 1))
        expect(ret, ("id", 4, "read"), arg, ("neg", 2), ("==", 1, 3))

        # Removing the extra field must recover the exact legacy response.
        for fn in batch["functions"]:
            for site in fn["sites"]:
                del site["links"]
        assert dict(batch, version=1) == json.loads(invoke(clc, "context", path, "--locals"))


def check_effects():
    src, lock = work / "access.cl", work / "access.json"
    # A back edge after the last slot is occupied leaves the spare intact.
    core = root / "compiler/core.cl"
    for seen, tail, callee, expected in ((0, 0, 1024, [1, 1, 1024]), (0, 1023, 1, [1024, 1, 1]),
                                         (1, 1024, 1, [1024, 1, 0]), (1, 1, 1024, [1, 1, 0])):
        result = invoke(clc, "run", core, "pushEffect", str(seen), "0", str(tail), str(callee), "--strict")
        assert list(map(int, result.split())) == expected
    for args in (("0", "0", "1024"), ("1", "0", "0"), ("0", "1", "0")):
        invoke(clc, "run", core, "pushEffect", *args, "1", "--strict", error="precondition")

    # A contract name can also name a raw procedure or a buffer.
    # Forward and reverse edges must agree with the reachable effects.
    src.write_text("""intent Value() -> 1..1 { uses []; ensures result == 1; }
fn constant implements Value { return [] = 1; }
intent Alias() -> 1..1 { uses [Value]; ensures result == 1; }
fn choose implements Alias { return [constant] = constant(); }
intent Top() -> 1..1 { uses [Alias]; ensures result == 1; }
fn top implements Top { return [choose] = choose(); }
buffer Value[1];
unverified proc Alias() uses [Value] { [Value] return Value[0]; }
unverified proc main() uses [Alias,num] { [num,Alias] num(Alias()); [] return 0; }
""", encoding="ascii")
    by_name = {key: json.loads(invoke(clc, "context", src, key))
               for key in ("top", "choose", "constant", "Alias", "Value", "main")}
    for owner, dep in (("top", "choose"), ("choose", "constant"), ("Alias", "Value"), ("main", "Alias")):
        ctx = by_name[owner]
        expected = [dep, "num"] if owner == "main" else [dep]
        direct = ctx["directEffects"]
        assert [d["name"] for d in ctx["dependencies"]] == expected
        assert direct["calls"] + direct.get("reads", []) == expected
        assert [d["name"] for d in by_name[dep]["dependents"]] == [owner]
    assert by_name["top"]["reachableEffects"] == dict(reads=[], writes=[], builtins=[], exemptions=[])
    assert by_name["main"]["reachableEffects"] == dict(reads=["Value"], writes=[], builtins=["num"],
                                                       exemptions=["Alias", "main"])

    # Across adjacent records all four modes occur. Read-only and
    # write-only cells must be empty for the next record and after
    # replaying the entire effects lock. Buffer and call order differ.
    src.write_text("""
buffer zed[1];
buffer hold[1];
buffer alpha[1];
buffer extra[1];
unverified proc leaf() uses [alpha,hold] {
    [alpha,hold] alpha[0] = hold[0]; [] return 0;
}
unverified proc main() uses [alpha,leaf,hold,zed,num] {
    [hold,alpha] hold[0] = alpha[0];
    [zed] zed[0] = zed[0]+1;
    [num,leaf] num(leaf()); [] return 0;
}
unverified proc unused() uses [extra] { [extra] return extra[0]; }
""")
    lock.write_bytes(invoke(clc, "effects", src))
    assert invoke(clc, "effects", src, "--require-effects", lock) == lock.read_bytes()
    leaf, main, unused = json.loads(lock.read_bytes())["functions"]
    assert leaf["reads"] == ["hold"] and leaf["writes"] == ["alpha"]
    assert unused["reads"] == ["extra"] and unused["writes"] == []
    ctx = json.loads(invoke(clc, "context", src, "main", "--require-effects", lock))
    assert ctx["directEffects"] == main
    # The same edge walk preserves buffer positions in a definition,
    # but a projected call list omits them and has no leading comma.
    assert ctx["definition"]["uses"] == ["alpha", "leaf", "hold", "zed", "num"]
    assert b"main() uses [alpha,leaf,hold,zed,num]" in invoke(clc, "source", src)
    assert not leaf["calls"] and not unused["calls"]
    assert main["reads"] == ["zed", "alpha"] and main["writes"] == ["zed", "hold"]
    assert main["calls"] == ["leaf", "num"]
    union = ctx["reachableEffects"]
    assert union["reads"] == union["writes"] == ["zed", "hold", "alpha"]

    # These declarations are inspected, never executed. Builtins are listed
    # in breadth-first dependency order, distinct from source and call order.
    calls = {"capture": 0, "finish": 0, "cacheCommit": 0, "cacheOpen": 1, "matchFile": 1,
             "cacheGet": 3, "cachePut": 4, "nargs": 0, "arg": 1, "len": 1, "number": 1,
             "read": 1, "quote": 1, "decode": 1, "put": 1, "num": 1, "warn": 1,
             "warnNum": 1, "byte": 2, "part": 3, "failAt": 3}

    def inspect(name, deps):
        body = " ".join(f"[{op}] {op}({','.join(['0'] * calls.get(op, 0))});" for op in reversed(deps))
        return f"unverified proc {name}() uses [{','.join(deps)}] {{ {body} [] return 0; }}"

    first, second = list(calls)[::2], list(calls)[1::2]
    src.write_text("\n".join([
        "intent I() -> 0..0 { uses []; ensures result == 0; }",
        "unverified fn leaf implements I { return [] = 0; }",
        "intent Good() -> 0..0 { uses []; ensures result == 0; }",
        "fn good implements Good { return [] = 0; }",
        inspect("unused", ["byte"]), inspect("right", ["left", *second, *first]),
        inspect("left", ["leaf", "main", *first]), inspect("main", ["left", "right", "good", "part"])]))
    ctx = json.loads(invoke(clc, "context", src, "main"))
    right = json.loads(invoke(clc, "context", src, "right"))
    assert right["definition"]["uses"] == right["directEffects"]["calls"] == ["left", *second, *first]
    assert ctx["reachableEffects"] == dict(reads=[], writes=[], builtins=list(dict.fromkeys(["part", *first, *second])),
                                          exemptions=["leaf", "right", "left", "main"])
    assert json.loads(invoke(clc, "diagnose", src))["exemptions"] == ["leaf", "unused", "right", "left", "main"]
    assert json.loads(invoke(clc, "context", src, "leaf", "--locals"))["unverified"]
    assert not json.loads(invoke(clc, "context", src, "good", "--locals"))["unverified"]
    assert json.loads(invoke(clc, "context", src, "good"))["reachableEffects"]["exemptions"] == []
    invoke(clc, "check", src, "--strict", error="unverified-forbidden")

    program = """
buffer cell[2];
buffer offset[1];
unverified proc load() uses [cell,offset] {
    [cell,offset] return cell[offset[0]];
}
unverified proc cycle(n) uses [load,cycle] {
    [n] if (n>0) { [cycle,n] return cycle(n-1); }
    [load] return load();
}
unverified proc main() uses [cycle,num] {
    [num,cycle] num(cycle(1));
    [] return 0;
}"""
    src.write_text(program, encoding="utf-8")
    lock.write_bytes(invoke(clc, "effects", src))
    ctx = json.loads(invoke(clc, "context", src, "main", "--require-effects", lock))
    assert ctx["directEffects"]["reads"] == ctx["directEffects"]["writes"] == []
    assert ctx["reachableEffects"] == dict(reads=["cell", "offset"], writes=[],
                                           builtins=["num"], exemptions=["load", "cycle", "main"])
    update = program.replace("return cell[offset[0]];", "cell[offset[0]] = 1; [] return 1;")
    src.write_text(update, encoding="utf-8")
    ctx = json.loads(invoke(clc, "context", src, "main"))
    assert ctx["reachableEffects"]["reads"] == ["offset"] and ctx["reachableEffects"]["writes"] == ["cell"]
    invoke(clc, "emit-c", src, "main", "--require-effects", lock, error="effect-mismatch")
    src.write_text(program.replace("cell[2]", "cell[3]"), encoding="utf-8")
    invoke(clc, "check", src, "--require-effects", lock, error="effect-mismatch")
    src.write_text(sample.replace("[] var i:", "[] var extra[9] = 0; [] var i:"), encoding="utf-8")
    ctx = json.loads(invoke(clc, "context", src, "store", "--strict"))
    assert ctx["directEffects"]["localCells"] == 4 and ctx["directEffects"]["peakCells"] == 13
    assert ctx["reachableEffects"]["exemptions"] == []


def check_units():
    src, graph = work / "typed.cl", work / "typed.json"
    typed = (root / "examples/units.cl").read_text(encoding="utf-8")
    src.write_text(typed, encoding="utf-8")
    graph.write_bytes(invoke(clc, "graph", src, "--strict"))
    src.write_bytes(invoke(clc, "source", graph, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph.read_bytes()
    assert invoke(clc, "run", graph, "onShelf", "7", "3", "--strict").strip() == b"6"
    assert b"Packs" not in invoke(clc, "emit-c", src, "onShelf", "--strict")
    lock = work / "units.lock"
    lock.write_bytes(invoke(clc, "contracts", src, "--strict"))
    src.write_text(typed.replace("@Shelf", "@Other"), encoding="utf-8")
    invoke(clc, "check", src, "--require-contracts", lock, error="contract-mismatch")

    for old, new in [
        ("inventory[shelf] = twice(packs)", "inventory[packs] = twice(shelf)"),
        ("[inventory,shelf] var amount: 0..14 @Packs = inventory[shelf]",
         "[inventory,packs] var amount: 0..14 @Packs = inventory[packs]"),
        ("let total @Packs", "let total @Shelf"),
        ("packs + packs;\n}\nproc", "packs + shelf;\n}\nproc"),
        ("shelf: 0..7 @Shelf", "shelf: 0..7"),
        ("inventory[8 @Shelf]: 0..14 @Packs", "inventory[8 @Shelf]: 0..14 @Shelf"),
        ("[total] = total;", "[total] = total / total;"),
        ("twice(packs)", "twice(1 == 1 ? packs : shelf)"),
    ]:
        assert old in typed
        src.write_text(typed.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "onShelf", error="unit-mismatch")
    src.write_text(typed.replace("packs * 2", "packs * packs"), encoding="utf-8")
    invoke(clc, "check", src, error="unit-mismatch")
    data = json.loads(graph.read_bytes())
    data["functions"][0]["nodes"][0]["unit"] = "Other"
    graph.write_text(json.dumps(data), encoding="utf-8")
    invoke(clc, "check", graph, error="unit-mismatch")


def test():
    src = work / "count.cl"
    src.write_text(sample, encoding="utf-8")
    assert b"(3 symbolic paths)" in invoke(clc, "check", src, "--strict")
    graph = invoke(clc, "graph", src, "--strict")
    ir = work / "graph.json"
    ir.write_bytes(graph)
    src.write_bytes(invoke(clc, "source", ir, "--strict"))
    assert invoke(clc, "graph", src, "--strict") == graph
    assert json.loads(invoke(clc, "context", src, "countTo"))["symbol"]["kind"] == "proc"
    code = invoke(clc, "emit-c", src, "store", "--strict")
    assert b"invariant" not in code and b"decreases" not in code
    (work / "count.c").write_bytes(code)
    if msvc in ("1", "TRUE", "ON"):
        invoke(cc, "/nologo", "/std:c11", "count.c", "/Fecount.exe")
    else:
        invoke(cc, "-std=c11", "-O2", "count.c", "-o", "count.exe")
    for n, j in [(0, 3), (1, 2), (111, 0)]:
        args = str(n), str(j)
        native = invoke(work / "count.exe", *args).strip()
        assert invoke(clc, "run", src, "store", *args, "--strict").strip() == native == str(n).encode()

    def change(old, new, error):
        assert old in sample
        src.write_text(sample.replace(old, new), encoding="utf-8")
        invoke(clc, "emit-c", src, "store", "--strict", error=error)

    change("i <= n;", "i < n;", "loop-invariant")
    change("invariant [i,n] i <= n;", "", "loop-invariant")
    change("decreases [n,i] n - i;", "", "loop-decreases")
    change("i = i + 1;", "i = i;", "loop-decreases")
    change("i = i + 1;", "i = i + 2;", "local-range")
    change("n - i;", "i - n;", "loop-decreases")
    change("i <= n;", "i <= n && i <= 1;", "loop-invariant")
    change("invariant [i,n]", "invariant [i]", "missing-dependency")
    change("decreases [n,i]", "decreases [n,i,other]", "unused-dependency")
    change("i = i + 1;", "n = i + 1;", "immutable")
    change("i = i + 1;", "i = i + 2147483647;", "overflow")
    change("cells[index] =", "cells[index+1] =", "index-range")
    change("return cells[index];", "return cells[index-1];", "index-range")
    change("return cells[index];", "return cells;", "type")
    change("return cells[index];", "return cells[0];", "unused-dependency")
    change("[cells,index,countTo,n]", "[index,countTo,n]", "missing-dependency")
    change("uses [Count]", "uses []", "missing-dependency")
    change("cells[4]", "cells[1025]", "array-size")
    change("cells[4]", "cells[0]", "array-size")
    change("cells[4]: 0..1000000000 = 0", "cells[4]: 0..1000000000 = 1", "zero-initializer")
    change("[i] return i;", "[i] if (i>0) { [i] return i; }", "missing-return")
    change("[i] return i;", "[i] return i; [] return 0;", "dead-node")
    change("[i] return i;", "[] if (1==1) { [] var t=0; } [t] return t;", "unknown")
    change("[i] return i;", "[i] return i - i;", "proof-required")
    change("[cells,index] return", "[cells] cells[0] = 0; [cells,index] return", "proof-required")

    # A mutation in a nested branch must invalidate the initial zero summary.
    poisoned = sample.replace("[] var i:", "[] var a[1]: 0..1 = 0; [] var i:").replace(
        "[i] i = i + 1;", "[i] if (i==0) { [a] a[0] = 1; } [i] i = i + 1;").replace(
        "[i] return i;", "[a] if (a[0]!=0) { [] return 0; } [i] return i;")
    src.write_text(poisoned, encoding="utf-8")
    invoke(clc, "check", src, "--strict", error="proof-required")

    with_branch = sample.replace("[] var cells", """
        [n] if (n == 0) { [] return 0; }
        [] var cells""").replace("cells[4]", "cells[5]").replace(
        "[cells,index] return", "[cells] cells[4] = 1; [cells,index] return")
    src.write_text(with_branch, encoding="utf-8")
    assert invoke(clc, "run", src, "store", "8", "2", "--strict").strip() == b"8"
    data = json.loads(graph)
    data["functions"][0]["unverified"] = True
    ir.write_text(json.dumps(data), encoding="utf-8")
    invoke(clc, "check", ir, error="contract")
    data["functions"][0]["unverified"] = False
    data["functions"][0]["body"][1][3][3] = 1
    ir.write_text(json.dumps(data), encoding="utf-8")
    invoke(clc, "check", ir, error="unused-dependency")


with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    test()
    check_strings()
    check_string_loop_entry()
    check_bytes()
    check_projected_indices()
    check_units()
    check_local_context()
    check_expression_links()
    check_effects()
    check_module()
    check_lifetimes()
    check_diagnostics()
    check_intent()
    check_guard_demands()
    check_expression_identity()
    check_exact_equations()
    check_multiples()
    check_operator_binding()
    check_lexing()
    check_i64()
    check_integer_steps()
    check_affine_orders()
    check_correlated_products()
    check_partial_products()
    check_division_witness()
    check_division_forms()
    check_order()
    check_order_reductions()
    check_decimal_slices()
    check_contract_orders()
    check_equality_paths()
    check_path_replay()
    check_candidate_sets()
    check_views()
    check_entry_arguments()
    check_slices()
    check_window_proofs()
    check_disjoint_slices()
    check_sample_cell()
    check_array_preconditions()
    check_read_hints()
    check_updates()
    check_loop_updates()
    check_loop_history()
    check_array_regions()
    check_multi_updates()
    check_buffer_calls()
    check_parallel()
    check_token_cursor()
    check_capacity()
    check_assertions()
    check_scaled_ranges()
    check_procedure_splits()
    check_proof_continuations()
    check_lengths()
    check_dimensions()
    check_name_binding()
    check_frame_entry()
    check_local_schedule()
    check_dependency_lists()
    check_expression_capacity()
    check_statement_capacity()
    check_tables()
    check_literal_order()
    check_deep_source()
    check_depth_and_roundtrip()

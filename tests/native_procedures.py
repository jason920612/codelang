"""Exercise the opt-in procedure backend on the host, without a C toolchain."""
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"


def check(work, clc):
    driver = [sys.executable, "-B", "-S", ROOT / "tools/build.py"]
    exe = work / "procedure program.exe"

    def run(*args, status=0):
        p = subprocess.run(args, cwd=work, env=dict(os.environ, PATH=""),
                           capture_output=True, timeout=20)
        assert p.returncode == status, (args, p)
        return p

    def build(source):
        return run(*driver, source, "main", "--clc", clc, "--allow-procedures", "-o", exe)

    def expect(args, output, error=None):
        p = run(exe, *map(str, args), status=1 if error else 0)
        assert p.stdout == output, (args, p)
        assert p.stderr == (f"runtime: {error}\n".encode() if error else b""), (args, p)

    seq = EXAMPLES / "sequence.cl"
    denied = run(*driver, seq, "main", "--clc", clc, "-o", exe, status=1)
    assert not exe.exists() and b"without raw procedures" in denied.stderr
    denied = run(*driver, seq, "main", "--clc", clc, "--allow-procedures", "--strict", "-o", exe, status=1)
    assert not exe.exists() and b"cannot be combined" in denied.stderr
    build(seq)
    expect([], b"7\n")

    stream = EXAMPLES / "stream.cl"
    build(stream)
    expect([], b"name=\n")
    expect(["\u5c0f\u6797 🙂"], "name=\u5c0f\u6797 🙂\n".encode())
    expect(["x" * 4090], b"name=" + b"x" * 4090 + b"\n")
    expect(["x" * 4091], b"", "precondition")
    expect(["x" * 4097], b"", "string-length")

    # x and y get the first two handles. The skipped literal and the
    # streamed result allocate none. A normal call interns its result once.
    source = work / "test.cl"
    source.write_text(stream.read_text(encoding="utf-8").split("unverified proc")[0] + r'''
unverified proc main() uses [put,num,fieldLine,nargs] {
    [] var x = 0 ? "skip" : "x";
    [] var y = "y";
    [put,fieldLine,x,y] stream put(fieldLine(x,y));
    [num] num("after");
    [num,fieldLine,x,y] num(fieldLine(x,y));
    [num] num("x=y\n");
    [num] num("");
    [nargs] if (nargs()>1) { [put] put(-1); }
    [] return 0;
}
''', encoding="utf-8")
    build(source)
    expect([], b"x=y\n3440")
    expect(["bad"], b"x=y\n3440", "invalid text")

    # Read a saved local after recursion. The limit includes main and sum(0).
    source.write_text("""unverified proc sum(n) uses [sum] {
    [n] if (!n) { [] return 0; }
    [n] var saved = n;
    [sum,n,saved] return sum(n-1)+saved;
}
unverified proc main() uses [num,number,arg,sum] {
    [number,arg] var n = number(arg(1));
    [number,arg] var x = number(arg(2));
    [number,arg] var y = number(arg(3));
    [n] if (n) { [num,sum,n] num(sum(n)); [num,x,y] num(x/y); }
    [num,x,y] num(x%y);
    [num,x,y] num(x+y);
    [] return 0;
}
""")
    build(source)
    expect([382, -7, 3], b"73153-2-1-4")
    expect([383, 0, 1], b"", "call depth")
    expect([1, 1, 0], b"1", "invalid division")
    expect([0, -(1 << 63), -1], b"", "invalid remainder")
    expect([0, (1 << 63) - 1, 1], b"0", "addition overflow")

    # Echoes distinguish left-to-right evaluation, guard timing and whether
    # a rejected destination was checked before evaluating its RHS.
    source.write_text("""intent Copy(dst[2]:0..9, tag:0..9, src[2]:0..9, end:0..9) -> 0..9 {
    uses []; requires tag < end; updates dst[0] = src[1]; ensures result == src[0];
}
proc copy implements Copy { [dst,src] dst[0] = src[1]; [src] return src[0]; }
buffer cells[4];
unverified proc echo(v) uses [num] { [num,v] num(v); [v] return v; }
unverified proc main() uses [cells,echo,copy,num,number,arg] {
    [number,arg] var x = number(arg(1));
    [number,arg] var y = number(arg(2));
    [cells] cells[1] = 5;
    [cells,number,arg] cells[3] = number(arg(3));
    [echo] if ((0 && echo(9)) || (5 || echo(9)) != 1) { [] return 9; }
    [x] if (x<0) { [cells,x,echo] cells[x] = echo(9); }
    [copy,cells,echo,x,y,number,arg]
        var first = copy(cells[echo(x),2],echo(7),cells[echo(y),2],echo(number(arg(4))));
    [num,first] num(first);
    [num,cells,x] num(cells[x]);
    [] return 0;
}
""")
    build(source)
    expect([0, 2, 4, 8], b"072804")
    expect([2, 0, 4, 8], b"270805")
    expect([0, 1, 4, 8], b"0718", "update-alias")
    expect([2, 1, 10, 8], b"2718", "update-alias")  # even before a range failure
    expect([0, 3, 4, 8], b"073", "buffer bounds")
    expect([-1, 0, 4, 8], b"", "buffer bounds")
    expect([0, 2, 10, 8], b"0728", "argument-range")
    expect([0, 2, 4, 7], b"0727", "precondition")

    # A contract-only change replaces the guard even on a full body hit.
    changed = source.read_text().replace("tag < end", "tag <= end")
    source.write_text(changed)
    assert b"compiled=0 reused=3 linked=1" in build(source).stderr
    expect([0, 2, 4, 7], b"072704")
    # A wider buffer changes main's bounds checks but neither callee.
    source.write_text(changed.replace("buffer cells[4]", "buffer cells[5]"))
    assert b"compiled=1 reused=2 linked=1" in build(source).stderr
    expect([0, 3, 4, 7], b"073740")


if __name__ == "__main__":
    if sys.platform in ("win32", "linux") and platform.machine().lower() in ("x86_64", "amd64"):
        (ROOT / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="native-procedures-") as folder:
            check(Path(folder), Path(sys.argv[1]).resolve())
    else:
        print("Native procedures require a Windows or Linux AMD64 host")

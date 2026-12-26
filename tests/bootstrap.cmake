# Operate only in the build tree. Compile the next generation using the
# installed compiler and a C toolchain, with no seed or original C frontend.
set(source "${ROOT}/compiler/compiler.cl")
set(work "${CMAKE_CURRENT_BINARY_DIR}/selftest")
file(MAKE_DIRECTORY "${work}")

function(translate dest)
  execute_process(COMMAND "${CLC}" ${ARGN} OUTPUT_FILE "${work}/${dest}"
    RESULT_VARIABLE rc ERROR_VARIABLE err TIMEOUT 20)
  if(NOT rc STREQUAL "0")
    message(FATAL_ERROR "Translation failed for ${dest}: ${rc} ${err}")
  endif()
endfunction()
function(equal a b)
  execute_process(COMMAND "${CMAKE_COMMAND}" -E compare_files "${a}" "${b}" RESULT_VARIABLE rc)
  if(NOT rc STREQUAL "0")
    message(FATAL_ERROR "Different outputs: ${a} and ${b}")
  endif()
endfunction()
function(native name)
  if(MSVC_CC)
    set(args /nologo "/I${ROOT}/bootstrap" "${name}.c" "/Fe${name}.exe")
  else()
    set(args -std=c11 ${GENERATED_C_FLAG} "-I${ROOT}/bootstrap" "${name}.c" -o "${name}.exe")
  endif()
  execute_process(COMMAND "${CC}" ${args} WORKING_DIRECTORY "${work}" RESULT_VARIABLE rc TIMEOUT 60)
  if(NOT rc STREQUAL "0")
    message(FATAL_ERROR "Failed C build of ${name}")
  endif()
endfunction()
function(assert_run expected pattern)
  execute_process(COMMAND ${ARGN} RESULT_VARIABLE rc OUTPUT_VARIABLE stdout ERROR_VARIABLE stderr TIMEOUT 20)
  if(NOT rc STREQUAL "${expected}" OR NOT "${stdout}${stderr}" MATCHES "${pattern}")
    message(FATAL_ERROR "${ARGN} expected ${expected}/${pattern}, got ${rc} ${stdout} ${stderr}")
  endif()
endfunction()

equal(second.c third.c)
translate(fourth.c emit-c "${source}" main)
equal(third.c "${work}/fourth.c")
translate(graph.json graph "${source}")
# Neither export carries the project policy. Reapply the reviewed locks
# on both reads so equal C cannot hide a change to the declaration graph.
set(locks --require-contracts "${ROOT}/compiler/contracts.json" --require-effects "${ROOT}/compiler/effects.json")
translate(recovered.cl source "${work}/graph.json" ${locks})
translate(restored.c emit-c "${work}/recovered.cl" main ${locks})
equal(third.c "${work}/restored.c")
native(fourth)
assert_run(0 "VERIFIED digit.*VERIFIED alpha.*VERIFIED retSlot.*VERIFIED peak.*VERIFIED prec.*EXEMPT" "${work}/fourth.exe" check "${source}")
assert_run(0 "^50[\r\n]" "${work}/fourth.exe" run "${ROOT}/examples/checkout.cl" checkout 80 30)
assert_run(1 "postcondition" "${work}/fourth.exe" check "${ROOT}/examples/wrong.cl")

# A changed compiler must actually propagate a changed diagnostic to its child.
include("${ROOT}/bootstrap/sources.cmake")
flat_compiler("${source}" compiler)
string(REPLACE "params + (nodes - 1)" "params + nodes" broken "${compiler}")
file(WRITE "${work}/change.cl" "${broken}")
assert_run(1 "output-range.*retSlot" "${CLC}" check "${work}/change.cl")
string(REPLACE "live > prior ? live : prior" "live > prior ? prior : live" broken "${compiler}")
file(WRITE "${work}/change.cl" "${broken}")
assert_run(1 "(proof-required|postcondition).*ScratchPeak" "${CLC}" check "${work}/change.cl")
string(REPLACE "a == 38 ? (b == 38 ? 3" "a == 38 ? (b == 38 ? 2" broken "${compiler}")
file(WRITE "${work}/change.cl" "${broken}")
assert_run(1 "(proof-required|postcondition).*Precedence" "${CLC}" check "${work}/change.cl")
string(REPLACE "EXEMPT " "SELFTEST " changed "${compiler}")
file(WRITE "${work}/probe.cl" "${changed}")
translate(probe.c emit-c "${work}/probe.cl" main)
# Reuse the generated compiler. Only the original literals and the fixed
# spellings on the text path may be interned, never a run or an escape.
file(READ "${work}/probe.c" generated)
file(WRITE "${work}/probe.c" "#define main cl_probe_main\n" "${generated}" [=[

#undef main
static int check_literal(V id) {
    const unsigned char *bytes=(const unsigned char *)cl_ptr(id);
    char expected[4*4096+3];
    size_t n=0;
    expected[n++]='"';
    for (size_t i=0; i<(size_t)cl_len[id]; ++i) {
        unsigned c=bytes[i];
        if (c<32 || c>=127 || c=='?' || c=='"' || c=='\\') {
            snprintf(expected+n,5,"\\%03o",c);
            n+=4;
        } else expected[n++]=(char)c;
    }
    expected[n++]='"';
    b_val[1]=id;
    z_capture();
    z_showExpr(1,2);
    char *out=cl_take_capture();
    int ok=cl_written==n && !memcmp(out,expected,n);
    free(out);
    return ok;
}
int main(int argc, char **argv) {
    if (argc!=2 || strcmp(argv[1],"full-literal")) return cl_probe_main(argc,argv);
    unsigned char input[4096];
    for (size_t i=0; i<sizeof input; i++) input[i]=(unsigned char)(i%255+1);
    input[4095]='7'; /* Final one-byte run immediately after an escape. */
    V mixed=cl_intern((const char *)input,sizeof input);
    memset(input,'?',sizeof input);
    V escaped=cl_intern((const char *)input,sizeof input);
    memset(input,'a',sizeof input);
    V plain=cl_intern((const char *)input,sizeof input);
    b_op[1]=cl_s("text");
    cl_s("num"); cl_s("id"); cl_s("call"); cl_s("\""); cl_s("01234567");
    cl_last=STR_COUNT-1;
    cl_used=STR_BYTES;
    if (!check_literal(mixed) || !check_literal(escaped) ||
        !check_literal(plain) || !check_literal(0)) return 2;
    puts("full-literal");
    return 0;
}
]=])
native(probe)
assert_run(0 "^full-literal" "${work}/probe.exe" full-literal)
assert_run(0 "SELFTEST" "${work}/probe.exe" check "${source}")

# Both input forms should locate the invalid name, even when the next
# delimiter is on a different line.
file(WRITE "${work}/change.cl" "unverified proc num\n() uses [] { [] return 0; }\n")
assert_run(1 ":1: reserved num" "${CLC}" check "${work}/change.cl")
file(WRITE "${work}/change.cl" [=[
{"version":2,"functions":[],"buffers":[],"procedures":[
{"unverified":true,"proc":"num","args":[],"uses":[],"body":[[[],"return",0]]}]}
]=])
assert_run(1 ":2: reserved num" "${CLC}" check "${work}/change.cl")

# A stored destination, an earlier argument, then two operands. The lazy
# branch reuses its caller's storage. Effects in the skipped branch must not run.
file(WRITE "${work}/change.cl" [=[
unverified proc zero() uses [] { [] return 0; }
buffer data[3];
unverified proc step(x) uses [data] {
    [data,x] data[0] = data[0]*10+x;
    [x] return x;
}
unverified proc pair(x,y) uses [] {
    [x,y] return 10*x+y;
}
unverified proc main() uses [data,step,pair,zero,num] {
    [data,step,pair,zero] data[step(1)] = pair(step(2),zero() ? step(9) : step(3)+step(4));
    [num,data] num(data[0]);
    [num,data] num(data[1]);
    [] return 0;
}
]=])
translate(graph.json graph "${work}/change.cl")
translate(recovered.cl source "${work}/graph.json")
translate(restored.c emit-c "${work}/recovered.cl" main)
translate(scratch.c emit-c "${work}/change.cl" main)
equal("${work}/scratch.c" "${work}/restored.c")
file(READ "${work}/scratch.c" generated)
foreach(wanted "z_zero(void){cl_enter();" "z_main(void){V t[4];")
  string(FIND "${generated}" "${wanted}" index)
  if(index EQUAL -1)
    message(FATAL_ERROR "Unexpected scratch layout, missing ${wanted}")
  endif()
endforeach()
native(scratch)
assert_run(0 "^123427$" "${work}/scratch.exe")

# The two calls differ by exactly one live slot at the 64-word boundary.
function(nested_calls expected)
  set(e "9")
  foreach(i RANGE 1 9)
    set(e "pick(0,0,0,0,0,0,0,${e})")
  endforeach()
  if(expected EQUAL 1)
    set(e "pick(0,${e},0,0,0,0,0,0)")
  endif()
  file(WRITE "${work}/change.cl"
    "unverified proc pick(a,b,c,d,e,f,g,h) uses [] { [h] return h; }\n"
    "unverified proc main() uses [pick] { [pick] return ${e}; }\n")
  if(expected EQUAL 0)
    translate(deep.c emit-c "${work}/change.cl" main)
    native(deep)
    assert_run(9 ".*" "${work}/deep.exe")
  else()
    assert_run(1 "temporary slots" "${CLC}" check "${work}/change.cl")
  endif()
endfunction()
nested_calls(0)
nested_calls(1)

set(seq "${ROOT}/examples/sequence.cl")
translate(sequence.c emit-c "${seq}" main)
native(sequence)
assert_run(0 "^7[\r\n]" "${work}/sequence.exe")
file(READ "${seq}" original)
function(change old new)
  string(REPLACE "${old}" "${new}" changed "${original}")
  file(WRITE "${work}/change.cl" "${changed}")
endfunction()
change("[values,i]" "[i]")
assert_run(1 "missing-dependency" "${CLC}" check "${work}/change.cl")
change("uses [values,selected" "uses [values")
assert_run(1 "missing-dependency" "${CLC}" check "${work}/change.cl")
change("unverified proc" "proc")
assert_run(1 "expected" "${CLC}" check "${work}/change.cl")
change("values[4]" "values[3]")
translate(bounds.c emit-c "${work}/change.cl" main)
native(bounds)
assert_run(1 "buffer bounds" "${work}/bounds.exe")
file(WRITE "${work}/change.cl" [=[
buffer data[1];
unverified proc side() uses [num] { [num] num(99); [] return 5; }
unverified proc main() uses [data,side] {
    [data,side] data[1] = side();
    [] return 0;
}
]=])
translate(order.c emit-c "${work}/change.cl" main)
native(order)
execute_process(COMMAND "${work}/order.exe" RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 5)
if(NOT rc STREQUAL "1" OR NOT "${out}" STREQUAL "" OR NOT err MATCHES "buffer bounds")
  message(FATAL_ERROR "The RHS must not run after an invalid destination: ${rc} / ${out} / ${err}")
endif()
file(WRITE "${work}/change.cl" [=[
unverified proc main() uses [put] { [put] put("??=??/123"); [] return 0; }
]=])
translate(literal.c emit-c "${work}/change.cl" main)
native(literal)
assert_run(0 "^[?][?]=[?][?]/123$" "${work}/literal.exe")

# Both four-byte keys hash to the last bucket. The second must wrap to
# zero. Exhaust the two independent capacities in separate processes.
file(WRITE "${work}/intern.c" [=[
#include "cl_runtime.h"
int main(int argc, char **argv) {
    if (argc==3 && !strcmp(argv[1],"baseline")) {
        char block[4096];
        memset(block,'x',sizeof block);
        z_capture();
        cl_write(block,sizeof block);
        cl_write("a",1);
        V match=z_matchFile(cl_s(argv[2]));
        if (cl_capture) return 2;
        z_num(match);
        return 0;
    }
    if (argc != 2 || cl_s("") != 0) return 2;
    cl_ac=argc;
    cl_av=argv;
    if (!strcmp(argv[1],"frames")) {
        for (int i=0; i<384; ++i) cl_enter();
        for (int i=0; i<384; ++i) if (cl_leave(LLONG_MIN)!=LLONG_MIN) return 2;
        if (cl_depth) return 2;
        fputs("unwound ",stderr);
        cl_leave(0);
        return 2;
    }
    if (!strcmp(argv[1],"depth")) {
        for (int i=0; i<384; ++i) cl_enter();
        fputs("full ",stderr);
        cl_enter();
        return 2;
    }
    if (!strcmp(argv[1],"stream")) {
        z_capture();
        z_num(LLONG_MIN);
        if (z_number(z_finish())!=LLONG_MIN) return 2;
        z_capture();
        if (z_finish()!=0) return 2;
        cl_body_limit=5;
        z_capture();
        z_put(cl_s("12345"));
        if (!cl_capture || cl_written!=5) return 2;
        z_num(6);
        if (cl_capture || cl_body_limit!=-1) return 2;
        z_put(cl_s("7"));
        return 0;
    }
    if (!strcmp(argv[1],"capacity")) {
        static char chunk[4096];
        memset(chunk,'a',sizeof chunk);
        z_capture();
        for (int i=0; i<STR_BYTES/4096; ++i) cl_write(chunk,sizeof chunk);
        char *out=cl_take_capture();
        if (cl_written!=STR_BYTES || strlen(out)!=STR_BYTES || cl_capture) return 2;
        free(out);
        z_capture();
        for (int i=0; i<STR_BYTES/4096; ++i) cl_write(chunk,sizeof chunk);
        fputs("exact ",stderr);
        cl_write("b",1);
        return 2;
    }
    if (!strcmp(argv[1],"codec")) {
        unsigned char payload[4096];
        for (int i=0; i<4096; ++i) payload[i]=(unsigned char)(32+i%224);
        payload[0]='\t'; payload[1]='\n'; payload[2]='\r';
        V id=cl_intern((const char *)payload,sizeof payload);
        z_capture();
        z_quote(id);
        V q=z_finish();
        if (z_byte(q,0)!='"' || z_byte(q,z_len(q)-1)!='"') return 2;
        V raw=z_part(q,1,z_len(q)-2);
        if (z_decode(raw)!=id) return 2;
        z_capture();
        z_put(raw);
        z_put(cl_s("a"));
        fputs("decoded ",stderr);
        z_decode(z_finish());
        return 2;
    }
    if (!strcmp(argv[1],"args")) {
        if (z_nargs()!=2 || strcmp(cl_ptr(z_arg(1)),"args")) return 2;
        z_arg(z_nargs());
        return 2;
    }
    if (!strcmp(argv[1],"negative")) { z_arg(LLONG_MIN); return 2; }
    V a = cl_s("cAYc");
    V b = cl_s("cAZD");
    if (a != 1 || b != 2 || cl_map[STR_BUCKETS-1] != a || cl_map[0] != b) return 2;
    if (z_part(a,1,2) != 3 || cl_s("AY") != 3 || strcmp(cl_ptr(a),"cAYc")) return 2;
    if (!strcmp(argv[1],"nul")) { cl_intern("a\0b",3); return 2; }
    if (!strcmp(argv[1],"ids")) {
        // Base-31 digits give distinct buckets 35851 + id. No probing
        // through a growing cluster when filling all remaining handles.
        char key[5] = {0};
        for (int id=4; id<STR_COUNT; ++id) {
            int q = id;
            for (int j=3; j>=0; --j) { key[j] = (char)('0' + q%31); q /= 31; }
            if (cl_intern(key,4) != id) return 2;
        }
        if (cl_s(key) != STR_COUNT-1 || cl_used >= STR_BYTES) return 2;
    } else if (!strcmp(argv[1],"bytes")) {
        static char text[STR_BYTES];
        // Empty string, two keys, slice and the final terminator.
        size_t n = STR_BYTES - (1+5+5+3+1);
        memset(text,'x',n);
        if (cl_intern(text,n) != 4 || cl_used != STR_BYTES || z_len(4) != (V)n ||
            memcmp(cl_ptr(4),text,n+1) || cl_intern(text,n) != 4) return 2;
    } else return 2;
    if (cl_s("cAYc") != a || cl_s("cAZD") != b || z_part(a,1,2) != 3 || cl_s("") != 0) return 2;
    fprintf(stderr,"full-%s ",argv[1]);
    cl_s("new");
    return 2;
}
]=])
native(intern)
assert_run(1 "^unwound runtime: call depth" "${work}/intern.exe" frames)
assert_run(1 "^full runtime: call depth" "${work}/intern.exe" depth)
assert_run(0 "^1234567$" "${work}/intern.exe" stream)
assert_run(1 "^exact runtime: capture capacity" "${work}/intern.exe" capacity)
assert_run(1 "^decoded runtime: invalid string literal" "${work}/intern.exe" codec)
string(REPEAT "x" 4096 prefix)
file(WRITE "${work}/baseline" "${prefix}a\r\n")
assert_run(0 "^1$" "${work}/intern.exe" baseline "${work}/baseline")
foreach(suffix "" "b" "a\n!")
  file(WRITE "${work}/baseline" "${prefix}${suffix}")
  assert_run(0 "^0$" "${work}/intern.exe" baseline "${work}/baseline")
endforeach()
assert_run(1 "^runtime: buffer bounds" "${work}/intern.exe" args)
assert_run(1 "^runtime: buffer bounds" "${work}/intern.exe" negative)
assert_run(1 "^runtime: NUL in text" "${work}/intern.exe" nul)
foreach(resource ids bytes)
  assert_run(1 "^full-${resource} runtime: text capacity" "${work}/intern.exe" "${resource}")
endforeach()

change("i + 1;" "i + 101;")
translate(boundary.c emit-c "${work}/change.cl" main)
native(boundary)
assert_run(1 "argument-range" "${work}/boundary.exe")

# Only synthetic timestamps. No network, clock, account or broker dependencies.
set(quote "${ROOT}/examples/offline/quote_age.cl")
translate(fresh.c emit-c "${quote}" fresh)
native(fresh)
function(fresh now quoted expected)
  assert_run(0 "^${expected}[\r\n]" "${CLC}" run "${quote}" fresh ${now} ${quoted})
  assert_run(0 "^${expected}[\r\n]" "${work}/fresh.exe" ${now} ${quoted})
endfunction()
fresh(1000 940 1)
fresh(1000 939 0)
fresh(1000 1000 1)
fresh(1000 1001 0)
fresh(0 0 1)
fresh(0 2147483647 0)
fresh(2147483647 0 0)
fresh(2147483647 2147483587 1)
assert_run(2 ".*" "${work}/fresh.exe" -1 0)
assert_run(2 ".*" "${work}/fresh.exe" 2147483648 0)

# Keep failures inspectable, remove known scratch files on success.
foreach(name fourth probe scratch deep sequence bounds boundary literal intern order fresh)
  file(REMOVE "${work}/${name}.exe" "${work}/${name}.c" "${work}/${name}.obj")
endforeach()
foreach(name graph.json recovered.cl restored.c change.cl probe.cl)
  file(REMOVE "${work}/${name}")
endforeach()

# The original C front end does not share a parser or proof engine with clc.
set(core "${ROOT}/compiler/contracts.cl")
foreach(input "${core}" "${ROOT}/examples/checkout.cl" "${ROOT}/examples/square.cl"
              "${ROOT}/examples/offline/quote_age.cl")
  execute_process(COMMAND "${REFERENCE}" graph "${input}" RESULT_VARIABLE r OUTPUT_VARIABLE a)
  execute_process(COMMAND "${CLC}" graph "${input}" --strict RESULT_VARIABLE s OUTPUT_VARIABLE b)
  if(NOT r STREQUAL "0" OR NOT s STREQUAL "0" OR NOT a STREQUAL b)
    message(FATAL_ERROR "C and Codelang disagree on ${input}")
  endif()
endforeach()

file(READ "${core}" original)
set(sample "${CMAKE_CURRENT_BINARY_DIR}/reference-rule.cl")
function(reject from to pattern)
  string(REPLACE "${from}" "${to}" changed "${original}")
  file(WRITE "${sample}" "${changed}")
  foreach(exe "${REFERENCE}" "${CLC}")
    execute_process(COMMAND "${exe}" check "${sample}" RESULT_VARIABLE rc ERROR_VARIABLE err OUTPUT_QUIET)
    if(NOT rc STREQUAL "1" OR NOT err MATCHES "${pattern}")
      message(FATAL_ERROR "${exe} accepted an invalid core or reported an unexpected error: ${err}")
    endif()
  endforeach()
endfunction()
reject("[params,nodes]" "[nodes]" "missing-dependency")
reject("[c,alpha,digit]" "[c,alpha]" "missing-dependency")
reject("uses [IdentifierStart,Digit];" "uses [IdentifierStart];" "missing-dependency")
reject("alpha(c) == 1 ? 1 : digit(c)" "alpha(c)" "unused-dependency")
reject("fn alpha implements" "fn digit implements" "duplicate")
reject("params + (nodes - 1)" "params + nodes" "output-range")
reject("live > prior ? live : prior" "live > prior ? prior : live" "proof-required|postcondition")
reject("cost <= 1000000 - used" "cost < 1000000 - used" "proof-required|postcondition")

# Both the callee and the shared local follow their first use in source.
# The guarded divisions and remainder must never evaluate at zero.
set(original "intent Route(x:0..1,y:0..1) -> -1..1 {
  uses [Subtract]; requires x==0 || (1/x==1 && y==0); ensures result==x-y;
}
fn route implements Route {
  let diff [x,sub,tail] = sub(x,tail);
  let tail [y] = y!=0 && 1/y==1 ? 1%y+1 : 0;
  return [diff,tail] = diff+tail-tail;
}
intent Subtract(a:0..1,b:0..1) -> -1..1 { uses []; ensures result==a-b; }
fn sub implements Subtract { return [a,b] = a-b; }")
file(WRITE "${sample}" "${original}")
function(resolved_case status pattern mode)
  foreach(exe "${REFERENCE}" "${CLC}")
    execute_process(COMMAND "${exe}" "${mode}" "${sample}" ${ARGN} RESULT_VARIABLE rc
      OUTPUT_VARIABLE out ERROR_VARIABLE err OUTPUT_STRIP_TRAILING_WHITESPACE TIMEOUT 10)
    if(NOT rc STREQUAL "${status}" OR NOT "${out}${err}" MATCHES "${pattern}")
      message(FATAL_ERROR "${exe} ${mode} ${ARGN} expected ${pattern}, got ${rc}: ${out}${err}")
    endif()
  endforeach()
endfunction()
resolved_case(0 "sub implements Subtract.*route implements Route" check)
resolved_case(0 "^-1$" run route 0 1)
resolved_case(0 "^1$" run route 1 0)
resolved_case(1 "precondition" run route 1 1)
resolved_case(1 "argument-range" run route 1 2)

# Reuse Route's forward call and reordered locals. Both printers must
# distinguish unary minus from subtraction.
string(REPLACE "a-b;" "a + -b;" fixture "${original}")
file(WRITE "${sample}" "${fixture}")
function(reference_output mode name)
  execute_process(COMMAND "${REFERENCE}" "${mode}" "${sample}" ${ARGN}
    RESULT_VARIABLE rc OUTPUT_VARIABLE text ERROR_VARIABLE err TIMEOUT 10)
  if(NOT rc STREQUAL "0" OR text STREQUAL "" OR NOT err STREQUAL "")
    message(FATAL_ERROR "Reference ${mode} failed (${rc}): ${err}")
  endif()
  set(${name} "${text}" PARENT_SCOPE)
endfunction()
reference_output(graph before)
file(WRITE "${sample}" "${before}")
reference_output(source rendered)
file(WRITE "${sample}" "${rendered}")
reference_output(graph after)
if(NOT before STREQUAL after OR NOT rendered MATCHES "a \\+ -\\(b\\)")
  message(FATAL_ERROR "Reference source changed the graph")
endif()
file(WRITE "${sample}" "${fixture}")

function(reference_exit code pattern)
  execute_process(COMMAND "${REFERENCE}" ${ARGN} RESULT_VARIABLE rc
    OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 10)
  if(NOT rc STREQUAL "${code}" OR NOT out STREQUAL "" OR NOT err MATCHES "${pattern}")
    message(FATAL_ERROR "Reference ${ARGN} returned ${rc}: ${out}${err}")
  endif()
endfunction()
reference_exit(2 "clc-reference run")
reference_exit(2 "clc-reference emit-c" emit-c "${sample}" route extra)
reference_exit(2 "clc-reference run" run "${sample}" route 0)
reference_exit(1 ":1: entry: unknown function absent" run "${sample}" absent)
foreach(bad -2147483649 2147483648 1x)
  reference_exit(1 ":1: input: expected i32, got '${bad}'" run "${sample}" route 0 "${bad}")
endforeach()

# Emit from the original declaration order, not the sorted graph.
if(NOT CC)
  find_program(CC NAMES cc gcc clang)
endif()
if(NOT CC)
  message(FATAL_ERROR "Supply -DCC=<C compiler> to check the reference C output")
endif()
get_filename_component(driver "${CC}" NAME_WE)
string(TOLOWER "${driver}" driver)
reference_output(emit-c program route)
file(WRITE "${sample}.c" "${program}")
if(MSVC_CC OR driver MATCHES "^(cl|clang-cl)$")
  set(flags /nologo "${sample}.c" "/Fo${sample}.obj" "/Fe${sample}.exe")
else()
  set(flags -std=c11 "${sample}.c" -o "${sample}.exe")
endif()
execute_process(COMMAND "${CC}" ${flags} RESULT_VARIABLE rc TIMEOUT 30)
file(REMOVE "${sample}.c" "${sample}.obj")
if(NOT rc STREQUAL "0")
  file(REMOVE "${sample}.exe")
  message(FATAL_ERROR "Reference C build failed with ${CC}: ${rc}")
endif()
# The standalone executable rejects every invalid input with status 2.
foreach(args "0;0;1" "0;1;0" "1;1;1" "1;1;2" "2;0" "1;0;1x")
  list(POP_FRONT args want)
  execute_process(COMMAND "${REFERENCE}" run "${sample}" route ${args}
    RESULT_VARIABLE status OUTPUT_VARIABLE expected ERROR_QUIET TIMEOUT 10)
  execute_process(COMMAND "${sample}.exe" ${args}
    RESULT_VARIABLE rc OUTPUT_VARIABLE actual ERROR_VARIABLE err TIMEOUT 10)
  if(NOT status STREQUAL want)
    file(REMOVE "${sample}.exe")
    message(FATAL_ERROR "Reference run ${args} returned ${status}, expected ${want}")
  endif()
  if(want)
    set(want 2)
  endif()
  if(NOT rc STREQUAL want OR NOT actual STREQUAL expected OR NOT err STREQUAL "")
    file(REMOVE "${sample}.exe")
    message(FATAL_ERROR "Reference C and run disagree for ${args}: ${rc} ${actual}${err}")
  endif()
endforeach()
file(REMOVE "${sample}.exe")

reject("requires x==0" "requires result==0" "unknown-value")
reject("result==a-b" "a==b" "contract")
reject("sub(x,tail)" "sub(x==0,tail)" "type")
reject("sub(x,tail)" "sub(x)" "arity")
reject("tail [y] = y!=0 && 1/y==1 ? 1%y+1 : 0" "tail [diff] = diff" "cycle")
reject("return [a,b]" "let stale [a] = a; return [a,b]" "dead-node")
string(REPLACE "uses []" "uses [Route]" original "${original}")
reject("return [a,b] = a-b" "return [route,a,b] = route(a,b)" "cycle")

# Import either side of a proved equality. The output interval alone
# cannot establish the copy, and an exempt postcondition is no evidence.
set(original "intent Keep(x:0..2) -> 0..2 { uses []; ensures x==result; }
fn keep implements Keep { return [x] = x; }
intent Copy(x:0..2) -> 0..2 { uses [Keep]; ensures result==x; }
fn copy implements Copy { return [x,keep] = keep(x); }")
file(WRITE "${sample}" "${original}")
resolved_case(0 "copy implements Copy" check)
reject("fn keep" "unverified fn keep" "proof-required")
reject("x==result" "result==result" "proof-required|intent-uniqueness-unproved")

# The first half contains no legal input. At the upper cut only the
# second singleton is admitted. Neither endpoint subtraction may wrap.
foreach(cut -2147483648 -2147483647 2147483647)
  file(WRITE "${sample}" "intent One(x:-2147483648..2147483647) -> 0..0 {
    uses []; requires x>2147483646; ensures result==0;
  } fn one implements One { return [] = 0; proof { split x at ${cut}; } }")
  if(cut EQUAL -2147483648)
    resolved_case(1 "invalid-proof" check)
  else()
    resolved_case(0 "one implements One" check)
  endif()
endforeach()

# Comments are source-only. A quoted 63-byte identifier needs both
# delimiters in the scanner. Preserve left-associative subtraction,
# unary minus and the order of nested conditional branches.
string(REPEAT "n" 61 stem)
set(name "_${stem}9")
set(expr "x!=y ? -x : y==0 ? 1-1-1 : y-x")
set(text "// leading comment
intent I(x:0..1,y:0..1) -> -1..1 { uses []; ensures result==(${expr}); }
fn ${name} implements I { return [y,x] = ${expr}; proof { split x at 1; } } // trailing comment")
function(compare_graph source output)
  file(WRITE "${sample}" "${source}")
  execute_process(COMMAND "${CLC}" graph "${sample}" --strict RESULT_VARIABLE rc OUTPUT_VARIABLE wire TIMEOUT 10)
  if(NOT rc STREQUAL "0")
    message(FATAL_ERROR "Could not encode ${output} fixture")
  endif()
  foreach(input source wire)
    file(WRITE "${sample}" "${${input}}")
    execute_process(COMMAND "${REFERENCE}" graph "${sample}" RESULT_VARIABLE rc OUTPUT_VARIABLE actual TIMEOUT 10)
    if(NOT rc STREQUAL "0" OR NOT actual STREQUAL wire)
      message(FATAL_ERROR "Reference mismatch in ${output} (${input})")
    endif()
  endforeach()
  set(${output} "${wire}" PARENT_SCOPE)
endfunction()
compare_graph("${text}" expected)
function(reader_error content pattern)
  file(WRITE "${sample}" "${content}")
  execute_process(COMMAND "${REFERENCE}" check "${sample}" RESULT_VARIABLE rc
    OUTPUT_QUIET ERROR_VARIABLE err TIMEOUT 10)
  if(NOT rc STREQUAL "1" OR NOT err MATCHES "${pattern}")
    message(FATAL_ERROR "Reference reader expected ${pattern}, got ${rc}: ${err}")
  endif()
endfunction()
foreach(input text expected)
  string(REPLACE "${name}" "${name}x" invalid "${${input}}")
  reader_error("${invalid}" "limit.*63 bytes")
endforeach()
string(REPLACE "[y,x]" "[y,x,\n y]" invalid "${text}")
reader_error("${invalid}" ":4: duplicate.*y")
string(REPLACE "${name}" "a-b" invalid "${expected}")
reader_error("${invalid}" "graph.*identifier")
string(SUBSTRING "${expected}" 1 -1 body)
reader_error("{// comment\n${body}" "syntax")
reader_error("${expected} true" "graph.*unexpected trailing data")
string(REPLACE "\"id\":\"result\"" "\"id\":\"other\"" invalid "${expected}")
reader_error("${invalid}" "graph.*missing final result")
foreach(operator "[\"-\",0,1,2]" "[\"?:\",0,1]")
  string(REPLACE "[\"-\",\"x\"]" "${operator}" invalid "${expected}")
  reader_error("${invalid}" "arity")
endforeach()
string(REPLACE "\"?:\"" "\"?\"" invalid "${expected}")
reader_error("${invalid}" "graph.*expected operator")

# Choose the grammar before skipping source comments. The BOM is
# optional, and only space, tab, CR and LF separate graph tokens.
string(ASCII 239 187 191 bom)
file(WRITE "${sample}" "${bom} \t\r\n${expected}")
resolved_case(0 "implements I" check)
foreach(prefix "// comment\n" " \t// before graph\r\n")
  file(WRITE "${sample}" "${prefix}${expected}")
  resolved_case(1 "syntax" check)
endforeach()
foreach(ch 11 12)
  string(ASCII ${ch} invalid_space)
  file(WRITE "${sample}" "${invalid_space}${expected}")
  resolved_case(1 "syntax|expected" check)
endforeach()
# Graph numbers use one canonical spelling. Source keeps its own
# delimiter and magnitude rules and round-trips to the same graph.
foreach(bad "-0" "00" "01" "-01" "- 1" "-\t1")
  string(REPLACE "[0,1]" "[${bad},1]" invalid "${expected}")
  file(WRITE "${sample}" "${invalid}")
  resolved_case(1 "range|syntax" check)
endforeach()
string(REPLACE "0..1" "- 00..01" leading "${text}")
compare_graph("${leading}" normalized)
if(NOT normalized STREQUAL expected)
  message(FATAL_ERROR "Source and graph decimal normalization differ")
endif()

# Fill every declaration slot. The last parameter is read by a chain
# whose return occupies node 32. Graph functions allocate both rows.
set(full "intent M(a:0..0,b:0..0,c:0..0,d:0..0,e:0..0,f:0..0,g:0..0,h:0..0) -> 0..0 {
  uses []; ensures result==h; } fn chain implements M {")
# Graph recursion starts at one. The 63 negations and leaf reach 64.
string(REPEAT "-" 63 signs)
string(APPEND full " let v1 [h] = ${signs}h;")
foreach(i RANGE 2 31)
  math(EXPR prior "${i}-1")
  string(APPEND full " let v${i} [v${prior}] = v${prior};")
endforeach()
string(APPEND full " return [v31] = v31; }\n")
string(APPEND full "intent I2() -> 0..0 { uses [M]; ensures result==0; }
  fn f2 implements I2 { return [chain] = chain(0,0,0,0,0,0,0,0); }\n")
foreach(i RANGE 3 64)
  string(APPEND full "intent I${i}() -> 0..0 { uses []; ensures result==0; }
    fn f${i} implements I${i} { return [] = 0; }\n")
endforeach()
compare_graph("${full}" graph)
# Each printed unary operator adds a pair of parentheses. Reload the
# full graph through source with the same 64-node expression height.
file(WRITE "${sample}" "${graph}")
reference_output(source printed)
compare_graph("${printed}" roundtrip)
if(NOT graph STREQUAL roundtrip)
  message(FATAL_ERROR "Printed source changed the full declaration graph")
endif()
string(REPLACE "[\"-\",\"h\"]" "[\"-\",[\"-\",\"h\"]]" extra "${graph}")
reader_error("${extra}" "expression nesting")
string(REPLACE "[\"call\",\"chain\"" "[\"call\",\"chain\",0" extra "${graph}")
reader_error("${extra}" "too many arguments")
reader_error("${full}intent I65" "too many intents")
reader_error("${full}fn f65" "too many functions")
string(REPLACE "\n]}" ",{}\n]}" extra "${graph}")
reader_error("${extra}" "too many functions")
string(REPLACE "h:0..0" "h:0..0,i:0..0" extra "${full}")
reader_error("${extra}" "too many parameters")
string(REPLACE "[\"h\",[0,0]]" "[\"h\",[0,0]],[\"i\",[0,0]]" extra "${graph}")
reader_error("${extra}" "too many parameters")
string(REPLACE "return [v31]" "let more [] = 0; return [v31]" extra "${full}")
reader_error("${extra}" "too many nodes")
string(REPLACE "{\"id\":\"result\"" "{\"id\":\"more\",\"depends\":[],\"expr\":0},{\"id\":\"result\"" extra "${graph}")
reader_error("${extra}" "too many nodes")

# A complete comment can end immediately before the final NUL.
string(REPEAT "/" 262144 full)
reader_error("${full}" "missing intent")
reader_error("${full}/" "input.*256 KiB")

# A full dependency pool reaches resolution. A further entry must
# stop while parsing, before any unused edge can be diagnosed.
set(edges "n0")
foreach(i RANGE 1 127)
  string(APPEND edges ",n${i}")
endforeach()
set(prefix "")
foreach(i RANGE 1 63)
  string(APPEND prefix "intent I${i}() -> 0..0 { uses [${edges}]; ensures result==0; }
    fn f${i} implements I${i} { return [] = 0; }\n")
endforeach()
set(last "intent I64() -> 0..0 { uses [${edges}")
set(tail "]; ensures result==0; } fn f64 implements I64 { return [] = 0; }")
reader_error("${prefix}${last}${tail}" "unused-dependency")
reader_error("${prefix}${last},spill${tail}" "limit.*dependencies")

function(reference_case guard post expr status pattern)
  file(WRITE "${sample}" "intent I(x: 0..10, y: 0..10) -> 0..10 {
      uses []; requires ${guard}; ensures ${post};
    }
    fn example implements I { return [x] = ${expr}; }")
  execute_process(COMMAND "${REFERENCE}" check "${sample}"
    RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 10)
  if(NOT rc STREQUAL "${status}" OR NOT "${out}${err}" MATCHES "${pattern}")
    message(FATAL_ERROR "Reference case ${guard}, ${post}, ${expr} got ${rc}: ${out}${err}")
  endif()
endfunction()
# Parentheses spend recursion depth without allocating expression nodes.
string(REPEAT "(" 128 opens)
string(REPEAT ")" 128 closes)
reference_case("x >= 0" "result == x" "${opens}x${closes}" 0 "^REFERENCE-RELATION ")
reference_case("x >= 0" "result == x" "(${opens}x${closes})" 1 "expression nesting")
# A left fold grows the tree without approaching the parser's recursion limit.
string(REPEAT " + 0" 63 tail)
reference_case("x >= 0" "result == x" "x${tail}" 0 "^REFERENCE-RELATION ")
reference_case("x >= 0" "result == x" "x${tail} + 0" 1 "expression too deep")
# The eighth argument reaches name resolution, the ninth stops in append.
reference_case("x >= 0" "result == x" "g(x,x,x,x,x,x,x,x)" 1 "unknown-function")
reference_case("x >= 0" "result == x" "g(x,x,x,x,x,x,x,x,x)" 1 "too many arguments")

# 64 functions times (3 postcondition nodes + 125 body nodes) fill pool.
# One unary operator on the final tree still fits the height limit.
string(REPEAT " + 0" 62 tail)
foreach(extra "" "-")
  file(WRITE "${sample}" "")
  foreach(i RANGE 1 64)
    set(expr "x${tail}")
    if(i EQUAL 64)
      set(expr "${extra}(${expr})")
    endif()
    file(APPEND "${sample}" "intent I${i}(x: 0..0) -> 0..0 { uses []; ensures result == x; }
      fn f${i} implements I${i} { return [x] = ${expr}; }\n")
  endforeach()
  execute_process(COMMAND "${REFERENCE}" check "${sample}" RESULT_VARIABLE rc
    OUTPUT_QUIET ERROR_VARIABLE err TIMEOUT 10)
  if((extra STREQUAL "" AND NOT rc STREQUAL "0") OR
      (extra STREQUAL "-" AND NOT (rc STREQUAL "1" AND err MATCHES "too many expressions")))
    message(FATAL_ERROR "Reference expression pool boundary (${extra}) got ${rc}: ${err}")
  endif()
endforeach()

# A definition may put the result on either side. Reordering children,
# changing a literal or naming another slot must not bypass the postcondition.
reference_case("x >= 0" "10 - x == result" "10 - x" 0 "^REFERENCE-RELATION ")
reference_case("x >= 0" "result == x - 10" "10 - x" 1 "proof-required|postcondition")
reference_case("x >= 0" "result == 9 - x" "10 - x" 1 "proof-required|postcondition")
reference_case("x >= 0" "result == y" "x" 1 "proof-required|postcondition")
reference_case("x == 10" "result == x" "x" 0 "^REFERENCE-RELATION ")
reference_case("x == y && y == 5" "result == x" "x" 0 "^REFERENCE-RELATION ")
reference_case("2*x + y == 11" "result == x" "x" 0 "^REFERENCE-RELATION ")
reference_case("x < 0" "result == x" "x" 1 "empty-domain")
reference_case("3*x == 4" "result == x" "x" 1 "domain-unproved")
# No integer satisfies both. An update that meets the second equality
# must not erase the obligation to check the first at the same point.
reference_case("x+y == 2 && x-y == 1" "result == x" "x" 1 "domain-unproved")
reference_case("x > 4 && y > 6" "result == x" "x" 0 "^REFERENCE-RELATION ")
reference_case("x >= 1" "result == x" "x*x/x" 0 "^REFERENCE-RELATION ")
reference_case("x >= 0" "result == x" "x*x/x" 1 "division-by-zero")
# An error reachable only after replaying both guards must be rejected.
reference_case("x >= 0" "result == x" "x == 3 ? 3 : (x == 8 ? 7 : x)" 1 "proof-required|postcondition")

# The reference proves the relation only. The main compiler also demands
# that the relation uniquely determine the result.
reference_case("x >= 0" "result == result" "x" 0 "^REFERENCE-RELATION ")
execute_process(COMMAND "${CLC}" check "${sample}" --strict
  RESULT_VARIABLE rc ERROR_VARIABLE err OUTPUT_QUIET TIMEOUT 10)
if(NOT rc STREQUAL "1" OR NOT err MATCHES "intent-uniqueness-unproved")
  message(FATAL_ERROR "Main compiler did not reject the ambiguous intent: ${err}")
endif()

# Subtracting i32 endpoints for a comparison may require 33 signed bits.
# The same mathematical difference in the user's expression must fit i32.
function(arithmetic_case span output expr post expected)
  file(WRITE "${sample}" "intent I(x: ${span}) -> ${output} {
      uses []; ensures result == ${post};
    }
    fn example implements I { return [x] = ${expr}; }")
  foreach(exe "${REFERENCE}" "${CLC}")
    execute_process(COMMAND "${exe}" check "${sample}" RESULT_VARIABLE rc ERROR_VARIABLE err OUTPUT_QUIET TIMEOUT 10)
    if(NOT rc STREQUAL "${expected}" OR (rc STREQUAL "1" AND NOT err MATCHES "overflow"))
      message(FATAL_ERROR "${exe} disagrees with ${span}, ${expr}, ${post} (${rc}) ${err}")
    endif()
  endforeach()
endfunction()
set(i32 "-2147483648..2147483647")
arithmetic_case("${i32}" "-2147483647..2147483647" "x < 2147483647 ? x + 1 : x" "(x == 2147483647 ? x : x + 1)" 0)
arithmetic_case("${i32}" "${i32}" "x - 2147483647" "0" 1)
arithmetic_case("0..1" "-2147483648..0" "x * -2147483648" "x * -2147483648" 0)
arithmetic_case("-4..7" "-21..12" "-3 * x" "0 - 3 * x" 0)
arithmetic_case("${i32}" "${i32}" "x * -1" "0" 1)
arithmetic_case("${i32}" "${i32}" "x * x" "0" 1)
arithmetic_case("${i32}" "0..0" "x%-1" "0" 1)
arithmetic_case("-7..9" "-4..3" "x / -2" "x / -2" 0)
arithmetic_case("-7..9" "-4..4" "x % -5" "x % -5" 0)
# Check the same signed endpoints in source and in the graph. A very
# long magnitude must be rejected before the cast, for either sign.
set(whole "intent I(x: ${i32}) -> ${i32} { uses []; ensures result == x; }
fn keep implements I { return [x] = x; }")
file(WRITE "${sample}" "${whole}")
execute_process(COMMAND "${REFERENCE}" graph "${sample}" RESULT_VARIABLE status OUTPUT_VARIABLE wire)
if(NOT status STREQUAL "0")
  message(FATAL_ERROR "Could not encode full i32 interval")
endif()
function(range_case low high result detail)
  string(REPLACE "${i32}" "${low}..${high}" source_case "${whole}")
  string(REPLACE "-2147483648,2147483647" "${low},${high}" graph_case "${wire}")
  foreach(kind source_case graph_case)
    file(WRITE "${sample}" "${${kind}}")
    execute_process(COMMAND "${REFERENCE}" check "${sample}" RESULT_VARIABLE rc
      OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 10)
    if(NOT rc STREQUAL "${result}" OR NOT "${out}${err}" MATCHES "${detail}")
      message(FATAL_ERROR "${kind} [${low},${high}] returned ${rc} ${out}${err}")
    endif()
  endforeach()
endfunction()
range_case(-2147483648 2147483647 0 "REFERENCE-RELATION")
range_case(-2147483648 -2147483648 0 "REFERENCE-RELATION")
range_case(2147483647 2147483647 0 "REFERENCE-RELATION")
range_case(1 0 1 "empty range")
string(REPEAT "9" 63 huge)
range_case(-2147483649 0 1 "literal outside i32")
range_case(0 2147483648 1 "literal outside i32")
range_case("-${huge}" 0 1 "literal outside i32")
range_case(0 "${huge}" 1 "literal outside i32")
file(REMOVE "${sample}")


# Check the seed/host, its first child and the release compiler on the same
# inputs. Structural errors must be rejected before any C reaches stdout.
set(sample "${CMAKE_CURRENT_BINARY_DIR}/compiler-rule.cl")
set(lock "${ROOT}/compiler/contracts.json")
set(project "${ROOT}/compiler/compiler.cl")
set(core "${ROOT}/compiler/core.cl")
include("${ROOT}/bootstrap/sources.cmake")
flat_compiler("${core}" original)
set(base [=[intent Identity(n: 0..1) -> 0..1 { uses []; ensures result == n; }
fn identity implements Identity { return [n] = n; }
buffer arr[1];
unverified proc main() uses [num,identity] {
    [num,identity] num(identity(1));
    [] return 0;
}
]=])
function(reject text expected)
  if("${text}" STREQUAL "${original}")
    message(FATAL_ERROR "No change to the original core for rejection case ${expected}")
  endif()
  file(WRITE "${sample}" "${text}")
  foreach(compiler "${START}" "${FIRST}" "${CLC}")
    execute_process(COMMAND "${compiler}" emit-c "${sample}" main ${ARGN}
      RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 10)
    if(NOT rc STREQUAL "1" OR NOT "${out}" STREQUAL "" OR NOT "${err}" MATCHES "${expected}")
      message(FATAL_ERROR "${compiler} should reject ${expected} before emission, got ${rc} / ${err}")
    endif()
  endforeach()
endfunction()
function(alter from to expected)
  string(REPLACE "${from}" "${to}" changed "${base}")
  reject("${changed}" "${expected}")
endfunction()
alter("uses [num,identity]" "uses [num]" "missing-dependency")
alter("[num,identity] num" "[] num" "missing-dependency")
alter("uses [num,identity]" "uses [arr,num,identity]" "unused-dependency")
alter("[num,identity] num(identity(1));" "[] var num = 1; [num,identity] num(identity(num));" "reserved")
alter("[] return 0;" "" "missing-return")
alter("unverified proc" "proc" "expected")
alter("return [n] = n;" "return [n] = 1 - n;" "proof-required|postcondition")
reject("${base}" "unverified-forbidden" --strict)
# Zero is a valid builtin arity. Check both branches even when the
# first falls through, and report the name at its declaration.
alter("[] return 0;" "[] if (1) { [] var x = 1; } else { [] var nargs = 2; } [] return 0;" "reserved nargs")
alter("[] return 0;" "[] var arr = 0; [] return 0;" "reserved arr")
alter("main()" "main(capture)" "reserved capture")
string(REPLACE "builtinArity >= 0 ? 1 : 0;" "builtinArity > 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) GlobalName")
string(REPLACE "functionId != 0 || builtinArity >= 0 ? 1 : 0;"
               "functionId == 0 || builtinArity >= 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) GlobalName")
string(REPLACE "bufferId != 0 || functionId != 0 || builtinArity >= 0 ? 1 : 0;"
               "bufferId > 1 || functionId != 0 || builtinArity >= 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) GlobalName")
# Dynamic extents, branch state transfer and the shared report formatters.
string(REPLACE [=[width[0] = status == "" ? maximum[j] : width[0];]=]
               [=[width[0] = status != "" ? maximum[j] : width[0];]=] broken "${original}")
reject("${broken}" "update-value width")
string(REPLACE "proc setExtent implements SetExtent {\n    [position,j] position[0] = j;"
               "proc setExtent implements SetExtent {\n    [position,j] position[0] = j == 7 ? 0 : j;" broken "${original}")
reject("${broken}" "update-value position")
string(REPLACE "[home,n] home[0] = n < 64" "[home,n] home[0] = n < 63" broken "${original}")
reject("${broken}" "update-value home")
string(REPLACE "[lowCell,prior,big] lowCell[0] = prior == 1" "[lowCell,prior,big] lowCell[0] = prior == 0" broken "${original}")
reject("${broken}" "update-value lowCell")
string(REPLACE "return [depth,position] = depth * 64 + position;"
               "return [depth,position] = depth * 63 + position;" broken "${original}")
reject("${broken}" "proof-required AccessRow")
string(REPLACE "active[0] = restore == 1 ? entry : active[0];"
               "active[0] = restore == 0 ? entry : active[0];" broken "${original}")
reject("${broken}" "update-value active")
string(REPLACE [=[[active,entry,restore] active[0] = restore == 1 ? entry : active[0];
    [j] return j + 1;]=]
               [=[[active,entry,restore] active[0] = restore == 1 ? entry : active[0];
    [j] return j;]=] broken "${original}")
reject("${broken}" "proof-required SaveAccess")
string(REPLACE [=[[exitsA,a,b] if (exitsA == 0 && a != b[0]) { [owner,j] return -(owner * 64 + j); }
    [j] return j + 1;]=]
               [=[[exitsA,a,b] if (exitsA == 0 && a != b[0]) { [owner,j] return -(owner * 64 + j); }
    [j] return j;]=] broken "${original}")
reject("${broken}" "proof-required MergeAccess")
string(REPLACE "[owner,j] return -(owner * 64 + j);" "[owner,j] return -(owner * 64 + 0 * j);" broken "${original}")
reject("${broken}" "proof-required MergeAccess")
string(REPLACE "[b,exitsB,a] b[0] = exitsB == 1 ? a : b[0];"
               "[b,exitsB,a] b[0] = exitsB == 0 ? a : b[0];" broken "${original}")
reject("${broken}" "update-value b")
string(REPLACE "prior[0] = old == 3 || sealing == 0 ? 3 : 2;"
               "prior[0] = old == 3 || sealing == 1 ? 3 : 2;" broken "${original}")
reject("${broken}" "update-value prior")
# Access zero is a scalar. A failed lookup preserves cell zero, and
# successful transfers change only the selected slot, even at slot 63.
string(REPLACE "if (old == 0) { [prior] prior[0] = 0;"
               "if (old == 0) { [prior] prior[0] = 3;" broken "${original}")
reject("${broken}" "update-value prior")
string(REPLACE "proc transition implements Transition {\n    [position,j] position[0] = j;"
               "proc transition implements Transition {\n    [position,j] position[0] = j == 63 ? 0 : j;" broken "${original}")
reject("${broken}" "update-value position")
string(REPLACE "[access] access[0] = access[0];" "[access] access[0] = access[1];" broken "${original}")
reject("${broken}" "update-value access")
string(REPLACE "var d = descriptors[j];" "var d = descriptors[j * 0];" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "if (d == 0 || d >= 16384 ||" "if (d == 0 || d > 16384 ||" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "[dest,d] dest[0] = d;" "[dest,d] dest[0] = d == 1 ? 0 : d;" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "changeAccess(access[j,1],sealing)" "changeAccess(access[j * 0,1],sealing)" broken "${original}")
reject("${broken}" "update-index access")
string(REPLACE "next != 0 ? 0 : prior == 3 ? 4 : 5;"
               "next != 0 ? 0 : prior == 3 ? 5 : 4;" broken "${original}")
reject("${broken}" "proof-required Transition")
string(REPLACE [=[[code] return code == 3 ? "resource" : code == 4 ? "released" : "read-only";]=]
               [=[[code] return code == 3 ? "resource" : code == 4 ? "read-only" : "released";]=] broken "${original}")
reject("${broken}" "proof-required BindingFault")
# Preserve prior ordered use, save the loop's incoming scope and
# restrict writable loans to complete scalar right-hand sides.
string(REPLACE [=[[ordered,k] ordered[0] = k == "set" || k == "while" ? 1 : ordered[0];]=]
               [=[[ordered,k] ordered[0] = k == "set" || k == "while" ? 1 : 0;]=] broken "${original}")
reject("${broken}" "update-value ordered")
string(REPLACE [=[[saved,k,n] saved[0] = k == "while"]=] [=[[saved,k,n] saved[0] = k == "if"]=] broken "${original}")
reject("${broken}" "update-value saved")
string(REPLACE [=[[k] return k == "seal" || k == "release"]=] [=[[k] return k == "seal" || k == "set"]=] broken "${original}")
reject("${broken}" "proof-required BeginBinding")
string(REPLACE [=[[k,ordered] ordered[0] = k == "num"]=]
               [=[[k,ordered] ordered[0] = k == "+"]=] broken "${original}")
reject("${broken}" "update-value ordered")
string(REPLACE [=[[k,enabled] enabled[0] = k == "text"]=]
               [=[[k,enabled] enabled[0] = k == "id"]=] broken "${original}")
reject("${broken}" "update-value enabled")
string(REPLACE [=[[k,known,payload] known[0] = k == "text" && payload > known[0]]=]
               [=[[k,known,payload] known[0] = k == "text" && payload < known[0]]=] broken "${original}")
reject("${broken}" "update-value known")
string(REPLACE [=[wideMode == 1 || payload >= -2147483648]=]
               [=[wideMode == 1 || payload > -2147483648]=] broken "${original}")
reject("${broken}" "proof-required BeginExpression")
string(REPLACE [=[[k] if (k == "slice") { [] return -2; }]=]
               [=[[k] if (k == "slice") { [] return 1; }]=] broken "${original}")
reject("${broken}" "proof-required BeginExpression")
string(REPLACE [=[root[0] = k == "do" ? (raw == 1 ? site : 0)]=]
               [=[root[0] = k == "do" ? (raw == 0 ? site : 0)]=] broken "${original}")
reject("${broken}" "update-value root")
string(REPLACE "site > 0 && rootId == expr ? site : -1" "site > 0 || rootId == expr ? site : -1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WriteContext")
string(REPLACE [=[k == "set" && direct == 1 ? site : 0;]=]
               [=[k == "set" && direct == 0 ? site : 0;]=] broken "${original}")
reject("${broken}" "update-value root")
string(REPLACE [=[[k] return k == "if" || k == "while" ? 1 : 0;]=]
               [=[[k] return k == "if" || k == "set" ? 1 : 0;]=] broken "${original}")
reject("${broken}" "proof-required WriteGate")
# Publication must overwrite a previously occupied slot, use the current
# frame offset and preserve the larger peak from either branch.
string(REPLACE "[declared,sizeInSlots,i] declared[sizeInSlots - 1] = i;"
               "[declared,sizeInSlots,i] declared[sizeInSlots - 1] = i + 1;" broken "${original}")
reject("${broken}" "update-value declared")
string(REPLACE "[access,sizeInSlots,width] access[sizeInSlots - 1] = width == 0 ? 0 : 1;"
               "[access,sizeInSlots,width] access[sizeInSlots - 1] = width == 0 ? access[sizeInSlots - 1] : 1;" broken "${original}")
reject("${broken}" "update-value access")
string(REPLACE "[offsetCell,used] offsetCell[0] = used;"
               "[offsetCell,used] offsetCell[0] = 1024 - used;" broken "${original}")
reject("${broken}" "update-value offsetCell")
string(REPLACE "[cellPeak,next] cellPeak[0] = next > cellPeak[0] ? next : cellPeak[0];"
               "[cellPeak,next] cellPeak[0] = next > cellPeak[0] ? next : 0;" broken "${original}")
reject("${broken}" "update-value cellPeak")
string(REPLACE "[pathsDone] var word: string = pathsDone == 1"
               "[pathsDone] var word: string = pathsDone == 2" broken "${original}")
reject("${broken}" "proof-required ReportPaths")
string(REPLACE "[mode,name,rule,skipped,cells] return (mode == 3"
               "[mode,name,rule,skipped,cells] return (mode == 2" broken "${original}")
reject("${broken}" "(proof-required|postcondition) EffectHead")
string(REPLACE [=[[command] if (command == "check") { [] return 2; }]=]
               [=[[command] if (command == "check") { [] return 1; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) CommandMode")
string(REPLACE "[raw] return raw > 0 ?" "[raw] return raw > 1 ?" broken "${original}")
reject("${broken}" "proof-required ReportOpening")
string(REPLACE "return i < prefixCount ? definitionId : i+1;" "return i < prefixCount ? definitionId : 1;" broken "${original}")
reject("${broken}" "proof-required ReportIndex")
string(REPLACE "[i,prefixCount] if (i == prefixCount)" "[i,prefixCount] if (i > prefixCount)" broken "${original}")
reject("${broken}" "proof-required ReportSeparator")
string(REPLACE [=[[mode] if (mode == 3) { [] return "]}";]=] [=[[mode] if (mode == 3) { [] return "]}\n";]=] broken "${original}")
reject("${broken}" "proof-required RawSummary")
string(REPLACE "widthText(digits,buffers) +" "widthText(digits,buffers == 0 ? 1 : buffers) +" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RawSummary")
string(REPLACE "[index,name] return (index > 1 ?"
               "[index,name] return (index > 2 ?" broken "${original}")
reject("${broken}" "proof-required BufferLabel")
string(REPLACE [=[[name,selector,skipped] return "{\"function\":\"" + name + "\",\"variable\":" +]=]
               [=[[name,selector,skipped] return "{\"function\":\"" + name + selector + "\",\"variable\":" +]=] broken "${original}")
reject("${broken}" "proof-required TraceHeader")
string(REPLACE [=[[name,kind] return ",\"name\":\"" + name + "\",\"kind\":\"" + kind + "\",\"location\":";]=]
               [=[[name,kind] return ",\"name\":\"" + kind + "\",\"kind\":\"" + name + "\",\"location\":";]=] broken "${original}")
reject("${broken}" "proof-required TraceFields")
string(REPLACE [=[[name,countArgs,exported] return (exported == 0 ?]=]
               [=[[name,countArgs,exported] return (exported == 1 ?]=] broken "${original}")
reject("${broken}" "proof-required SignatureHead")
string(REPLACE [=[" cl_api_" + name) + (countArgs == 0 ?]=]
               [=[" cl_api_" + name) + (countArgs == 1 ?]=] broken "${original}")
reject("${broken}" "proof-required SignatureHead")
string(REPLACE [=[[name,skipped,asText,countArgs] return (skipped == 1]=]
               [=[[name,skipped,asText,countArgs] return (skipped == 0]=] broken "${original}")
reject("${broken}" "proof-required FunctionHead")
string(REPLACE [=[[position,width,writes,mode,asText,widthText,digits] return (position == 0 ? "" : mode == 2 ? "," : ", ") +
        ((width > 0 && writes == 0]=]
               [=[[position,width,writes,mode,asText,widthText,digits] return (position == 0 ? "" : mode == 2 ? "," : ", ") +
        ((width > 0 && writes == 1]=] broken "${original}")
reject("${broken}" "proof-required ModuleArgument")
string(REPLACE "fill[0:7*writes]" "fill[0:6*writes]" broken "${original}")
reject("${broken}" "proof-required ResultDeclaration")
string(REPLACE [=[[name] return "int main(int n,char **a){cl_ac=n;]=]
               [=[[name] return "int main(int n,char **a){cl_ac=1;]=] broken "${original}")
reject("${broken}" "proof-required RuntimeEntry")
string(REPLACE [=[[mode,asText] if (mode == 2 || (mode == 3 && asText == 0))]=]
               [=[[mode,asText] if (mode == 2 || (mode == 2 && asText == 0))]=] broken "${original}")
reject("${broken}" "proof-required BindingText")
string(REPLACE [=[[asText,index] return (asText == 1 ? "    return s"]=]
               [=[[asText,index] return (asText == 0 ? "    return s"]=] broken "${original}")
reject("${broken}" "proof-required BindingText")
string(REPLACE [=[[index] return ";\nconst char *v" + index + "=s" + index]=]
               [=[[index] return ";\nconst char *v" + index + "=s" + "0"]=] broken "${original}")
reject("${broken}" "proof-required BindingText")
string(REPLACE [=[[digits,words,widthText] return "{" + (words == 0]=]
               [=[[digits,words,widthText] return "{" + (words <= 1]=] broken "${original}")
reject("${broken}" "proof-required TempDeclaration")
string(REPLACE [=[[digits,literals] return (literals == 0]=]
               [=[[digits,literals] return (literals <= 1]=] broken "${original}")
reject("${broken}" "proof-required LiteralDeclaration")
string(REPLACE [=[[digits,literals] return (literals == 0 ? "" : "static V l[" +
        (digits[literals/10000:literals/10000+(literals+55536)]=]
               [=[[digits,literals] return (literals == 0 ? "" : "static V l[" +
        (digits[literals/10000:literals/10000+(literals+55535)]=] broken "${original}")
reject("${broken}" "proof-required LiteralDeclaration")
string(REPLACE [=[[width,asText,argType,name,position,digits] return (position == 0 ? "" : ", ") +
            (width == 0]=]
               [=[[width,asText,argType,name,position,digits] return (position == 0 ? "" : ", ") +
            (width <= 1]=] broken "${original}")
reject("${broken}" "proof-required ModuleArgument")
string(REPLACE [=[[writes,digits] return writes == 0 ? "v1_" : writes == 1]=]
               [=[[writes,digits] return writes == 0 ? "v1_" : writes == 2]=] broken "${original}")
reject("${broken}" "proof-required UpdateOutput")
string(REPLACE [=[var member: string = "updated" + (writes == 1]=]
               [=[var member: string = "updated" + (writes == 2]=] broken "${original}")
reject("${broken}" "proof-required UpdateOutput")
string(REPLACE [=[" = input" + index +]=] [=[" = input0" + index +]=] broken "${original}")
reject("${broken}" "proof-required UpdateOutput")
string(REPLACE [=[[digits,widthText,width,index] return "    for (int j=0; j<"]=]
               [=[[digits,widthText,width,index] return "    for (int j=0; j<="]=] broken "${original}")
reject("${broken}" "proof-required UpdateOutput")
string(REPLACE [=[[id] return ",utf8" + id +]=]
               [=[[id] return ",utf8" + "0" +]=] broken "${original}")
reject("${broken}" "proof-required TextInput")
string(REPLACE [=[[partId] if (partId >= 2 && partId <= 3)]=]
               [=[[partId] if (partId >= 2 && partId < 3)]=] broken "${original}")
reject("${broken}" "proof-required TextInput")
string(REPLACE [=[var n: string = width == 0 ? "" : widthText]=]
               [=[var n: string = width <= 1 ? "" : widthText]=] broken "${original}")
reject("${broken}" "proof-required NumberInput")
string(REPLACE [=[[writes,id,n] return (writes > 0 ?]=]
               [=[[writes,id,n] return (writes > 1 ?]=] broken "${original}")
reject("${broken}" "proof-required NumberInput")
string(REPLACE [=[[width,n] return (width == 0 ? "" : "for(int j=0;j<"]=]
               [=[[width,n] return (width == 0 ? "" : "for(int j=0;j<="]=] broken "${original}")
reject("${broken}" "proof-required NumberInput")
string(REPLACE [=[[id,width,n] return "    long long v" + id +]=]
               [=[[id,width,n] return "    long long v" + "0" +]=] broken "${original}")
reject("${broken}" "proof-required NumberInput")
string(REPLACE [=[var end = countArgs == 0 ? 0 : mode > 0 ? countArgs*3-1 : countArgs*4-2;]=]
               [=[var end = countArgs == 0 ? 0 : mode > 0 ? countArgs*3-2 : countArgs*4-2;]=] broken "${original}")
reject("${broken}" "proof-required EntryCall")
string(REPLACE [=[[invocation,asText] return (asText == 1 ? "return cl_s(f_"]=]
               [=[[invocation,asText] return (asText == 1 ? "return f_"]=] broken "${original}")
reject("${broken}" "proof-required EntryCall")
string(REPLACE [=[[invocation] return "struct cl_string out=f_" + invocation + ");return cl_write(out.data,strlen(out.data)]=]
               [=[[invocation] return "struct cl_string out=f_" + invocation + ");return cl_write(out.data,strlen(out.data)+1]=] broken "${original}")
reject("${broken}" "proof-required EntryCall")
string(REPLACE [=[[writes] if (writes == 0) {
        [invocation,asText]]=]
               [=[[writes] if (writes <= 1) {
        [invocation,asText]]=] broken "${original}")
reject("${broken}" "proof-required EntryCall")
string(REPLACE [=[argType(name,position,digits) + " input")]=]
               [=[argType(name,7-position,digits) + " input")]=] broken "${original}")
reject("${broken}" "proof-required ModuleArgument")
string(REPLACE [=[            (width == 0 ? (asText == 1 ? "struct cl_string input"]=]
               [=[            (width == 0 ? (asText == 0 ? "struct cl_string input"]=] broken "${original}")
reject("${broken}" "proof-required ModuleArgument")
string(REPLACE [=[[block] return block == 1 ? ",\"body\":"]=]
               [=[[block] return block == 0 ? ",\"body\":"]=] broken "${original}")
reject("${broken}" "proof-required ImplementationHead")
string(REPLACE [=[[skipped,block,name,rule] return (skipped == 1 ?]=]
               [=[[skipped,block,name,rule] return (skipped == 0 ?]=] broken "${original}")
reject("${broken}" "proof-required ImplementationHead")
string(REPLACE [=[[endRun] if (endRun == 1)]=]
               [=[[endRun] if (endRun == 0)]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) OptionMode")
string(REPLACE [=[[value,flags,preview] return value != 0 && flags[1] == 0]=]
               [=[[value,flags,preview] return value != 0 && flags[2] == 0]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) OptionMode")
string(REPLACE [=[[argc] return argc < 4 ? -1 : 7]=]
               [=[[argc] return argc < 5 ? -1 : 7]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) CommandMode")
string(REPLACE [=[[command] return command == "emit-c" ? 8]=]
               [=[[command] return command == "emit-c" ? 9]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) CommandMode")
string(REPLACE [=[[owner,allNames,withLinks] if (owner == allNames || owner == withLinks)]=]
               [=[[owner,allNames,withLinks] if (owner == allNames && owner == withLinks)]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) ContextMode")
string(REPLACE [=[[argc] if (argc == 3) { [] return 2; }]=]
               [=[[argc] if (argc == 3) { [] return 1; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) ContextMode")
string(REPLACE [=[[position,nodes] if (position + 1 == nodes)]=]
               [=[[position,nodes] if (position == nodes)]=] broken "${original}")
reject("${broken}" "proof-required NodeHead")
string(REPLACE [=[[name,showUnit,unit] return "    let " + name + showUnit(unit,0)]=]
               [=[[name,showUnit,unit] return "    let " + name + showUnit(unit,1)]=] broken "${original}")
reject("${broken}" "proof-required NodeHead")
string(REPLACE [=[[name] return ",\"split\":[\"" + name + "\",";]=]
               [=[[name] return ",\"split\":[\"" + name + "\"";]=] broken "${original}")
reject("${broken}" "proof-required SplitHead")
string(REPLACE [=[[rule,isWide] return "intent " + rule + (isWide == 1 ?]=]
               [=[[rule,isWide] return "intent " + rule + (isWide == 0 ?]=] broken "${original}")
reject("${broken}" "proof-required ContractHead")
string(REPLACE [=[[name] return "{\"unverified\":true,\"proc\":\""]=]
               [=[[name] return "{\"unverified\":false,\"proc\":\""]=] broken "${original}")
reject("${broken}" "proof-required RawHead")
string(REPLACE [=[[present] return present == 1 ?]=] [=[[present] return present == 0 ?]=] broken "${original}")
reject("${broken}" "proof-required RequiresHead")
string(REPLACE [=[[offset,total,name] return (offset != 0 ?]=]
               [=[[offset,total,name] return (offset > 1 ?]=] broken "${original}")
reject("${broken}" "proof-required UpdateHead")
string(REPLACE [=[[total,alternatives] return (total == 0 ? "" : total == 1 ?]=]
               [=[[total,alternatives] return (total == 0 ? "" : total == 2 ?]=] broken "${original}")
reject("${broken}" "proof-required OutcomeHead")
string(REPLACE [=[[json,formal] if (json == 1 && formal == 1)]=]
               [=[[json,formal] if (json == 1 || formal == 1)]=] broken "${original}")
reject("${broken}" "proof-required RangeHead")
string(REPLACE [=[[plain,unit,showUnit] return (plain == 1 && #unit > 0 ?]=]
               [=[[plain,unit,showUnit] return (plain == 0 && #unit > 0 ?]=] broken "${original}")
reject("${broken}" "proof-required RangeTail")
string(REPLACE [=[[position,hasType,name] return (position == 0 ?]=]
               [=[[position,hasType,name] return (position == 1 ?]=] broken "${original}")
reject("${broken}" "proof-required ArgumentLabel")
string(REPLACE [=[[hasType,position,name] return (hasType == 1 ?]=]
               [=[[hasType,position,name] return (hasType == 0 ?]=] broken "${original}")
reject("${broken}" "proof-required ArgumentLabel")
string(REPLACE [=[[orderedText] if (orderedText == 1) { [] return -1; }]=]
               [=[[orderedText] if (orderedText == 0) { [] return -1; }]=] broken "${original}")
reject("${broken}" "proof-required LoopPredicate")
string(REPLACE [=[[kind] return kind == "<" ? 1 : kind == "<=" ? 3]=]
               [=[[kind] return kind == "<" ? 1 : kind == "<=" ? 1]=] broken "${original}")
reject("${broken}" "proof-required LoopPredicate")
string(REPLACE [=[left != "id" || right != "num"]=] [=[left != "id" && right != "num"]=] broken "${original}")
reject("${broken}" "proof-required LoopOperands")
# Declaration phases, history rows, and the single retry with path splitting.
string(REPLACE "if (pass >= total)"
               "if (pass > total)" broken "${original}")
reject("${broken}" "output-range updatePosition")
string(REPLACE "current > 32768 ? current - 32768 : current"
               "current > 32768 ? current - 32767 : current" broken "${original}")
reject("${broken}" "output-range storeIndex")
string(REPLACE "if (verdict == 1) { [historySecond,entry] return -historySecond(entry); }"
               "if (verdict != 0) { [historySecond,entry] return -historySecond(entry); }" broken "${original}")
reject("${broken}" "proof-required StoreStep")
string(REPLACE "[current] if (current < 32768) { [prior] return prior; }"
               "[current] if (current > 32768) { [prior] return prior; }" broken "${original}")
reject("${broken}" "proof-required StoreStep")
string(REPLACE "return prior == 0 ? saved - 32768 : 32768 + prior;"
               "return prior == 0 ? saved - 32768 : prior;" broken "${original}")
reject("${broken}" "proof-required StoreStep")
string(REPLACE "return prior == 0 ? saved - 32768 : 32768 + prior;"
               "return prior == 0 ? saved - 32769 : 32768 + prior;" broken "${original}")
reject("${broken}" "proof-required StoreStep")
string(REPLACE "return -historySecond(entry);"
               "return 0 - (historySecond(entry) - 1);" broken "${original}")
reject("${broken}" "proof-required StoreStep")
# Strict decisions and the four ordered baseline selections.
string(REPLACE "isExempt(1,definition,contractsEnd,optedOut) == 1"
               "isExempt(1,definition,contractsEnd,optedOut) == 0" broken "${original}")
reject("${broken}" "proof-required StrictViolation")
string(REPLACE "multiple == 0 ? 0 : 2"
               "multiple == 0 ? 0 : 1" broken "${original}")
reject("${broken}" "proof-required StrictViolation")
string(REPLACE "if (position >= 2) { [extra] return extra; }"
               "if (position >= 1) { [extra] return extra; }" broken "${original}")
reject("${broken}" "proof-required BaselinePath")
string(REPLACE "previewing == 1 || declared[position] == extra"
               "previewing == 1 && declared[position] == extra" broken "${original}")
reject("${broken}" "proof-required BaselinePath")
string(REPLACE "position == 0 || position == 2 ? requested"
               "position == 0 || position == 3 ? requested" broken "${original}")
reject("${broken}" "proof-required BaselinePath")
# Nonempty body, skipped dataflow function and final definition.
string(REPLACE "if (following > 0)" "if (following > 1)" broken "${original}")
reject("${broken}" "proof-required BodyStop")
string(REPLACE "return -(cursorId + 1);" "return -cursorId;" broken "${original}")
reject("${broken}" "proof-required BodyStop")
string(REPLACE "return rowTotal + 1;" "return rowTotal;" broken "${original}")
reject("${broken}" "proof-required BodyStop")
# Peeling constants must decrease the row, preserve the sign and keep
# zero displacement distinct from a strict negative displacement.
string(REPLACE "if (parent >= -rest && parent <= rest)" "if (parent > -rest && parent < rest)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftRow")
string(REPLACE "return parent < 0 ? 1-negative : negative;" "return parent < 0 ? negative : 1-negative;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SubtractShift")
string(REPLACE "prior-amount : -9223372036854775808;" "prior-amount : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftTotal")
string(REPLACE "if (second * first >= 0)" "if (second * first > 0)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftPair")
string(REPLACE "x == leftLimit && y == rightLimit" "x == leftLimit || y == rightLimit" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftPair")
string(REPLACE "request == 1 && total >= 0" "request == 1 && total > 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftPair")
string(REPLACE "total > 0 ? 3 : total < 0 ? 1 : 2" "total > 0 ? 1 : total < 0 ? 3 : 2" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftPair")
string(REPLACE "source > 0 ? base : -base" "source > 0 ? -base : base" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ShiftBase")
string(REPLACE "first == second ? 0 : 1" "first == second ? 1 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) DifferentShifts")
# Equality projection cannot select the shared operand or a non-older row.
string(REPLACE "return picked < limit ? picked : 0;" "return picked <= limit ? picked : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperandRow")
string(REPLACE "selector == -1 ? (pair == 1 || pair == 4 ? d : c)" "selector == -1 ? (pair == 1 || pair == 4 ? c : d)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperandRow")
string(REPLACE "selector == 2 ? (pair == 2 || pair == 3 ? d : c)" "selector == 2 ? (pair == 2 || pair == 3 ? c : d)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperandRow")
string(REPLACE "return width < end ? 0 : 1;" "return width <= end ? 0 : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanFits")
string(REPLACE "[text,begin,end] return text[begin:end];" "[text,begin] return text[begin:begin];" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanText")
string(REPLACE "text[0:begin] + result + text[end:#text]" "result + text[0:begin] + text[end:#text]" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanText")
string(REPLACE "start + sizeInBytes < endLo" "start + sizeInBytes <= endLo" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanPosition")
string(REPLACE "last - sizeInBytes;" "last - sizeInBytes + 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanPosition")
# Text positions carry only zero and nonzero into a length. Treating
# weak order as strict or reversing a prefix comparison changes the rule.
string(REPLACE "return\n        side == 1 || side >= 0 && peerPositive"
               "return\n        side >= 1 || side >= 0 && peerPositive" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TextPresence")
string(REPLACE "return prior == -2 ? -1 : 3;" "return prior == -2 ? 1 : 3;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TextConsequence")
string(REPLACE "if (best > candidate)" "if (best < candidate)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ChoosePrefix")
# Reversing the strict comparison or choosing the other sign must fail.
string(REPLACE "[a,b] return a < b ? 1 : 0;"
               "[a,b] return b < a ? 1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) Precedes")
string(REPLACE "predicate == 1 || predicate == 6 ? 1 : -1;" "predicate == 1 || predicate == 6 ? -1 : 1;" broken "${original}")
reject("${broken}" "(assertion|proof-required|postcondition)")
# Text length buckets must be disjoint and keep zero for the empty string.
string(REPLACE "var code = (sizeInBytes - 1) * 131072 + symbol;"
               "var code = (sizeInBytes - 1) * 131072 + symbol - 1;" broken "${original}")
reject("${broken}" "assertion proof required")
string(REPLACE "candidate > known ? 0 : candidate" "candidate >= known ? 0 : candidate" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralId")
string(REPLACE "var candidate = lowCode % 131072;" "var candidate = lowCode % 65536;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralId")
string(REPLACE "if (lowCode != highCode ||" "if (lowCode == highCode ||" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralId")
string(REPLACE "return [code] = (code + 131071) / 131072;"
               "return [code] = (code + 131070) / 131072;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TextBytes")
string(REPLACE "upperBound == 0 ? 131071 : 0" "upperBound == 0 ? 131072 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TextEndpoint")
# Projection needs both inequalities and the actual position of the split.
string(REPLACE "[leftHigh,rightLow] return leftHigh > rightLow ? 0 : 1;" "[leftHigh,rightLow] return leftHigh >= rightLow ? 0 : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanOrdered")
string(REPLACE "[side] if (side <= 0) { [] return 1; }" "[side] if (side <= 1) { [] return 1; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SpanOrdered")
string(REPLACE "ordered == 0 || within == 0" "ordered == 0 && within == 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RelativeSpan")
string(REPLACE "lastHigh < firstLow || lastHigh > 4096" "lastHigh < firstLow || lastHigh > 4097" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RelativeSpan")
string(REPLACE "prior != 3 || firstToCut > 0" "prior != 3 && firstToCut > 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AcrossJoin")
string(REPLACE "lastToCut < 0 || lastToCut == 3" "lastToCut < 0 && lastToCut == 3" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AcrossJoin")
string(REPLACE "result[#a:#a+1] == b[0:1]" "result[0:1] == b[0:1]" broken "${original}")
reject("${broken}" "slice-range result")
# A direction hint is insufficient to prove that two byte ranges coincide.
string(REPLACE "toSplit == 1 && fromBase == 1" "toSplit == 1 || fromBase == 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinedPart")
string(REPLACE "toEnd == 1 && fromSplit == 1" "toEnd == 1 || fromSplit == 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinedPart")
string(REPLACE "return hint + hint;" "return hint;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinedPart")
string(REPLACE "result[0:#a] == a && result[#a:#result] == b" "result[0:#a] == b && result[#a:#result] == b" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinText")
string(REPLACE "result[#a:#a+#b] == b" "result[#a:#a+#b] == c" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AssembleText")
# Same size and declared dependencies, different bytes.
string(REPLACE "implements JoinText {\n    [a,b] return a + b;" "implements JoinText {\n    [a,b] return b + a;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinText")
string(REPLACE "[a,b,c] return (a + b) + c;" "[a,b,c] return (a + c) + b;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AssembleText")
string(REPLACE "+ (module == 0 ?" "+ (module == 1 ?" broken "${original}")
reject("${broken}" "(proof-required|postcondition) EmitJoin")
# The last level fits, slot numbers survive and '?' never begins a trigraph.
string(REPLACE "[name] if (name == \"var\" || name == \"return\") { [] return 1; }"
               "[name] if (name == \"var\" || name == \"return\") { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required GroupHead")
string(REPLACE "[name] return name == \"if\" || name == \"while\" ? 1 : 0;"
               "[name] return name == \"if\" || name == \"while\" ? 0 : 0;" broken "${original}")
reject("${broken}" "proof-required GroupHead")
string(REPLACE "[name] return name == \"if\" || name == \"while\" ? 1 : 0;"
               "[name] return name == \"if\" || name == \"while\" ? 1 : 1;" broken "${original}")
reject("${broken}" "postcondition GroupHead")
# The executable key uses the graph header, with no proof clauses.
string(REPLACE [=[return [mode,kind,name,grouped] = mode != 0 ?]=]
               [=[return [mode,kind,name,grouped] = mode == 1 ?]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) StatementHead")
string(REPLACE [=[[position] if (position == 0) { [json] return json == 1 ? "[" : "invariant "; }]=]
               [=[[position] if (position == 1) { [json] return json == 1 ? "[" : "invariant "; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) ProofHead")
string(REPLACE "return depth + 24;" "return depth + 23;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) Indent")
string(REPLACE [=[return "struct cl_arg_" + name + "_" + digits[position:position+1]]=] [=[return "struct cl_arg_" + name + "_" + digits[7-position:8-position]]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) ArgType")
string(REPLACE "c != 34 && c != 63 && c != 92" "c != 34 && c != 64 && c != 92" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralCode")
# NUL closes the literal. Every other escape needs three octal digits.
string(REPLACE [=[[digits,c] return "\\" + digits[c/64:c/64+1] + digits[c/8%8:c/8%8+1]]=]
               [=[[digits,c] return "\\" + digits[c/64:c/64+1] + digits[c/16%8:c/16%8+1]]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralEnd")
string(REPLACE [=[[c] if (c == 0) { [] return "\""; }]=]
               [=[[c] if (c == 1) { [] return "\""; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralEnd")
string(REPLACE "return text[first:end];" "return text[first+1:end];" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralRun")
string(REPLACE [=[[native,name] return (native == 1 ?]=]
               [=[[native,name] return (native == 0 ?]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) CallHead")
string(REPLACE [=[[comparison,kind] return comparison == 1 ?]=]
               [=[[comparison,kind] return comparison == 0 ?]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperatorText")
# A possibly empty suffix gives a weak order. Direction matters.
string(REPLACE "least == 0 ? 2 : 1" "least == 0 ? 1 : 2" broken "${original}")
reject("${broken}" "(proof-required|postcondition) PrefixOrder")
string(REPLACE "reverse == 0 ? strength" "reverse == 1 ? strength" broken "${original}")
reject("${broken}" "(proof-required|postcondition) PrefixOrder")
# Keep the last valid capacity and the exact join boundary.
string(REPLACE "if (b > 4096 - a)" "if (b >= 4096 - a)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinedSize")
string(REPLACE "side >= 0 && side < 3" "side > 0 && side < 3" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JoinedSide")
# A comparison must retain the right result tag. Only + concatenates.
string(REPLACE [=[if (operation == "+") { [] return 3; }]=]
               [=[if (operation == "+") { [] return 1; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) StringRule")
string(REPLACE [=[operation == "!=") { [] return 1; }]=]
               [=[operation == "!=") { [] return 2; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) StringRule")
string(REPLACE [=[operation == ">=" ? 2 : -1;]=]
               [=[operation == ">=" ? 2 : 1;]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) StringRule")
string(REPLACE [=[operation == ">" || operation == "<="]=]
               [=[operation == ">" || operation == "<"]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) StringRule")
# Change only the graph tag implementation, leaving its contract intact.
string(FIND "${original}" "fn graphTag implements GraphTag" marker)
string(SUBSTRING "${original}" 0 ${marker} before_tag)
string(SUBSTRING "${original}" ${marker} -1 after_tag)
string(REPLACE [=[k == "text" ? 11]=] [=[k == "text" ? 8]=] broken "${after_tag}")
reject("${before_tag}${broken}" "(proof-required|postcondition) GraphTag")
string(REPLACE [=[k == "at" ? 9]=] [=[k == "at" ? 10]=] broken "${after_tag}")
reject("${before_tag}${broken}" "(proof-required|postcondition) GraphTag")
string(REPLACE [=[k == "span" ? 10]=] [=[k == "span" ? 9]=] broken "${after_tag}")
reject("${before_tag}${broken}" "(proof-required|postcondition) GraphTag")
string(REPLACE [=[k == "||" ? 2]=] [=[k == "||" ? 3]=] broken "${after_tag}")
reject("${before_tag}${broken}" "(proof-required|postcondition) GraphTag")
string(REPLACE [=[k == "#" ? 7]=] [=[k == "#" ? 0]=] broken "${after_tag}")
reject("${before_tag}${broken}" "(proof-required|postcondition) GraphTag")
# Direct child order, slice widths and rejected attachments.
string(REPLACE [=[[cells,first] cells[0] = -first;]=]
               [=[[cells,first] cells[0] = -first-1;]=] broken "${original}")
reject("${broken}" "update-value cells")
string(REPLACE [=[[second,third] return second == 0 ? 1 : third == 0 ? 2 : 3;]=]
               [=[[second,third] return second == 0 ? 1 : third == 0 ? 3 : 2;]=] broken "${original}")
reject("${broken}" "proof-required SaveDirect")
string(REPLACE [=[shape == 3 || form == 10 && kind == sliceName]=]
               [=[shape == 3 || form == -10 && kind == sliceName]=] broken "${original}")
reject("${broken}" "proof-required ReadyTag")
string(REPLACE [=[[literal,extentValue,sliceName] return literal == 0 || extentValue < 1 || extentValue > 1024]=]
               [=[[literal,extentValue,sliceName] return literal == 0 || extentValue < 1 || extentValue >= 1024]=] broken "${original}")
reject("${broken}" "proof-required ReadyTag")
string(REPLACE [=[[subHeight] if (subHeight == -64 || subHeight == 64)]=]
               [=[[subHeight] if (subHeight == -63 || subHeight == 64)]=] broken "${original}")
reject("${broken}" "update-value levelCell")
string(REPLACE [=[[levelCell] levelCell[0] = levelCell[0];]=]
               [=[[levelCell] levelCell[0] = -levelCell[0];]=] broken "${original}")
reject("${broken}" "update-value levelCell")
string(REPLACE [=[[sizeCell] sizeCell[0] = sizeCell[0];]=]
               [=[[sizeCell] sizeCell[0] = 0*sizeCell[0];]=] broken "${original}")
reject("${broken}" "update-value sizeCell")
# Unary/binary minus, explicit slice tags, operand types and direct edges.
string(REPLACE "a == 35 && b == 0 ? 7 : a == 63"
               "a == 35 && b == 0 ? 5 : a == 63" broken "${original}")
reject("${broken}" "proof-required OperatorClass")
string(REPLACE "priority < threshold ? 0 : priority + 1"
               "priority <= threshold ? 0 : priority + 1" broken "${original}")
reject("${broken}" "proof-required OperandFloor")
string(REPLACE "priority < threshold ? 0 : priority + 1"
               "priority < threshold ? 0 : priority" broken "${original}")
reject("${broken}" "proof-required OperandFloor")
string(REPLACE "conditional == 1 ? (threshold == 1 ? 1 : 0)"
               "conditional == 1 ? (threshold >= 1 ? 1 : 0)" broken "${original}")
reject("${broken}" "proof-required OperandFloor")
string(REPLACE "family == 6 ? 2 : family == 5 || family == 7 || family == 9"
               "family == 6 ? 2 : family == 5 || family == 8 || family == 9" broken "${original}")
reject("${broken}" "proof-required OperandShape")
string(REPLACE "[family] if (family == 5) { [flags] return flags == 1 ? 1 : -1; }"
               "[family] if (family == 5 || family == 7) { [flags] return flags == 1 ? 1 : -1; }" broken "${original}")
reject("${broken}" "proof-required OperatorType")
string(REPLACE "priority <= 3 ? 2 : priority <= 5 ? 3"
               "priority <= 4 ? 2 : priority <= 5 ? 3" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperatorClass")
string(REPLACE "family == 6 ? 2 : family == 5"
               "family == 6 ? 1 : family == 5" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperandShape")
string(REPLACE "graphInput == 0 ? 3 : 0" "graphInput == 1 ? 3 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperandShape")
string(REPLACE "flags == 7 ? 1 : flags == 4" "flags == 7 ? 1 : flags == 5" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperatorType")
string(REPLACE "flags == 3 ? 1 : -1" "flags != 0 ? 1 : -1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OperatorType")
string(REPLACE "ctx <= 0 || bare == 0" "ctx < 0 || bare == 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ReferenceScope")
string(REPLACE "invoked == 1 || ctx <= 0" "invoked == 0 || ctx <= 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ReferenceMark")
string(REPLACE "position < params || ctx < -1" "position <= params || ctx < -1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ReferenceView")
string(REPLACE "position < params || ctx < -1" "position < params || ctx <= -1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ReferenceView")
string(REPLACE "physical<0 && descriptor>0" "physical<=0 && descriptor>0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ViewFault")
string(REPLACE "actualLow==minimum && actualHigh==maximum" "actualLow>=minimum && actualHigh==maximum" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LoanFault")
string(REPLACE "width[0]!= -1048577 ?" "width[0]!= -1048576 ?" broken "${original}")
reject("${broken}" "update-value width")
string(REPLACE "access[site]=3;" "access[site]=2;" broken "${original}")
reject("${broken}" "update-value access")
string(REPLACE "access[sizeInSlots-1]=access[site];" "access[sizeInSlots-1]=access[site]==2 ? 1 : access[site];" broken "${original}")
reject("${broken}" "update-value access")
string(REPLACE "declared[sizeInSlots-1]=declared[site];" "declared[sizeInSlots-1]=declared[site]==1 ? 2 : declared[site];" broken "${original}")
reject("${broken}" "update-value declared")
string(REPLACE "width!= -1048577 ? 5 : 0;" "width!= -1048576 ? 5 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LocalProof")
string(REPLACE "actualLow < minimum || maximum < actualHigh" "actualLow < minimum || maximum <= actualHigh" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LoanFault")
string(REPLACE "mentions(indexHeight) == 1 ? 1 : mentions(valueHeight)" "mentions(indexHeight) == 1 ? 0 : mentions(valueHeight)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MentionsResult")
# Assignment takes priority over assert. Streamed graph actions require calls.
string(REPLACE "return 1-destination;" "return destination;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SourceAction")
string(REPLACE "[invoked] return invoked == 1" "[invoked] return invoked == 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ActionError")

# Word, operator and literal classification must hold for every raw byte.
string(REPLACE "[c,alpha,digit] = alpha(c) == 1 ? 1 : digit(c)"
               "[c,alpha,digit] = alpha(c) == 1 ? 0 : digit(c)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WordByte")
string(REPLACE [=[kind == 3 ? (request == -1 ? -1 : 0) : -5]=]
               [=[kind == 3 ? (request == -1 ? 0 : -1) : -5]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) WordMode")
string(REPLACE [=[json != 0 || request == -1]=]
               [=[json == 1 || request == -1]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) WordMode")
string(REPLACE [=[kind != 1 ? -4 : -1]=]
               [=[kind != 1 ? -5 : -1]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) WordMode")
string(REPLACE [=[return [code] = code == -1 ? "unexpected-eof" : code == -4 ? "expected-name" :]=]
               [=[return [code] = code == -1 ? "unexpected-eof" : code == -5 ? "expected-name" :]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) WordError")
string(REPLACE "used == 0 ? alpha(c) : wordByte(c)" "used == 0 ? wordByte(c) : alpha(c)" broken "${original}")
reject("${broken}" "proof-required NameStep")
string(REPLACE "used < 63 ? used + 1 : -3" "used < 62 ? used + 1 : -3" broken "${original}")
reject("${broken}" "proof-required NameStep")
string(REPLACE "quoted == 0 || c == 0 ? -1 : -2" "quoted == 1 || c == 0 ? -1 : -2" broken "${original}")
reject("${broken}" "proof-required NameStep")
string(REPLACE "if (#text >= 2 && text[0] == 49 && text[1] == 47)" "if (#text >= 1 && text[0] == 49 && text[1] == 47)" broken "${original}")
reject("${broken}" "index-range text")
string(REPLACE "if (offset == #text) { [] return 0; }" "if (offset == #text) { [] return 2; }" broken "${original}")
reject("${broken}" "proof-required FactorSign")
string(REPLACE "if (mark == 47) { [scaleBy] return -scaleBy; }" "if (mark == 47) { [scaleBy] return scaleBy; }" broken "${original}")
reject("${broken}" "proof-required FactorSign")
string(REPLACE "c == 10 ? -1 : c == 34 ? 3 : 4"
               "c == 10 ? 0 : c == 34 ? 3 : 4" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanKind")
string(REPLACE "c == 123 ? (prior == 1 ? 0 : 2)"
               "c == 123 ? (prior == 1 ? 2 : 0)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) DocumentMode")
string(REPLACE "mode == 1 ? 0 : -1"
               "mode == 1 ? 0 : 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SymbolWidth")
string(REPLACE "mode == 2 && (b < 48 || b > 57) ? -1 : b == 62"
               "mode == 2 && (b < 48 || b > 58) ? -1 : b == 62" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SymbolWidth")
string(REPLACE "a == 46 ? (b == 46 ? 2 : 1)"
               "a == 46 ? (b == 47 ? 2 : 1)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SymbolWidth")
string(REPLACE "decoded >= 4096 || c <= 31"
               "decoded > 4096 || c <= 31" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralWidth")
string(REPLACE "afterByte == 92 || afterByte == 34 ? 2 : 0"
               "afterByte == 92 || afterByte == 34 ? 1 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) LiteralWidth")
# A length may be regrouped only with a fixed, positive offset.
string(REPLACE "lowB != highB || lowB <= 0" "lowB == highB || lowB <= 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WidthBase")
string(REPLACE "lowA > 4096 ? 0 : 2" "lowA > 4096 ? 0 : 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WidthBase")
string(REPLACE "lowB > 4096 ? 0 : 1" "lowB >= 4096 ? 0 : 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WidthBase")

# Direct output must keep both components in order and must not weaken
# the checked producer requirements at a raw boundary.
# A declaration commits all three cells or none. Preserve both i32
# endpoints and the empty, source and graph spellings of a unit.
string(REPLACE "fullWidth == 0 && (lowValue < -2147483648" "fullWidth == 0 && (lowValue <= -2147483648" broken "${original}")
reject("${broken}" "update-value lowCell")
string(REPLACE "valid == 1 ? highValue : highCell[0]" "valid == 0 ? highValue : highCell[0]" broken "${original}")
reject("${broken}" "update-value highCell")
string(REPLACE "valid == 1 ? tag : unitCell[0]" "valid == 1 ? tag : 0" broken "${original}")
reject("${broken}" "update-value unitCell")
# Source and graph declarations use the same checked array layout.
string(REPLACE "descriptor < 16392 ? 0 : (descriptor - 16384) / 8;"
               "descriptor < 16393 ? 0 : (descriptor - 16384) / 8;" broken "${original}")
reject("${broken}" "postcondition.*CellOwner|proof-required.*CellOwner")
string(REPLACE "return n < 8 ? specId * 8 + n : 0;"
               "return n < 7 ? specId * 8 + n : 0;" broken "${original}")
reject("${broken}" "postcondition.*BeginParameter|proof-required.*BeginParameter")
string(REPLACE "sizeCell[0] = n == 8 ? 8 : n + 1;"
               "sizeCell[0] = n == 8 ? 0 : n + 1;" broken "${original}")
reject("${broken}" "update-value sizeCell")
string(REPLACE "width > 1024 || width == 0 && json == 0 ? 0 : 1;"
               "width > 1024 || width == 0 && json == 1 ? 0 : 1;" broken "${original}")
reject("${broken}" "update-value sizeCell|proof-required DeclareWidth|postcondition.*DeclareWidth")
string(REPLACE "total[0] = used < 0 ? total[0] : used;"
               "total[0] = used < 0 ? 0 : used;" broken "${original}")
reject("${broken}" "update-value total")
string(REPLACE "sizeCell[0] = used < 0 ? sizeCell[0] : width;"
               "sizeCell[0] = used < 0 ? 0 : width;" broken "${original}")
reject("${broken}" "update-value sizeCell")
string(REPLACE "tokenKind(current[0]) != (json == 1 ? 3 : 1)"
               "tokenKind(current[0]) != (json == 1 ? 1 : 3)" broken "${original}")
reject("${broken}" "postcondition.*TypeToken|proof-required.*TypeToken")
string(REPLACE "key == skipKey && tokenText(following) == procKey"
               "key == skipKey || tokenText(following) == procKey" broken "${original}")
reject("${broken}" "proof-required SourceSection")
string(REPLACE "key == 0 || key == bufferKey" "key == bufferKey" broken "${original}")
reject("${broken}" "proof-required SourceSection")
string(REPLACE "if (#unit == 0)" "if (#unit == 1)" broken "${original}")
reject("${broken}" "proof-required ShowUnit")
string(REPLACE "[json] if (json == 1) { [unit] return" "[json] if (json == 0) { [unit] return" broken "${original}")
reject("${broken}" "proof-required ShowUnit")
string(REPLACE "[prefix,name] return prefix + name;" "[prefix,name] return name + prefix;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) CName")
string(REPLACE "callee == 0 || callee > limit" "callee == 0 || callee >= limit" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StreamTarget")
string(REPLACE "skipped == 1 || relationOnly == 1 ? 0 : textResult"
               "skipped == 1 && relationOnly == 1 ? 0 : textResult" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StreamTarget")
string(REPLACE "relationOnly == 1 ? 0 : textResult" "relationOnly == 1 ? 0 : 1-textResult" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StreamTarget")
# The suffix length must be checked before the first byte of the slice.
string(REPLACE "if (#name <= 3)" "if (#name <= 2)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MemberLength")
string(REPLACE [=[name[#name-5:#name] != ".json"]=]
               [=[name[#name-5:#name] != ".JSON"]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) MemberLength")
string(REPLACE "return first == 0 ? 1 : -1;" "return first == 0 ? 0 : -1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MemberStep")
string(REPLACE "first == 1 && c == 46 ? -1 : 0;" "first == 1 && c == 46 ? 0 : -1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MemberStep")
# The spelling is part of the compiled value. Check JSON precision, source
# mode, C signed suffixes and the one magnitude that cannot be negated.
string(REPLACE "x < -9007199254740991 || x > 9007199254740991 ? 1 : 0"
  "x < -9007199254740991 || x >= 9007199254740991 ? 1 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) JsonStringRequired")
# Mutate only the implementation, keeping the complete spelling contract.
function(reject_spelling before after)
  string(FIND "${original}" "proc showNumber implements ShowNumber" start)
  string(SUBSTRING "${original}" 0 ${start} head)
  string(SUBSTRING "${original}" ${start} -1 tail)
  string(FIND "${tail}" "\n}" end)
  string(SUBSTRING "${tail}" 0 ${end} body)
  string(SUBSTRING "${tail}" ${end} -1 rest)
  string(REPLACE "${before}" "${after}" altered "${body}")
  reject("${head}${altered}${rest}" "(proof-required|postcondition|slice-range|division-by-zero|overflow)")
endfunction()
reject_spelling("x < -9007199254740991" "x < -9007199254740992")
reject_spelling("x > 9007199254740991" "x >= 9007199254740991")
reject_spelling("mode == 2 && x ==" "mode == 1 && x ==")
reject_spelling("(-9223372036854775807LL - 1LL)" "(-9223372036854775807LL - 0LL)")
reject_spelling("2*(x%10)+199" "2*(x%10)+198")
reject_spelling("x/10 == 0 ?" "x/11 == 0 ?")
reject_spelling("x/1000 == 0 ?" "x/100 == 0 ?")
reject_spelling("x/100+100000000000000000" "x/101+100000000000000000")
reject_spelling("x == 0 ? (mode == 2" "x == 1 ? (mode == 2")
reject_spelling("%10+9)/10" "%10+8)/10")
reject_spelling("x/10%100" "x/100%100")
reject_spelling("x/100000000000000000%100" "x/10000000000000000%100")
reject_spelling("x/1000%100)+200" "x/1000%100)+199")
string(REPLACE "fn identity" "unverified fn identity" exempt "${base}")
reject("${exempt}" "unverified-forbidden.*identity" --strict)
string(REPLACE "return [n] = n;" "return [n] = 1 / n;" broken "${exempt}")
reject("${broken}" "division-by-zero")
string(REPLACE "bodyMatch == 0 || own == 0 || imported == 0" "bodyMatch == 0 || own == 0" broken "${original}")
string(REPLACE "[bodyMatch,own,imported]" "[bodyMatch,own]" broken "${broken}")
reject("${broken}" "proof-required|postcondition")
string(REPLACE "cost <= 1000000 - used" "cost < 1000000 - used" broken "${original}")
reject("${broken}" "proof-required|postcondition")
string(REPLACE "candidate >= capacityLimit" "candidate > capacityLimit" broken "${original}")
reject("${broken}" "postcondition|proof-required|output-range")
string(REPLACE "used[0] = position + 1;" "used[0] = position + 0;" broken "${original}")
reject("${broken}" "update-value")
# Exercise each new obligation before the seed or its children emit C.
string(REPLACE "        word[0] / 64 * 64 + position : position * 64 + word[0] % 64;"
  "        word[0] / 64 * 64 + position : position * 64 + word[0] % 63;" broken "${original}")
reject("${broken}" "update-value word")
# Exact order links require all sixteen coefficients, both exact flags
# and the original direction. An equality query cannot use a strict gap.
string(REPLACE "[baseY,baseZ] if (baseY == baseZ) { [prefix] return prefix; }"
  "[baseY,baseZ] if (baseY == baseZ) { [] return 0; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FollowAffine")
string(REPLACE "[equalityOnly] if (equalityOnly == 1) { [] return 3; }\n    [followRange,prefix,baseY,baseZ]"
  "[equalityOnly] if (equalityOnly == 0) { [] return 3; }\n    [followRange,prefix,baseY,baseZ]" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FollowAffine")
string(REPLACE "return followRange(prefix,baseY,baseY,baseZ,baseZ);"
  "return followRange(prefix,baseZ,baseZ,baseY,baseY);" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FollowAffine")
string(REPLACE "unknownA != 0 || unknownB != 0 || baseA != baseB"
  "unknownA != 0 || unknownB != 0 || baseA > baseB" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MatchBases")
string(REPLACE "unknownA != 0 || unknownB != 0 || baseA != baseB"
  "unknownA != 0 && unknownB != 0 || baseA != baseB" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MatchBases")
string(REPLACE "a[14] == b[14] && a[15] == b[15]"
               "a[14] == b[14] && a[14] == b[14]" broken "${original}")
reject("${broken}" "(proof-required|postcondition) SameTerms")
string(REPLACE "id != y ? (id != x ? 0 : 1) : -1;"
  "id != y ? (id != x ? 0 : -1) : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OrderRoute")
string(REPLACE "id != y ? (id != x ? 0 : 1) : -1;"
  "id != x ? (id != y ? 0 : -1) : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) OrderRoute")
string(REPLACE "[lowEnd,highEnd] if (lowEnd >= highEnd) { [] return 0; }"
  "[lowEnd,highEnd] if (lowEnd > highEnd) { [] return 0; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FixedEnd")
string(REPLACE "loX != lowEnd && loX != highEnd ? 0 : x;"
  "loX != lowEnd || loX != highEnd ? 0 : x;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FixedEnd")
string(REPLACE "loY == lowEnd || loY == highEnd ? y : 0;"
  "loY == lowEnd && loY == highEnd ? y : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FixedEnd")

# Whole views never address comparison rows. Every slice must recover
# the exact owner and start, including the first live symbolic row.
string(REPLACE "start > 0 ? start - 32 : 0"
  "start > 0 ? start - 33 : 0" broken "${original}")
reject("${broken}" "proof-required SymbolicView")
string(REPLACE "return owner * 32736 + startCode;"
  "return owner * 32736 + 0 * startCode;" broken "${original}")
reject("${broken}" "proof-required SymbolicView")
string(REPLACE "return [binding] = binding / 32736;"
  "return [binding] = binding / 32737;" broken "${original}")
reject("${broken}" "output-range viewOwner")
string(REPLACE "if (startCode == 0) { [] return 0; }"
  "if (startCode <= 1) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required ViewOffset")
string(REPLACE "return 32 + startCode;"
  "return 31 + startCode;" broken "${original}")
reject("${broken}" "proof-required ViewOffset")
string(REPLACE "lowEnd != width || highEnd != width"
  "lowEnd != width && highEnd != width" broken "${original}")
reject("${broken}" "proof-required FullWindow")

# A length proof must include the whole offset and width. Reject a
# negative starting point and a claim based on the largest possible room.
string(REPLACE "return\n        first > -1 && first < limit+1 && first <= last"
               "return\n        first >= -1 && first < limit+1 && first <= last" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowSource")
string(REPLACE "most < (capacityLimit<0 ? -capacityLimit : capacityLimit)+1 && least <= most ? 1 : 0;"
               "most < (capacityLimit<0 ? -capacityLimit : capacityLimit) && least <= most ? 1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowSource")
string(REPLACE "[highEnd] return highEnd;"
  "[lowEnd] return lowEnd;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowPrefix")
string(REPLACE "return [prefix,width] = prefix + width;"
  "return [width] = width;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowNeed")
string(REPLACE "[needed,lowEnd] return needed > lowEnd ? 0 : 1;"
  "[needed,lowEnd] return needed >= lowEnd ? 0 : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowRoom")
string(REPLACE "[needed,lowEnd] return needed > lowEnd ? 0 : 1;"
  "[needed,highEnd] return needed > highEnd ? 0 : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) WindowRoom")

# Rank comparisons must reject a reversed sign, an inexact unit step,
# subtraction with exchanged operands, or a weak premise treated as strict.
string(REPLACE "var stepDirection = (1 - 2*minus)*orientation;"
               "var stepDirection = (2*minus - 1)*orientation;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StepOrder")
string(REPLACE "if (minus >= matchY)"
               "if (minus > matchY)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StepOrder")
string(REPLACE "hiY < 0 ? -stepDirection"
               "hiY <= 0 ? -stepDirection" broken "${original}")
reject("${broken}" "(proof-required|postcondition) StepOrder")
string(REPLACE "if (lowEnd != highEnd) { [] return 0; }"
  "if (lowEnd < highEnd) { [] return 0; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) UnitStep")
string(REPLACE "[k,stepX,y] return k == 1 ? stepX * y : 0;"
  "[k,stepX,y] return k != 0 ? stepX * y : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdjacentRow")
string(REPLACE "[k,stepY,x] return k * stepY * x;"
  "[k,stepY,x] return -k * stepY * x;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdjacentRow")
string(REPLACE "if (prior == -step) { [step] return -2 * step; }"
  "if (prior == -step) { [step] return -step; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdjacentOrder")
string(REPLACE "[step,prior] return step * prior >= 0 ? step : 3;"
  "[step,prior] return step * prior != 0 ? step : 3;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdjacentOrder")
# A duplicate must leave the reserved row empty, including its location.
string(REPLACE "location[0] = prior == 0 ? at : 0;"
  "location[0] = prior == 0 ? at : at;" broken "${original}")
reject("${broken}" "update-value location")
string(REPLACE "location[0] = prior == 0 ? at : 0;"
  "location[0] = prior == 0 ? at - 1 : 0;" broken "${original}")
reject("${broken}" "assertion proof required|update-value location")
string(REPLACE "reverse[0] == 0 && location[0] == 0;" "reverse[0] == 0;" broken "${original}")
reject("${broken}" "update-value location")
string(REPLACE "total[0] = prior == 0 ? id : total[0];"
  "total[0] = prior == 0 ? id : total[0] + 1;" broken "${original}")
reject("${broken}" "update-value total")
string(REPLACE "[pos,visible] if (pos >= visible)"
  "[pos,visible] if (pos > visible)" broken "${original}")
reject("${broken}" "proof-required LocalIndex")
string(REPLACE "[names,pos,key] return names[pos] == key ? pos : -1;"
  "[names,pos,key] return names[pos] != key ? pos : -1;" broken "${original}")
reject("${broken}" "proof-required LocalIndex")
string(REPLACE "[names,used,key] names[used] = key;"
  "[names,used,key] names[63 - used] = key;" broken "${original}")
reject("${broken}" "update-index names")
string(REPLACE "[hiCell,right] hiCell[0] = right;"
  "[hiCell,left] hiCell[0] = left;" broken "${original}")
reject("${broken}" "update-value hiCell")
string(REPLACE "owner * 32 + (reference - 2 - params);"
  "owner * 32 + (reference - 1 - params);" broken "${original}")
reject("${broken}" "proof-required DataParent")
string(REPLACE "lines[31] = lines[31];" "lines[31] = lines[30];" broken "${original}")
reject("${broken}" "update-value lines")
string(REPLACE "lines[prior] = position;" "lines[31 - prior] = position;" broken "${original}")
reject("${broken}" "update-index lines")
string(REPLACE "[used,prior] used[0] = prior + 1;" "[used,prior] used[0] = prior;" broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "[owner,prior] return owner * 32 + prior;" "[owner,prior] return owner * 32 + (31 - prior);" broken "${original}")
reject("${broken}" "proof-required Node")
string(REPLACE "[owner] return owner*8+7;" "[owner] return owner*8+6;" broken "${original}")
reject("${broken}" "proof-required WriteTarget")
string(REPLACE "[name,candidate] = name == candidate ? 1 : 0;"
               "[name,candidate] = name <= candidate ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required SameName")
string(REPLACE "[tag] = tag < 65536 ? tag : 0;" "[tag] = tag < 65535 ? tag : 0;" broken "${original}")
reject("${broken}" "proof-required ConcreteUnit")
string(REPLACE "if (left == 65536) { [right] return right; }" "if (left == 0) { [right] return right; }" broken "${original}")
reject("${broken}" "proof-required UnitRule")
string(REPLACE "left == right ? 0 : -2;" "left != right ? 0 : -2;" broken "${original}")
reject("${broken}" "proof-required UnitRule")
string(REPLACE "if (left == textTag || right == textTag)" "if (left == textTag && right == textTag)" broken "${original}")
reject("${broken}" "proof-required UnitRule")
string(REPLACE "mode == 0 && left == right ? left : -3;" "mode == 1 && left == right ? left : -3;" broken "${original}")
reject("${broken}" "proof-required UnitRule")
string(REPLACE "power[0] = combined;" "power[0] = -combined;" broken "${original}")
reject("${broken}" "update-value power")
# A fresh operand resets the per-input limit. A reciprocal skips "1/".
string(REPLACE "[scan,scaleBy] scan[4] = scaleBy == 0 ? scan[4] : 0;"
               "[scan,scaleBy] scan[4] = scaleBy != 0 ? scan[4] : 0;" broken "${original}")
reject("${broken}" "update-value scan")
string(REPLACE "[scan,pos] scan[1] = pos;" "[scan,pos] scan[1] = pos == 2 ? 0 : pos;" broken "${original}")
reject("${broken}" "update-value scan")
# Invalid syntax wins over the 16-factor limit. Advance on the first byte too.
string(REPLACE "[signal,used] return signal == -2 ? -2 :" "[signal,used] return signal == -2 && used < 16 ? -2 :"
               broken "${original}")
reject("${broken}" "proof-required ScanFactor")
string(REPLACE "[scan,signal] scan[3] = scan[3] + (signal > 0 ? 1 : 0);"
               "[scan,signal] scan[3] = scan[3] + (signal > 1 ? 1 : 0);" broken "${original}")
reject("${broken}" "update-value scan")
# Append to the last row, preserve a displaced negative exponent and
# merge equal names using the incoming sign.
string(REPLACE "[scan] scan[0] = scan[0] + 1;" "[scan] scan[0] = scan[0] + (scan[0] == 31 ? 0 : 1);" broken "${original}")
reject("${broken}" "update-value scan")
string(REPLACE "[scan,prior] scan[5] = prior;" "[scan,prior] scan[5] = prior < 0 ? -prior : prior;" broken "${original}")
reject("${broken}" "update-value scan")
string(REPLACE "addPower(power,scan[5]);" "addPower(power,-scan[5]);" broken "${original}")
reject("${broken}" "update-value power")
string(REPLACE "[before] if (before == 1) {" "[before] if (before == 0) {" broken "${original}")
reject("${broken}" "update-value entry")
string(REPLACE "[side] if (side < 0) { [power]" "[side] if (side > 0) { [power]" broken "${original}")
reject("${broken}" "postcondition FactorCopies")
string(REPLACE "if (width > 16 - prior)" "if (width >= 16 - prior)" broken "${original}")
reject("${broken}" "proof-required CountFactors")
string(REPLACE "return [bit] = (1 + bit % 2)" "return [bit] = (2 - bit % 2)" broken "${original}")
reject("${broken}" "proof-required CallMask")
string(REPLACE "[flags,mask,seenBefore] flags[0] = seenBefore == 0 ? flags[0] + mask : flags[0];" "[flags,mask,seenBefore] flags[0] = seenBefore == 0 ? mask : flags[0];" broken "${original}")
reject("${broken}" "update-value flags")
string(REPLACE "entry[0] = seenBefore == 0 ? key : entry[0];" "entry[0] = seenBefore != 0 ? key : entry[0];" broken "${original}")
reject("${broken}" "update-value entry")
string(REPLACE "total[0] = seenBefore == 0 ? rowId : total[0];" "total[0] = seenBefore != 0 ? rowId : total[0];" broken "${original}")
reject("${broken}" "update-value total")
string(REPLACE "[found] found[0] = 0;" "[found] found[0] = 1;" broken "${original}")
reject("${broken}" "update-value found")
string(REPLACE "[lowCell,lowInput] lowCell[7] = lowInput[7];" "[lowCell,lowInput] lowCell[7] = lowInput[6];" broken "${original}")
reject("${broken}" "update-value lowCell")
string(REPLACE "[ceiling,point,valid] ceiling[0] = valid == 1 ? point - 1 : ceiling[0];" "[ceiling,point,valid] ceiling[0] = valid == 1 ? point : ceiling[0];" broken "${original}")
reject("${broken}" "update-value ceiling")
string(REPLACE "[leftCell,rightCell] leftCell[0] = rightCell[0] + 1;" "[leftCell,rightCell] leftCell[0] = rightCell[0];" broken "${original}")
reject("${broken}" "update-value leftCell")
string(REPLACE "[rightCell,original] rightCell[0] = original;" "[rightCell,original] rightCell[0] = original - 1;" broken "${original}")
reject("${broken}" "update-value rightCell")
string(REPLACE "[minimum,maximum] if (minimum > maximum) { [] return -1; }" "[minimum,maximum] if (minimum > maximum) { [] return 1; }" broken "${original}")
reject("${broken}" "proof-required RangeState")
string(REPLACE "[terms] if (terms[15] != 0) { [] return 15; }" "[terms] if (terms[15] != 0) { [] return 14; }" broken "${original}")
reject("${broken}" "proof-required FirstAxis")
string(REPLACE "[v,multiplier,base,side] return v - multiplier*base + multiplier*side;" "[v,multiplier,base,side] return v - multiplier*base - multiplier*side;" broken "${original}")
reject("${broken}" "proof-required ScaledBound")
string(REPLACE "return [side,base,multiplier,v] = ((side-base) % multiplier == 0 ?" "return [side,base,multiplier,v] = ((side-base) % multiplier != 0 ?" broken "${original}")
reject("${broken}" "proof-required DividedBound")
string(REPLACE "[multiplier,side] var sense = multiplier*side;" "[multiplier,side] var sense = -multiplier*side;" broken "${original}")
reject("${broken}" "update-value left")
string(REPLACE "[status,old] status[0] = old > 0 ? old : -1;"
  "[status,old] status[0] = old > 0 ? old : 0;" broken "${original}")
reject("${broken}" "update-value status")
string(REPLACE "[prior,predecessor] = prior <= predecessor ? predecessor + 1 : prior;"
  "[prior,predecessor] = prior < predecessor ? predecessor + 1 : prior;" broken "${original}")
reject("${broken}" "output-range nextWave")
string(REPLACE "[scheduleCell,rowId] scheduleCell[0] = rowId;"
  "[scheduleCell,rowId] scheduleCell[0] = rowId - 1;" broken "${original}")
reject("${broken}" "update-value scheduleCell")
string(REPLACE "return [position] = position + 16384;" "return [position] = position + 8192;" broken "${original}")
reject("${broken}" "output-range parameterRow")
string(REPLACE "return [descriptor] = descriptor >= 16392 ? descriptor - 16384 : 0;"
               "return [descriptor] = descriptor > 16392 ? descriptor - 16384 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FormalPosition")
string(REPLACE "width > 0 ? parameterRow(specId * 8 + position) : 0;"
  "width > 0 ? parameterRow(specId * 8 + 7 - position) : 0;" broken "${original}")
reject("${broken}" "proof-required ViewSlot")
string(REPLACE "[sourceCell,position] sourceCell[0] = position;" "[sourceCell,position] sourceCell[0] = position - 1;" broken "${original}")
reject("${broken}" "update-value sourceCell")
string(REPLACE "[edgeCell,operand] edgeCell[0] = operand;" "[edgeCell,operand] edgeCell[0] = operand - 1;" broken "${original}")
reject("${broken}" "update-value edgeCell")
# Signed heights, ordered operand pairs and executable continuations.
string(REPLACE "depth >= level ? depth + 1 : level"
  "depth > level ? depth + 1 : level" broken "${original}")
reject("${broken}" "update-value levelCell")
string(REPLACE "[levelCell,subHeight,nextLevel] levelCell[0] = levelCell[0] < 0 || subHeight < 0"
  "[levelCell,subHeight,nextLevel] levelCell[0] = levelCell[0] < 0 && subHeight < 0" broken "${original}")
reject("${broken}" "update-value levelCell")
string(REPLACE "payload == resultName && reads == 1" "payload == resultName || reads == 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MarkResult")
string(REPLACE "kind == indexTag || kind == spanTag ? 1 : 0" "kind == indexTag && kind == spanTag ? 1 : 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) MarkResult")
string(REPLACE "[level] = level > 0 ? 0 : 1;"
  "[level] = level > 1 ? 0 : 1;" broken "${original}")
reject("${broken}" "proof-required Mentions")
string(REPLACE "[levelCell,tag] levelCell[0] = tag < 0 ? -1 : 1;"
  "[levelCell,tag] levelCell[0] = tag < 0 ? 1 : 1;" broken "${original}")
reject("${broken}" "update-value levelCell")
# Keep the contract intact when mutating the matching implementation.
function(alter_match marker from to expected)
  string(FIND "${original}" "${marker}" offset)
  string(SUBSTRING "${original}" 0 ${offset} prefix)
  string(SUBSTRING "${original}" ${offset} -1 tail)
  string(FIND "${tail}" "\n}" end)
  string(SUBSTRING "${tail}" 0 ${end} body)
  string(SUBSTRING "${tail}" ${end} -1 suffix)
  string(REPLACE "${from}" "${to}" broken "${body}")
  reject("${prefix}${broken}${suffix}" "(proof-required|postcondition) ${expected}")
endfunction()
alter_match("fn sameNode implements" "valueA == valueB" "valueA != valueB" SameNode)
alter_match("fn sameNode implements" [=[kindA != "call"]=] [=[kindA != "id"]=] SameNode)
alter_match("fn sameNode implements" [=[kindA == "id"]=] [=[kindA != "call"]=] SameNode)
alter_match("fn sameNode implements" "targetA == targetB" "targetA != targetB" SameNode)
alter_match("fn sameNode implements" "targetB < 16384" "targetB <= 16384" SameNode)
alter_match("fn extendMatch implements" "width>3" "width>2" ExtendMatch)
alter_match("fn extendMatch implements" "width!=other" "width<other" ExtendMatch)
alter_match("fn extendMatch implements" "slotA!=slotB" "slotA<slotB" ExtendMatch)
alter_match("fn extendMatch implements" "left[1]>=a" "left[1]>a" ExtendMatch)
alter_match("fn extendMatch implements" "b-right[2]" "b-right[1]" ExtendMatch)
alter_match("fn extendMatch implements" "left[2]<left[0]" "left[2]<left[1]" ExtendMatch)
alter_match("proc matchOperands implements" "span >= a" "span > a" MatchOperands)
alter_match("proc matchOperands implements" "span >= b" "span > b" MatchOperands)
string(REPLACE "[equal] if (equal == 0) { [] return -1; }"
               "[equal] if (equal == 1) { [] return -1; }" broken "${original}")
reject("${broken}" "proof-required MatchOperands")
string(REPLACE "[remaining,a,b] if (remaining > a || remaining > b)"
               "[remaining,a,b] if (remaining > a && remaining > b)" broken "${original}")
reject("${broken}" "proof-required MatchOperands")
string(REPLACE "[remaining] return remaining - 1;"
               "[remaining] return remaining - 2;" broken "${original}")
reject("${broken}" "proof-required MatchOperands")
string(REPLACE [=[if (isReturn == 0 || next != 0)]=]
               [=[if (isReturn == 1 || next != 0)]=] broken "${original}")
reject("${broken}" "proof-required ReturnExpression")
string(REPLACE [=[if (isReturn == 0 || next != 0)]=]
               [=[if (isReturn == 0 && next != 0)]=] broken "${original}")
reject("${broken}" "proof-required ReturnExpression")
string(REPLACE [=[solved <= 0 || kind != "=="]=]
               [=[solved < 0 || kind != "=="]=] broken "${original}")
reject("${broken}" "proof-required ReturnExpression")
string(REPLACE [=[solved <= 0 || kind != "=="]=]
               [=[solved <= 0 || kind != "<="]=] broken "${original}")
reject("${broken}" "proof-required ReturnExpression")
string(REPLACE [=[kind != "==" || writes != 0]=]
               [=[kind != "==" || writes > 1]=] broken "${original}")
reject("${broken}" "proof-required ReturnExpression")
string(REPLACE [=[if (leftOp == "id" && leftSlot == ret]=]
               [=[if (leftOp != "id" && leftSlot == ret]=] broken "${original}")
reject("${broken}" "proof-required DirectPost")
string(REPLACE [=[return rightOp == "id" && rightSlot == ret]=]
               [=[return rightOp == "id" && rightSlot != ret]=] broken "${original}")
reject("${broken}" "proof-required DirectPost")
string(REPLACE [=[return rightOp == "id" && rightSlot == ret && left == solved]=]
               [=[return rightOp == "id" && rightSlot == ret && left != solved]=] broken "${original}")
reject("${broken}" "proof-required DirectPost")
string(REPLACE "[flowLink,ghost,skip] flowLink[0] = ghost == 0 ? 0 : skip;"
  "[flowLink,ghost,skip] flowLink[0] = ghost == 1 ? 0 : skip;" broken "${original}")
reject("${broken}" "update-value flowLink")
string(REPLACE "[flowLink,here] = flowLink >= 0 ? here : -flowLink - 1;"
  "[flowLink,here] = flowLink > 0 ? here : -flowLink - 1;" broken "${original}")
reject("${broken}" "output-range executable")
string(REPLACE "[flowLink,continuation] flowLink[0] = flowLink[0] < 0 ?"
  "[flowLink,continuation] flowLink[0] = flowLink[0] <= 0 ?" broken "${original}")
reject("${broken}" "update-value flowLink")
string(REPLACE "[isLoop,here,continuation] return isLoop == 1 ?"
  "[isLoop,here,continuation] return isLoop == 0 ?" broken "${original}")
reject("${broken}" "proof-required PlanFlow")
string(REPLACE "[cursorCell,head] cursorCell[0] = head;"
  "[cursorCell,head] cursorCell[0] = head % 16383;" broken "${original}")
reject("${broken}" "update-value cursorCell")
string(REPLACE "[head,dataRoot,statementRoot] return head == 0 ? dataRoot : statementRoot;"
  "[head,dataRoot,statementRoot] return head == 0 ? statementRoot : dataRoot;" broken "${original}")
reject("${broken}" "output-range initBody")
string(REPLACE "8 * level + position;" "8 * level + (7 - position);" broken "${original}")
reject("${broken}" "proof-required PendingSlot")
string(REPLACE "[cell,operand] cell[0] = operand;" "[cell,operand] cell[0] = operand - 1;" broken "${original}")
reject("${broken}" "update-value cell")
string(REPLACE "[cell] cell[0] = 0;" "[cell] cell[0] = 1;" broken "${original}")
reject("${broken}" "update-value cell")
string(REPLACE "8 * position + category;" "8 * position + (4 - category);" broken "${original}")
reject("${broken}" "proof-required TokenHeader")
string(REPLACE "[header,spelling] = header * 65536 + spelling;" "[header,spelling] = header * 65536 + (65535 - spelling);" broken "${original}")
reject("${broken}" "proof-required PackToken")
string(REPLACE "[word] = word % 65536;" "[word] = word % 65535;" broken "${original}")
reject("${broken}" "proof-required TokenText")
string(REPLACE "[word] = word / 65536 % 8;" "[word] = word / 65536 % 7;" broken "${original}")
reject("${broken}" "proof-required TokenKind")
string(REPLACE "[word] = word / 65536 / 8;" "[word] = word / 65536 / 9;" broken "${original}")
reject("${broken}" "output-range tokenPosition")
string(REPLACE "tokenKind(current[0]) == 0" "tokenKind(current[0]) == 1" broken "${original}")
reject("${broken}" "proof-required NextToken")
string(REPLACE "[position] if (position[0] == 1048575)" "[position] if (position[0] == 1048574)" broken "${original}")
reject("${broken}" "proof-required NextToken")
string(REPLACE "[current,word] current[0] = word;" "[current,word] current[0] = word - 1;" broken "${original}")
reject("${broken}" "update-value current")
string(REPLACE "[previous] return previous;" "[previous] return previous % 65535;" broken "${original}")
reject("${broken}" "proof-required SetToken")
string(REPLACE "tokenKind(current[0]) == 3" "tokenKind(current[0]) == 2" broken "${original}")
reject("${broken}" "proof-required Peek")
# Reject quoted syntax, changed cursor effects and loss of EOF even if
# all token words and physical indices still satisfy their type bounds.
string(REPLACE "tokenKind(current[0]) != 3" "tokenKind(current[0]) != 2" broken "${original}")
reject("${broken}" "update-value position")
string(REPLACE "moved == 1 ? next : position[0]" "moved == 1 ? position[0] : next" broken "${original}")
reject("${broken}" "update-value position")
string(REPLACE "moved == 1 ? following : current[0]" "moved == 1 ? current[0] : following" broken "${original}")
reject("${broken}" "update-value current")
string(REPLACE [=[[scan] if (scan < -1)]=]
               [=[[scan] if (scan < -2)]=] broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE [=[[scan] return scan;]=]
               [=[[scan] return scan+1;]=] broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE [=[expected <= 0 || tokenKind(current[0]) != 3]=]
               [=[expected == 0 || tokenKind(current[0]) != 3]=] broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE [=[expected <= 0 ? prior : 1]=]
               [=[expected <= 0 ? prior : 0]=] broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE [=[expected <= 0 ? prior : 1]=]
               [=[expected == 0 ? prior : 1]=] broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE "if (moved == 0) { [] return -1; }" "if (moved == 0) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required Pop")
string(REPLACE "return tokenPosition(current[0]);" "return tokenPosition(current[0]) + 1;" broken "${original}")
reject("${broken}" "output-range row")
string(REPLACE "[signs,value] return signs % 2 == 1 ? -value : value;" "[signs,value] return signs % 2 == 0 ? -value : value;" broken "${original}")
reject("${broken}" "proof-required SignedCoefficient")
# The operands must denote the same value, with the correct direction.
string(REPLACE "directId != owner || ownerId != owner"
               "directId != direct || ownerId != owner" broken "${original}")
reject("${broken}" "proof-required DigitForm")
string(REPLACE "[rightMatches] if (rightMatches == 1)"
               "[rightMatches] if (rightMatches == 0)" broken "${original}")
reject("${broken}" "postcondition RemainingFactor")
string(REPLACE "[leftQuotient,leftMatches] if (leftQuotient == 1 && leftMatches == 1)"
               "[leftQuotient,leftMatches] if (leftQuotient == 1 || leftMatches == 1)" broken "${original}")
reject("${broken}" "proof-required QuotientPair")
string(REPLACE "[modulo,original] return modulo == 0 ? original : 0;"
               "[modulo,original] return modulo == 1 ? original : 0;" broken "${original}")
reject("${broken}" "proof-required DivisionSource")
string(REPLACE "[reversed,matchFirst,secondId] return reversed == 0"
               "[reversed,matchFirst,secondId] return reversed == 1" broken "${original}")
reject("${broken}" "proof-required ReverseSum")
# Even changing a reader and its own contract in lockstep must not
# silently change the interpretation of an encoded token.
string(REPLACE "[word] = word / 65536 % 8;" "[word] = word / 65536 % 7;" broken "${original}")
string(REPLACE "ensures result == (word / 65536) % 8;"
               "ensures result == (word / 65536) % 7;" broken "${broken}")
reject("${broken}" "assertion proof required")
string(REPLACE "[word] = word / 65536 / 8;"
               "[word] = word / 65536 / 8 == 1 ? 2 : word / 65536 / 8;" broken "${original}")
string(REPLACE "ensures result == word / 65536 / 8;"
               "ensures result == (word / 65536 / 8 == 1 ? 2 : word / 65536 / 8);" broken "${broken}")
reject("${broken}" "assertion proof required")
string(REPLACE "subscript >= width" "subscript > width" broken "${original}")
reject("${broken}" "assertion.*proof required")
string(REPLACE "if (prior == 2)" "if (prior == 1)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "exitsA == 0 && a != b[0]" "exitsA == 0 && a == b[0]" broken "${original}")
reject("${broken}" "(postcondition|proof-required) MergeAccess")
string(REPLACE "needCells <= 1024 - prior" "needCells < 1024 - prior" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "baseFrame <= 65408" "baseFrame < 65408" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[resultCell,value] resultCell[0] = value;"
               "[resultCell,value] resultCell[0] = value / 2;" broken "${original}")
reject("${broken}" "update-value resultCell")
string(REPLACE "[cursorCell] cursorCell[0] = cursorCell[0] + 1;"
               "[cursorCell] cursorCell[0] = cursorCell[0] + 0;" broken "${original}")
reject("${broken}" "update-value cursorCell")
string(REPLACE "cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 0;"
               "cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 1;" broken "${original}")
reject("${broken}" "proof-required PublishPure")
string(REPLACE "cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 0;"
               "cursorCell[0] < nodes ? orderedRows[0] : 0;" broken "${original}")
reject("${broken}" "output-range publishPure")
string(REPLACE "cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 0;"
               "cursorCell[0] <= nodes ? orderedRows[cursorCell[0]] : 0;" broken "${original}")
reject("${broken}" "index-range orderedRows")
string(REPLACE "orderedRows[cursorCell[0]+1] < functionId*32+nodes"
               "orderedRows[cursorCell[0]+1] <= functionId*32+nodes" broken "${original}")
reject("${broken}" "output-range publishPure")
string(REPLACE "firstTrue == 0 ? 2 : 1" "firstTrue == 0 ? 1 : 2" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "firstTrue == 1 ? orOp : andOp"
               "firstTrue == 1 ? andOp : orOp" broken "${original}")
reject("${broken}" "proof-required NextOperand")
string(REPLACE "b < a ? b : a" "b > a ? b : a" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "a > 9223372036854775807 / b ? 0" "a >= 9223372036854775807 / b ? 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
# Both token forms must preserve sign, digit bounds and the extra unit at MIN.
string(REPLACE "neg == 0 || c == 57"
               "neg == 0 || c == 56" broken "${original}")
reject("${broken}" "(proof-required|postcondition) DecimalStep")
string(REPLACE "c < 48 || c > 57) { [] return 1; }"
               "c < 48 || c >= 57) { [] return 1; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) DecimalStep")
string(REPLACE "[mode,minus] return mode == 2 ? 1 + minus : 1;"
               "[mode,minus] return mode == 2 ? 2 - minus : 1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) IntegerToken")
string(REPLACE "kind != 3 || minus == 1"
               "kind != 3 || minus == 0" broken "${original}")
reject("${broken}" "(proof-required|postcondition) IntegerToken")
string(REPLACE "return first == 45 ? 4 : 3;"
               "return first == 45 ? 3 : 4;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) IntegerToken")
string(REPLACE "digits == 0 || json == 1 && first == 48"
               "digits == 0 || json == 0 && first == 48" broken "${original}")
reject("${broken}" "(proof-required|postcondition) IntegerHead")
string(REPLACE "(neg == 1 || digits > 1)"
               "(neg == 1 && digits > 1)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) IntegerHead")
string(REPLACE "neg == 0 ? -x : x;"
               "neg == 0 ? x : x;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) DecimalValue")
string(REPLACE "[saved,siteId] saved[0] = siteId;"
               "[saved,siteId] saved[0] = siteId % 65536;" broken "${original}")
reject("${broken}" "update-value saved")
string(REPLACE "digitCell[0] = incomplete == 1 || pivot == 0 ? digitCell[0] : digitCell[0] + 1"
               "digitCell[0] = incomplete == 1 || pivot == 32 ? digitCell[0] : digitCell[0] + 1" broken "${original}")
reject("${broken}" "update-value digitCell")
string(REPLACE "descriptor >= 16384 && declared > 0 ? 1 : 0" "descriptor >= 16384 && declared > 1 ? 1 : 0" broken "${original}")
reject("${broken}" "update-value tally")
string(REPLACE "rightEnd < 0 ? 0" "rightEnd <= 0 ? 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[progress,pivot,incomplete] progress[1] = incomplete == 1 ? progress[1] : pivot;"
               "[progress,pivot,incomplete] progress[2] = incomplete == 1 ? progress[1] : pivot;" broken "${original}")
reject("${broken}" "update-index progress")
string(REPLACE "[digits,selected] digits[0] = selected;"
               "[digits,selected] digits[0] = -selected;" broken "${original}")
reject("${broken}" "update-value digits")
string(REPLACE "[kinds,factKind] kinds[0] = factKind;"
               "[kinds,factKind] kinds[0] = 3 - factKind;" broken "${original}")
reject("${broken}" "update-value kinds")
string(REPLACE "[saved,siteId] saved[0] = siteId;"
               "[saved,siteId] saved[1] = siteId;" broken "${original}")
reject("${broken}" "update-index saved")
string(REPLACE "[saved,last] saved[2] = last;"
               "" broken "${original}")
reject("${broken}" "update-required saved")
string(REPLACE "[cursorCell,rowLimit] var next: 0..32767 = cursorCell[0] >= rowLimit ? 0 : cursorCell[0]+1"
               "[cursorCell,rowLimit] var next: 0..32767 = cursorCell[0] >= rowLimit ? 1 : cursorCell[0]+1" broken "${original}")
reject("${broken}" "update-value cursorCell|proof-required StoreRow")
string(REPLACE "needCells > 0 && needCells <= 1024 - prior"
               "needCells >= 0 && needCells <= 1024 - prior" broken "${original}")
reject("${broken}" "(postcondition|proof-required) ReserveCells")
string(REPLACE "needCells > 0 && needCells <= 1024 - prior"
               "needCells > 0 && needCells < 1024 - prior" broken "${original}")
reject("${broken}" "(postcondition|proof-required) ReserveCells")
# Fact rows, live values and cleared expression records must stay distinct.
string(REPLACE "source >= 33 && source <= last[0] && requested <= 32"
               "source >= 32 && source <= last[0] && requested <= 32" broken "${original}")
reject("${broken}" "update-value last")
string(REPLACE "source >= 33 && source <= last[0] && requested <= 32"
               "source >= 33 && source < last[0] && requested <= 32" broken "${original}")
reject("${broken}" "update-value last")
string(REPLACE "var fresh = storeRow(last,32767);"
               "var fresh = storeRow(last,32766);" broken "${original}")
reject("${broken}" "update-value last")
string(REPLACE "source <= last[0] && requested <= 32"
               "source <= last[0] && requested < 32" broken "${original}")
reject("${broken}" "postcondition.*ReserveCopy|proof-required.*ReserveCopy")
string(REPLACE "[last] last[0] = last[0];"
               "[last] last[0] = 0;" broken "${original}")
reject("${broken}" "update-value last")
string(REPLACE "[rootCell,expressionId] rootCell[0] = expressionId;"
               "[rootCell,expressionId] rootCell[0] = expressionId == 33 ? 34 : expressionId;" broken "${original}")
reject("${broken}" "update-value rootCell")
string(REPLACE "[rightCell] rightCell[0] = 0;"
               "[rightCell] rightCell[0] = rightCell[0];" broken "${original}")
reject("${broken}" "update-value rightCell")
string(REPLACE "[rootCell,rowId] rootCell[0] = rowId;"
               "[rootCell,rowId] rootCell[0] = rowId == 34 ? 33 : rowId;" broken "${original}")
reject("${broken}" "update-value rootCell")
string(REPLACE "[opCell,token] opCell[0] = token;\n    [rowId] return rowId;"
               "[opCell,token] opCell[0] = token == 1 ? 2 : token;\n    [rowId] return rowId;" broken "${original}")
reject("${broken}" "update-value opCell")
string(REPLACE "[opCell,token] opCell[0] = token;\n    [groupId] return groupId;"
               "[opCell,token] opCell[0] = token == 1 ? 2 : token;\n    [groupId] return groupId;" broken "${original}")
reject("${broken}" "update-value opCell")
string(REPLACE "[cursorCell,next] cursorCell[0] = next == 0 ? cursorCell[0] : next;"
               "[cursorCell,next] cursorCell[0] = next == 0 ? 0 : next;" broken "${original}")
reject("${broken}" "update-value cursorCell")
string(REPLACE "[regions] regions[1] = 0;"
               "[regions] regions[1] = 1;" broken "${original}")
reject("${broken}" "update-value regions")
string(REPLACE "[regions] regions[2] = 0;"
               "[regions] regions[2] = 1;" broken "${original}")
reject("${broken}" "update-value regions")
string(REPLACE "[tally,borrowed] tally[0] = tally[0] + borrowed;"
               "[tally,borrowed] tally[0] = tally[0] + (1-borrowed);" broken "${original}")
reject("${broken}" "update-value tally")
string(REPLACE "descriptor < 16384 && stateCode == 1 ? 1 : borrowed"
               "descriptor < 16384 && stateCode != 1 ? 1 : borrowed" broken "${original}")
reject("${broken}" "proof-required WriteAccess")
string(REPLACE "return descriptor == 0 ? 0 : descriptor < 16384 && stateCode == 1"
               "return descriptor == 0 ? 1 : descriptor < 16384 && stateCode == 1" broken "${original}")
reject("${broken}" "proof-required WriteAccess")
string(REPLACE "return afterBody > before ? 2 : 0;"
               "return afterBody >= before ? 2 : 0;" broken "${original}")
reject("${broken}" "postcondition LoopPlan")
string(REPLACE "[exits] if (exits == 1) { [] return 1; }"
               "[exits] if (exits == 0) { [] return 1; }" broken "${original}")
reject("${broken}" "proof-required LoopPlan")
string(REPLACE "[condition] if (condition == 0) { [] return 0; }"
               "[condition] if (condition == 1) { [] return 0; }" broken "${original}")
reject("${broken}" "postcondition LoopTurn")
string(REPLACE "[mode] if (mode < 2) { [] return 1; }"
               "[mode] if (mode <= 2) { [] return 1; }" broken "${original}")
reject("${broken}" "proof-required LoopTurn")
string(REPLACE "return remaining > 1 ? 2 : -1;"
               "return remaining >= 1 ? 2 : -1;" broken "${original}")
reject("${broken}" "proof-required LoopTurn")
string(REPLACE "viewBase % 1024 + width > 1024" "viewBase % 1024 + width >= 1024" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "digitCell[0] < saved[2] && saved[2] < 8"
               "digitCell[0] < saved[2] && saved[2] < 9" broken "${original}")
reject("${broken}" "update-value digitCell")
string(REPLACE "offsets[position] = changed;" "offsets[15-position] = changed;" broken "${original}")
reject("${broken}" "update-index")
string(REPLACE "offsets[position] = minimum;" "offsets[position] = 0;" broken "${original}")
string(REPLACE "[offsets,position,minimum] offsets[position] = 0;" "[offsets,position] offsets[position] = 0;" broken "${broken}")
reject("${broken}" "update-value")
# Actual numeric endpoints and source identity must survive guard replay.
string(REPLACE "base + width > 1024 || base + index > 1023" "base + width >= 1024 || base + index > 1023" broken "${original}")
reject("${broken}" "proof-required.*SampleAddress")
string(REPLACE "if (sources[15] == e) { [] return 15; }" "if (sources[15] == e) { [] return 14; }" broken "${original}")
reject("${broken}" "proof-required.*FirstSample")
string(REPLACE "active <= first ? 16 : first" "active < first ? 16 : first" broken "${original}")
reject("${broken}" "postcondition SampleAxis")
string(REPLACE "[dest,previous] dest[0] = previous;" "[dest,previous] dest[0] = previous == 0 ? 1 : previous;" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "[dest,candidate] dest[0] = candidate;" "[dest,candidate] dest[0] = candidate == 0 ? 1 : candidate;" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "return -first == lowEnd ? lowEnd : 0;" "return -first == lowEnd ? 0 : lowEnd;" broken "${original}")
reject("${broken}" "proof-required.*TrialLink")
string(REPLACE "backwards == 0 ? 2+prior" "backwards == 1 ? 2+prior" broken "${original}")
reject("${broken}" "update-value orderCell")
string(REPLACE "chainCode[0] = carry == 1 ? code : parent;" "chainCode[0] = carry == 0 ? code : parent;" broken "${original}")
reject("${broken}" "update-value chainCode")
string(REPLACE "pointCell[0] : trialPart(v,d,modulo)" "pointCell[0] : trialPart(v,d,1-modulo)" broken "${original}")
reject("${broken}" "update-value pointCell")
string(REPLACE "(code > 0 ? code : -code) - 2;" "(code > 0 ? code : -code) - 1;" broken "${original}")
reject("${broken}" "output-range carryDigit")
string(REPLACE "[v] return v > -9223372036854775808 ? -v : 9223372036854775807;"
               "[v] return v > -9223372036854775808 ? -v : 0;" broken "${original}")
reject("${broken}" "proof-required.*OrientTrial")
string(REPLACE "if (productFits(q,d) == 0)" "if (productFits(q,d) == 1)" broken "${original}")
reject("${broken}" "proof-required.*TrialProduct|overflow")
string(REPLACE "return modulo == 1 ? v%d : v/d;" "return modulo == 1 ? v/d : v%d;" broken "${original}")
reject("${broken}" "proof-required.*TrialPart")
string(REPLACE "return base < 0 || first >= 0 ? first : 0;" "return base <= 0 || first >= 0 ? first : 0;" broken "${original}")
reject("${broken}" "proof-required.*TrialDigit")
string(REPLACE "if (base < 0 && targetDigit > 0)" "if (base > 0 && targetDigit > 0)" broken "${original}")
reject("${broken}" "proof-required.*AdvanceDigit")
string(REPLACE "minimum[0] = bound > minimum[0] ? bound : minimum[0];"
               "minimum[0] = bound > minimum[0] ? minimum[0] : bound;" broken "${original}")
reject("${broken}" "update-value minimum|assignment-range minimum")
string(REPLACE "if (selected == 0)" "if (selected >= 0)" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "versionA != versionB || ownerA != ownerB" "versionA != versionB && ownerA != ownerB" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "combined: 0..3 = accessMode == 0" "combined: 0..3 = accessMode == 1" broken "${original}")
reject("${broken}" "update-value access|proof-required MergeUse")
string(REPLACE "modeCell[0] = writing == 0 ? bits : 0" "modeCell[0] = writing == 1 ? 0 : bits" broken "${original}")
reject("${broken}" "update-value modeCell")
string(REPLACE "return writing == 2 ? 0 : writing == 0" "return writing == 2 ? 1 : writing == 0" broken "${original}")
reject("${broken}" "proof-required TakeAccess")
string(REPLACE "modeCell[0] = writing == 0 ? bits : 0" "modeCell[0] = writing == 0 ? 0 : bits" broken "${original}")
reject("${broken}" "update-value modeCell")
string(REPLACE "return writing == 2 ? 0 : writing == 0" "return writing == 2 ? 0 : writing == 1" broken "${original}")
reject("${broken}" "proof-required TakeAccess")
string(REPLACE "[entry] return entry == 0" "[entry] return entry == 1" broken "${original}")
reject("${broken}" "proof-required AccessPrefix")
string(REPLACE "[section] if (section == 2) { [] return \"]," "[section] if (section == 3) { [] return \"]," broken "${original}")
reject("${broken}" "proof-required AccessPrefix")
string(REPLACE "entry > 0 ? 4 : entry == 0 ? 2 : 6" "entry > 0 ? 4 : entry == 0 ? 2 : 4" broken "${original}")
reject("${broken}" "postcondition ReportLimit")
string(REPLACE "section > 2 ? definitions" "section >= 2 ? definitions" broken "${original}")
reject("${broken}" "proof-required ReportSize")
string(REPLACE "takeAccess(modeCell,section == 1" "takeAccess(modeCell,section == 0" broken "${original}")
reject("${broken}" "update-value modeCell")
string(REPLACE "fault == 1 && (section == 4" "fault == 1 && (section == 3" broken "${original}")
reject("${broken}" "proof-required ReportMember")
string(REPLACE "[fault] return fault == 2 ? 1 : 0" "[fault] return fault == 1 ? 1 : 0" broken "${original}")
reject("${broken}" "proof-required ReportMember")
string(REPLACE "section == 5 && found == 0" "section == 5 && found == 1" broken "${original}")
reject("${broken}" "proof-required ReportLabel")
# Each change below keeps the declared graph intact. The executable proof
# kernels must reject errors in sign selection, aliasing and tightening.
string(REPLACE "head == 62 ? 4 : 1" "head == 62 ? 1 : 4" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "predicate >= 4 ? 1" "predicate > 4 ? 1" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[last] if (last == 0) { [predicate] return predicate == 3"
               "[last] if (last >= 0) { [predicate] return predicate == 3" broken "${original}")
reject("${broken}" "proof-required DecideRelation")
string(REPLACE "[first] if (first == 0) { [predicate] return predicate == 6"
               "[first] if (first == 0) { [predicate] return predicate == 3" broken "${original}")
reject("${broken}" "proof-required DecideRelation")
# Inclusive order permits equality. Deliberately use it as a strict
# comparison, corrupt the import quota or trust an exempt callee.
string(REPLACE "if (prefix < 0 && suffix > 0 || prefix > 0 && suffix < 0) { [] return 3; }"
               "if (prefix < 0 && suffix > 0 || prefix > 0 && suffix < 0) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required.*ComposeOrder")
string(REPLACE "[prefix] if (prefix == 1 || prefix == -1)"
               "[prefix] if (prefix >= 1 || prefix == -1)" broken "${original}")
reject("${broken}" "proof-required.*ComposeOrder")
string(REPLACE "hiY < loZ && prefix <= 0 || hiY == loZ && prefix == -1"
               "hiY < loZ && prefix <= 0 || hiY == loZ && prefix < 0" broken "${original}")
reject("${broken}" "proof-required.*FollowRange")
# Keep the endpoint, its orientation and both kinds of evidence together.
string(REPLACE "[equalityOnly] if (equalityOnly == 1) { [] return 3; }"
               "[equalityOnly] if (equalityOnly == 0) { [] return 3; }" broken "${original}")
reject("${broken}" "proof-required InitialOrder")
string(REPLACE "matchX == 1 || matchY == 0 ? side : -side"
               "matchX == 1 || matchY == 0 ? -side : side" broken "${original}")
reject("${broken}" "update-value oriented")
string(REPLACE "[matchY,x] return matchY == 0 ? 0 : x;"
               "[matchY,x] return matchY == 1 ? 0 : x;" broken "${original}")
reject("${broken}" "proof-required OrderEndpoint")
string(REPLACE "fromB == 0 || equalityOnly == 1 && tail == 0"
               "fromB == 0 || equalityOnly == 0 && tail == 0" broken "${original}")
reject("${broken}" "proof-required NextWalk")
string(REPLACE "hiY == loZ && prefix <= 0) { [] return -2;"
               "hiY == loZ && prefix <= 0) { [] return -1;" broken "${original}")
reject("${broken}" "proof-required FollowRange")
string(REPLACE "hiY != -9223372036854775808 && hiY-1 == loZ"
               "hiY != -9223372036854775808 && hiY-1 >= loZ" broken "${original}")
reject("${broken}" "proof-required FollowRange")
string(REPLACE "loY != 9223372036854775807 && loY+1 == hiZ"
               "loY != 9223372036854775807 && loY+1 <= hiZ" broken "${original}")
reject("${broken}" "proof-required FollowRange")
string(REPLACE "mergeOrder(prior,0,0,inferred,reverse,1);"
               "mergeOrder(prior,0,0,inferred,1-reverse,1);" broken "${original}")
reject("${broken}" "proof-required MergeRange")
string(REPLACE "[inferred] if (inferred == 3) { [prior] return prior; }"
               "[inferred] if (inferred == 3) { [prior] return prior*0; }" broken "${original}")
reject("${broken}" "proof-required MergeRange")
string(REPLACE "[predicate] return predicate == 4 ? 1 : 2;"
               "[predicate] return predicate == 4 ? 1 : 1;" broken "${original}")
reject("${broken}" "proof-required.*ContractOrder")
string(REPLACE "return decideRelation(predicate,-1,0);"
               "return decideRelation(predicate,-1,-1);" broken "${original}")
reject("${broken}" "postcondition.*OrderAnswer")
string(REPLACE "return decideRelation(predicate,0,1);"
               "return decideRelation(predicate,1,1);" broken "${original}")
reject("${broken}" "proof-required OrderAnswer")
string(REPLACE "if (side * stamp == -1)"
               "if (side * stamp < 0)" broken "${original}")
reject("${broken}" "postcondition.*MergeOrder|proof-required.*MergeOrder")
string(REPLACE "[prior,answer] if (prior == -answer)"
               "[prior,answer] if (prior == answer)" broken "${original}")
reject("${broken}" "postcondition.*MergeOrder|proof-required.*MergeOrder")
string(REPLACE "[reverse,joined] var answer = reverse == 1 ? -joined : joined;"
               "[reverse,joined] var answer = reverse == 1 ? joined : -joined;" broken "${original}")
reject("${broken}" "postcondition.*MergeOrder|proof-required.*MergeOrder")
string(REPLACE "reverse == 1 ? -2 : side == -1 ? -1 : side == 1 ? 1 : 2;"
               "reverse == 1 ? -2 : side == -1 ? -1 : side == 1 ? 1 : 1;" broken "${original}")
reject("${broken}" "update-value.*seenCell")
string(REPLACE "[seenCell,reverse,side] seenCell[0] = reverse == 1 ? -2"
               "[seenCell,reverse,side] seenCell[0] = reverse == 1 ? 2" broken "${original}")
reject("${broken}" "update-value.*seenCell")
string(REPLACE "[total,imported] total[1] = total[1]+imported;"
               "[total,imported] total[1] = total[1]+(1-imported);" broken "${original}")
reject("${broken}" "update-value.*total")
string(REPLACE "[skipped] if (skipped != 0)"
               "[skipped] if (skipped == 0)" broken "${original}")
reject("${broken}" "postcondition.*CallEvidence")
string(REPLACE "position >= ret || position >= 8"
               "position > ret || position >= 8" broken "${original}")
reject("${broken}" "postcondition.*ChoiceInput|proof-required.*ChoiceInput")
string(REPLACE "[selected,left,right] = selected == 1 ? right : left;"
               "[selected,left,right] = selected == 1 ? left : right;" broken "${original}")
reject("${broken}" "postcondition.*ChoiceRow|proof-required.*ChoiceRow")
# Two calls use the same contract expression at different sites. Near
# the step limit, 1.45 could replay the second branch at the first call
# and accept a return value outside the declared range.
set(guards "")
foreach(j RANGE 0 6)
  string(APPEND guards "[pads] var p${j} = pads[${j}] == 0 ? 0 : 0;")
endforeach()
string(REPEAT "[] assert 1==1;" 2482 early)
string(REPEAT "[] assert 1==1;" 700 late)
reject("intent Negative(t:-4..4) -> 0..1 { uses []; ensures result == (t<0 ? 1 : 0); }
fn negative implements Negative { return [t] = t<0 ? 1 : 0; }
intent Replay(y:2..4,z:2..4,x:0..3,pads[7]:0..1) -> 0..0 { uses [Negative]; ensures result == 0; }
proc main implements Replay {
    [y,z] if (y<z) { ${guards}${early} [] return 0; }
    [y,z] if (y==z) {
        [negative,x,y,z] if (negative((x*y)%z-1)==1) {
            [negative,x] if (negative(x%3-1)!=1) { [] return 1; }
            ${late}
        }
    }
    [] return 0;
}" "output-range main" --strict)
# A selected input is not a sign. Keep slot, group, and live width in sync.
string(REPLACE "factKind == 1 || factKind == 3"
               "factKind == 1 || factKind == 2" broken "${original}")
reject("${broken}" "proof-required.*AffineFact")
# Each replay must preserve its origin, selected digit and unfinished prefix.
string(REPLACE "[caller,expressionId] = caller * 65536 + expressionId;"
               "[caller,expressionId] = caller * 65535 + expressionId;" broken "${original}")
reject("${broken}" "proof-required ChoiceSite")
string(REPLACE "var selected = progress[0] >= progress[1] ? first : digits[0];"
               "var selected = progress[0] > progress[1] ? first : digits[0];" broken "${original}")
reject("${broken}" "update-value digits")
string(REPLACE "[saved,first] saved[1] = first;"
               "[saved,last] saved[1] = last;" broken "${original}")
reject("${broken}" "update-value saved")
string(REPLACE "progress[2] = selected < last ? pos : progress[2];"
               "progress[2] = selected <= last ? pos : progress[2];" broken "${original}")
reject("${broken}" "update-value progress")
string(REPLACE "progress[1] = incomplete == 1 ? progress[1] : pivot;"
               "progress[1] = incomplete == 1 ? progress[1] : pivot % 32;" broken "${original}")
reject("${broken}" "update-value progress")
string(REPLACE "pivot == 0 ? digitCell[0] : digitCell[0] + 1;"
               "pivot == 0 ? digitCell[0] : digitCell[0] + 0;" broken "${original}")
reject("${broken}" "update-value digitCell")
string(REPLACE "progress[2] = incomplete == 1 ? pivot : 0;"
               "progress[2] = incomplete == 1 ? pivot : pivot;" broken "${original}")
reject("${broken}" "update-value progress")
string(REPLACE "incomplete == 1 ? -1 : pivot > 0 ? 1 : 0;"
               "incomplete == 1 ? -1 : pivot > 1 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required Advance")
string(REPLACE "incomplete == 1 ? -1 : pivot > 0 ? 1 : 0;"
               "incomplete == 1 ? 0 : pivot > 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required Advance")
string(REPLACE "progress[0] = incomplete == 1 ? progress[0] : 0;"
               "progress[0] = incomplete == 1 ? 0 : 0;" broken "${original}")
reject("${broken}" "update-value progress")
string(REPLACE "var incomplete = progress[0] < progress[1] ? 1 : 0;"
               "var incomplete = progress[0] <= progress[1] ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required Advance")
string(REPLACE "[orders] orders[2] = 0;"
               "[orders] orders[2] = 1;" broken "${original}")
reject("${broken}" "update-value orders")
string(REPLACE "[terms] terms[1] = 0;
    [orders] orders[0]"
               "[terms] terms[1] = terms[1];
    [orders] orders[0]" broken "${original}")
reject("${broken}" "update-value terms")
string(REPLACE "[tag,payload] = tag <= 32 ? payload : 2;"
               "[tag,payload] = tag < 32 ? payload : 2;" broken "${original}")
reject("${broken}" "proof-required.*ChoiceCount")
string(REPLACE "(groupId - 1) * 8"
               "(groupId - 1) * 7" broken "${original}")
reject("${broken}" "proof-required.*GroupOffset")
string(REPLACE "[entries,rows] rows[7] = entries[7];"
               "[entries,rows] rows[7] = entries[6];" broken "${original}")
reject("${broken}" "update-value.*rows")
string(REPLACE "[rows,selected] return rows[selected];"
               "[rows,selected] return rows[7-selected];" broken "${original}")
reject("${broken}" "output-range.*groupRow")
# A new graph must not inherit a site number or mislabel the next row.
string(REPLACE "[siteCount] siteCount[0] = 0;" "[siteCount] siteCount[0] = 1;" broken "${original}")
reject("${broken}" "update-value siteCount")
string(REPLACE "record[0] = encodeToken(position,category,key);"
               "record[0] = encodeToken(position,4-category,key);" broken "${original}")
reject("${broken}" "update-value record")
string(REPLACE "[linkCell,id] linkCell[0] = id;" "[linkCell,id] linkCell[0] = id-1;" broken "${original}")
reject("${broken}" "update-value linkCell")
string(REPLACE "return category == 4 ? \"local\" : category == 3 ? \"buffer\" : \"let\";"
               "return category == 4 ? \"let\" : category == 3 ? \"buffer\" : \"local\";" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TraceKind")
# Change the assignment alone so the update contract stays independent.
string(REPLACE "[entry,access,id] entry[0] = access[0] == 0 ? id : entry[0];"
               "[entry,access,id] entry[0] = access[0] != 0 ? id : entry[0];" broken "${original}")
reject("${broken}" "update-value entry")
string(REPLACE "[total,access] total[0] = access[0] == 0 ? total[0] + 1"
               "[total,access] total[0] = access[0] == 0 ? total[0] + 0" broken "${original}")
reject("${broken}" "update-value total")
string(REPLACE "access[0] = combined;" "access[0] = combined == 3 ? 1 : combined;" broken "${original}")
reject("${broken}" "update-value access")
string(REPLACE "[siteCount] siteCount[0] = siteCount[0] + 1;" "[siteCount] siteCount[0] = siteCount[0];" broken "${original}")
reject("${broken}" "update-value siteCount")
string(REPLACE "selector == wildcard || selector == tokenText(record)"
               "selector == wildcard && selector == tokenText(record)" broken "${original}")
reject("${broken}" "proof-required.*TraceMatch")
string(REPLACE "[position] = position + 1;" "[position] = 8 - position;" broken "${original}")
reject("${broken}" "proof-required.*TraceParameter")
string(REPLACE "callee * 64 + (binding - 1);" "callee * 64 + (8 - binding);" broken "${original}")
reject("${broken}" "proof-required.*TraceParameterCell")
string(REPLACE "[slots,position,binding] slots[position] = binding;" "[slots,position,binding] slots[63 - position] = binding;" broken "${original}")
reject("${broken}" "update-index slots")
string(REPLACE [=[if (kind == "updates") { [] return 1; }]=]
               [=[if (kind == "updates") { [] return 2; }]=] broken "${original}")
reject("${broken}" "(proof-required|postcondition) TraceRoot")
string(REPLACE "contractId == 0 || writes[position] == 0 ? 1 : 3;" "contractId == 0 && writes[position] == 0 ? 1 : 3;" broken "${original}")
reject("${broken}" "proof-required.*TraceInputMode")
string(REPLACE "contractId == 0 || writes[position] == 0" "contractId == 0 || writes[7 - position] == 0" broken "${original}")
reject("${broken}" "proof-required.*TraceInputMode")
string(REPLACE "[operands,position] return operands[position];" "[operands,position] return operands[7 - position];" broken "${original}")
reject("${broken}" "output-range traceOperand")
# Excluding even a single i64 endpoint still requires a boundary check.
string(REPLACE "[left] if (left > -9223372036854775808) { [] return 1; }"
               "[left] if (left > -9223372036854775807) { [] return 1; }" broken "${original}")
reject("${broken}" "RangeGuard")
string(REPLACE "[right] return right < 9223372036854775807 ? 1 : 0;"
               "[right] return right < 9223372036854775806 ? 1 : 0;" broken "${original}")
reject("${broken}" "RangeGuard")
# Arithmetic identity requires the exact operation, operands and path.
string(REPLACE "[abs,first,second] return abs(first - second);" "[abs,first,second] return abs(first + second);" broken "${original}")
reject("${broken}" "proof-required.*ProductSpan")
# An inverse must use the correct operation, operand order and extremum.
string(REPLACE "    return [kind] = kind == \"+\" ? 0 : kind == \"-\" ? 1 : kind == \"*\" ? 2"
               "    return [kind] = kind == \"+\" ? 0 : kind == \"-\" ? 1 : kind == \"*\" ? 1" broken "${original}")
reject("${broken}" "proof-required.*InverseMode")
string(REPLACE "if (peerLo != peerHi || peerLo == 0)"
               "if (peerLo > peerHi || peerLo == 0)" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "peerLo > 0 ? (highEnd == 0 ? totalLo : totalHi) : (highEnd == 0 ? totalHi : totalLo);"
               "peerLo > 0 ? (highEnd == 0 ? totalLo : totalHi) : (highEnd == 0 ? totalLo : totalHi);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "return trialPart(endpoint,peerLo,0);"
               "return trialPart(endpoint,peerLo,1);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "[mode] if (mode == 1) {
        [totalLo,totalHi"
               "[mode] if (mode >= 0) {
        [totalLo,totalHi" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "[mode] if (mode == -1) {
        [totalLo,totalHi"
               "[mode] if (mode == 0) {
        [totalLo,totalHi" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
# Restrict the change to the implementation, leaving the predicate intact.
string(FIND "${original}" "fn sumShape implements SumShape" shape_at)
string(SUBSTRING "${original}" 0 ${shape_at} shape_prefix)
string(SUBSTRING "${original}" ${shape_at} -1 shape_tail)
function(reject_shape from to)
  string(REPLACE "${from}" "${to}" altered "${shape_tail}")
  reject("${shape_prefix}${altered}" "proof-required SumShape")
endfunction()
reject_shape("first + mode*mode == 0 ? 3" "first + mode*mode == 0 ? 2")
reject_shape("first + mode*mode == 0 ?" "first + mode == 0 ?")
reject_shape("bl == 0 && bh == 0 ? 2" "bl == 0 && bh >= 0 ? 2")
reject_shape("(mode+1)*rightOpaque > 0" "(mode+1)*rightOpaque > 1")
reject_shape("(1-leftOpaque)*(1-rightOpaque)" "1-leftOpaque*rightOpaque")
string(REPLACE "highEnd == 1 ? peerHi : peerLo,1,1,0);"
               "highEnd == 1 ? peerLo : peerHi,1,1,0);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "highEnd == 1 ? totalLo : totalHi,-1,1,0);"
               "highEnd == 1 ? totalHi : totalLo,-1,1,0);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "highEnd == 1 ? peerLo : peerHi,-1,1,0);"
               "highEnd == 1 ? peerHi : peerLo,-1,1,0);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "sumEnd(unused,highEnd == 1 ? peerHi : peerLo,highEnd == 1 ? totalLo : totalHi,-1,1,0);"
               "sumEnd(unused,highEnd == 1 ? totalLo : totalHi,highEnd == 1 ? peerHi : peerLo,-1,1,0);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "sumEnd(unused,highEnd == 1 ? totalHi : totalLo,highEnd == 1 ? peerLo : peerHi,-1,1,0);"
               "sumEnd(unused,highEnd == 1 ? totalHi : totalLo,highEnd == 1 ? peerLo : peerHi,1,1,0);" broken "${original}")
reject("${broken}" "proof-required.*InverseEnd")
string(REPLACE "[totalLo,totalHi] if (totalHi < totalLo)"
               "[totalLo,totalHi] if (totalHi <= totalLo)" broken "${original}")
reject("${broken}" "proof-required.*ProjectionState")
string(REPLACE "leftHi < leftLo || rightHi < rightLo"
               "leftHi < rightLo || rightHi < leftLo" broken "${original}")
reject("${broken}" "proof-required.*ProjectionState")
string(REPLACE "[firstMove,secondMove] return firstMove == 1 ? 1 : secondMove;"
               "[firstMove,secondMove] return firstMove == 1 ? secondMove : 1;" broken "${original}")
reject("${broken}" "proof-required.*ProjectionState")
string(REPLACE "[prior] return prior;
    }
    [baseCell,candidate,ceiling]"
               "[prior] return 1-prior;
    }
    [baseCell,candidate,ceiling]" broken "${original}")
reject("${broken}" "proof-required.*AlignTrial")
string(REPLACE "[whole,limit] return whole - limit;" "[whole,limit] return whole - limit + 1;" broken "${original}")
reject("${broken}" "proof-required.*QuotientStart")
string(REPLACE "[gap,limit] return gap + limit + 1;" "[gap,limit] return gap + limit;" broken "${original}")
reject("${broken}" "proof-required.*ResidueDistance|output-range residueDistance")
string(REPLACE "[shiftCell] shiftCell[0] = 0;" "[shiftCell] shiftCell[0] = shiftCell[0];" broken "${original}")
reject("${broken}" "update-value shiftCell")
string(REPLACE "baseCell[0] = candidate < ceiling ? candidate : ceiling;"
               "baseCell[0] = candidate < ceiling ? ceiling : candidate;" broken "${original}")
reject("${broken}" "update-value baseCell")
# Check both arithmetic signs, order/term lookup and comparison direction.
string(REPLACE "[additionFits,x,y] if (additionFits(x,y) == 1)"
               "[additionFits,x,y] if (additionFits(x,y) == 0)" broken "${original}")
reject("${broken}" "overflow")
string(REPLACE "[subtractionFits,x,y] if (subtractionFits(x,y) == 1)"
               "[subtractionFits,x,y] if (subtractionFits(x,y) == 0)" broken "${original}")
reject("${broken}" "proof-required SumEnd")
string(REPLACE "side*certified == (x >= 0 ? 1 : -1)" "side*certified == (x >= 0 ? -1 : 1)" broken "${original}")
reject("${broken}" "update-value safe")
string(REPLACE "(x >= 0 ? 1 : -1) ? safe[0] : 0;" "(x >= 0 ? 1 : -1) ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value safe")
string(REPLACE "[x] return x >= 0 ? 9223372036854775807" "[x] return x > 0 ? 9223372036854775807" broken "${original}")
reject("${broken}" "proof-required SumEnd")
string(REPLACE "[values,pos] return values[pos];"
               "[values,pos] return values[pos+1];" broken "${original}")
reject("${broken}" "index-range")
string(REPLACE "[index,firstRows] var first = firstRows[1+index/2];"
               "[index,firstRows] var first = firstRows[index/2];" broken "${original}")
reject("${broken}" "output-range boundRow")
string(REPLACE "[index,first] if (index%2 == 0 || first == 0)"
               "[index,first] if (index%2 == 0 && first == 0)" broken "${original}")
reject("${broken}" "output-range boundRow")
string(REPLACE "[secondRows,index] return secondRows[1+index/2];"
               "[secondRows,index] return secondRows[index/2];" broken "${original}")
reject("${broken}" "output-range boundRow")
string(REPLACE "[k] if (k < 0) { [leftA] return leftA == 1 ? -1 : 0; }"
               "[k] if (k < 0) { [leftA] return leftA == 1 ? 1 : 0; }" broken "${original}")
reject("${broken}" "HasBound")
string(REPLACE "[rightA] return rightA == 1 ? 3 : 0;"
               "[rightA] return rightA == 1 ? 2 : 0;" broken "${original}")
reject("${broken}" "HasBound")
string(REPLACE "[head,k] if (head != 43 || k > 0)"
               "[head,k] if (head != 43 && k > 0)" broken "${original}")
reject("${broken}" "HasBound")
string(REPLACE "[rule,u,v] return rule >= 2 ? u : v;"
               "[rule,u,v] return rule >= 2 ? v : u;" broken "${original}")
reject("${broken}" "OffsetRow")
string(REPLACE "[rule,a,b] return rule < 0 || rule == 3 ? b : a;"
               "[rule,a,b] return rule < 0 || rule == 3 ? a : b;" broken "${original}")
reject("${broken}" "OffsetRow")
string(REPLACE "var hasLow = cmp >= 0 && cmp < 3 ? 1 : 0;"
               "var hasLow = cmp >= 0 && cmp <= 3 ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "var hasHigh = cmp <= 0 ? 1 : 0;"
               "var hasHigh = cmp < 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "hasHigh == 0 ? 9223372036854775807 : cmp == -1 ? -1 : 0;"
               "hasHigh == 0 ? 9223372036854775807 : cmp == -2 ? -1 : 0;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "[index,first] if (index%2 == 0 || first == 0)"
               "[index,first] if (index%2 == 0 || first >= 0)" broken "${original}")
reject("${broken}" "BoundRow")
string(REPLACE "[values,pos] return values[pos];"
               "[values,pos] return values[pos] == 0 ? 1 : values[pos];" broken "${original}")
reject("${broken}" "BoundRow")
# Require independent evidence for every clipped corner and scale operation.
string(REPLACE "ends[0] = min(min(a,b),min(c,d));"
               "ends[0] = min(min(a,b),min(c,d)==c ? d : c);" broken "${original}")
reject("${broken}" "update-value ends")
string(REPLACE "ends[1] = max(max(a,b),max(c,d));"
               "ends[1] = max(max(a,b),max(c,d)==d ? c : d);" broken "${original}")
reject("${broken}" "update-value ends")
string(REPLACE "var lowerKnown = covered < 0 && bound >= 0 ? 1 : 0;"
               "var lowerKnown = covered <= 0 && bound >= 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "var upperKnown = covered > 0 && bound >= 0 ? 1 : 0;"
               "var upperKnown = covered > 0 && bound >= -1 ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "lowerKnown == 1 ? -bound : -9223372036854775808;"
               "lowerKnown == 1 ? bound : -9223372036854775808;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "upperKnown == 1 ? bound : 9223372036854775807;"
               "upperKnown == 1 ? -bound : 9223372036854775807;" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "limits[0] = min(lowX,0);"
               "limits[0] = min(lowX,1);" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "limits[1] = max(highX,0);"
               "limits[1] = max(highX,-1);" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "[cmp,sense] return cmp*sense;"
               "[cmp,sense] return -cmp*sense;" broken "${original}")
reject("${broken}" "GuardDirection")
string(REPLACE "[remainderBound,dHi] return remainderBound(dHi);"
               "[remainderBound,dLo] return remainderBound(dLo);" broken "${original}")
reject("${broken}" "ProductRadius")
string(REPLACE "[remainderBound,dLo] return remainderBound(dLo);"
               "[remainderBound,dHi] return remainderBound(dHi);" broken "${original}")
reject("${broken}" "ProductRadius")
string(REPLACE "[way] if (way >= 0 && way != 3)"
               "[way] if (way >= 0 && way != 2)" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "endpoints[0] = remainderEdge(minimum,limit,0);"
               "endpoints[0] = remainderEdge(minimum,limit,1);" broken "${original}")
reject("${broken}" "update-value endpoints")
string(REPLACE "[endpoints,wholeEdge,maximum,limit] endpoints[1] = wholeEdge(maximum,limit,1);"
               "[endpoints,remainderEdge,maximum,limit] endpoints[1] = remainderEdge(maximum,limit,1);" broken "${original}")
reject("${broken}" "update-value endpoints")
string(REPLACE "return outerAdd == 1 || reversed == 1 ? 0 : 3;"
               "return outerAdd == 1 || reversed == 1 ? 0 : 2;" broken "${original}")
reject("${broken}" "proof-required ReversePlan")
string(REPLACE "return outerAdd == 0 ? reversed : 2;"
               "return outerAdd == 0 ? reversed : 1;" broken "${original}")
reject("${broken}" "proof-required ReversePlan")
string(REPLACE "way != 1 ? wholeEdge(n,radius,0)"
               "way != 2 ? wholeEdge(n,radius,0)" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "way != -1 ? wholeEdge(n,radius,1)"
               "way != -2 ? wholeEdge(n,radius,1)" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "n < 9223372036854775807 ? n+1 : n;"
               "n <= 9223372036854775807 ? n+1 : n;" broken "${original}")
reject("${broken}" "overflow")
string(REPLACE "n > -9223372036854775808 ? n-1 : n;"
               "n >= -9223372036854775808 ? n-1 : n;" broken "${original}")
reject("${broken}" "overflow")
string(REPLACE "var certified = limits[3];"
               "var certified = limits[4];" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "var certified = limits[4];"
               "var certified = limits[3];" broken "${original}")
reject("${broken}" "update-value limits")
string(REPLACE "[upperGuard,safe] safe[0] = upperGuard == 0 ? 0 : safe[0];"
               "[upperGuard,safe] safe[0] = upperGuard == 0 ? 0 : 1;" broken "${original}")
reject("${broken}" "update-value safe")
string(REPLACE "[lowerGuard,safe] safe[0] = lowerGuard == 0 ? 0 : safe[0];"
               "[lowerGuard,safe] safe[0] = lowerGuard == 1 ? 0 : safe[0];" broken "${original}")
reject("${broken}" "update-value safe")
string(REPLACE "[productFits,x,y] if (productFits(x,y) == 1)"
               "[productFits,x,y] if (productFits(x,y) == 0)" broken "${original}")
reject("${broken}" "overflow")
string(REPLACE "[dest,value,scale] dest[0] = value*scale;"
               "[dest,value,scale] dest[0] = value*scale+1;" broken "${original}")
reject("${broken}" "update-value dest")
string(REPLACE "[value,lowLimit,highLimit] if (value < lowLimit || value > highLimit)"
               "[value,lowLimit,highLimit] if (value <= lowLimit || value > highLimit)" broken "${original}")
reject("${broken}" "ScaleCoordinate|update-value dest")
string(REPLACE "[m] if (m >= 6074001000)" "[m] if (m >= 6074000999)" broken "${original}")
reject("${broken}" "proof-required.*ProductPeak")
string(REPLACE "[m] return ((m + 1) / 2) * (m / 2);" "[m] return (m / 2) * (m / 2);" broken "${original}")
reject("${broken}" "proof-required.*ProductPeak")
string(REPLACE "[total,side] total[2] = side == 0 ? 1 : total[2];"
               "[total,side] total[2] = side != 0 ? 1 : total[2];" broken "${original}")
reject("${broken}" "update-value total")
string(REPLACE "[lowB,highB] if (highB == 2 && lowB == 2)"
               "[lowB,highB] if (highB == 2 || lowB == 2)" broken "${original}")
reject("${broken}" "proof-required.*DoubleOperand")
string(REPLACE "crossed == 1 && exchangeable(head) == 1"
               "crossed == 1 && exchangeable(head) == 0" broken "${original}")
reject("${broken}" "update-value ids")
string(REPLACE "[secondRows,b] secondRows[0] = b;"
               "[secondRows,a] secondRows[0] = a;" broken "${original}")
reject("${broken}" "update-value secondRows")
string(REPLACE "[used,equality] = equality == 0 || used >= 65536"
               "[used,equality] = equality == 0 || used > 65536" broken "${original}")
reject("${broken}" "proof-required.*ProbeLimit")
string(REPLACE "[used,equality] = equality == 0 || used >= 65536"
               "[used,equality] = equality == 1 || used >= 65536" broken "${original}")
reject("${broken}" "postcondition.*ProbeLimit")
string(REPLACE [=[[remaining] var slotId: 0..31 = (remaining-1)/4;]=]
               [=[[remaining] var slotId: 0..31 = (remaining-1)/8;]=] broken "${original}")
reject("${broken}" "output-range pairTarget")
string(REPLACE [=[[remaining] if (remaining%4 == 0 || remaining%4 == 1)]=]
               [=[[remaining] if (remaining%4 == 0 || remaining%4 == 2)]=] broken "${original}")
reject("${broken}" "proof-required PairTarget")
string(REPLACE [=[[remaining,matched] return remaining-2+matched;]=]
               [=[[remaining,matched] return remaining-1-matched;]=] broken "${original}")
reject("${broken}" "proof-required NextPairProbe")
string(REPLACE [=[[remaining,matched] return matched == 1 ? -1 : remaining-1;]=]
               [=[[remaining,matched] return matched == 1 ? 0 : remaining-1;]=] broken "${original}")
reject("${broken}" "proof-required NextPairProbe")
string(REPLACE [=[[used] var full: 0..1 = used[0] >= 65536 ? 1 : 0;]=]
               [=[[used] var full: 0..1 = used[0] > 65536 ? 1 : 0;]=] broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE [=[[used,full] used[0] = full == 1 ? used[0] : used[0]+1;]=]
               [=[[used,full] used[0] = full == 1 ? used[0] : used[0];]=] broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE [=[[full] if (full == 1) { [] return -9223372036854775808; }]=]
               [=[[full] if (full == 1) { [] return 0; }]=] broken "${original}")
reject("${broken}" "proof-required AdvanceShift")
string(REPLACE [=[[shiftTotal,prior,amount,subtract] return shiftTotal(prior,amount,subtract);]=]
               [=[[shiftTotal,prior,amount,subtract] return shiftTotal(prior,amount,1-subtract);]=] broken "${original}")
reject("${broken}" "proof-required AdvanceShift")
string(REPLACE [=[[used,work,premises] used[0] = used[0] + work + 1 + premises;]=]
               [=[[used,work,premises] used[0] = used[0] + work + 0 + premises;]=] broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "[nodes,amount,right] nodes[amount] = right;" "[nodes,amount,left] nodes[amount] = left;" broken "${original}")
reject("${broken}" "update-value nodes")
string(REPLACE "[amount] return amount + 1;" "[amount] return amount + 2;" broken "${original}")
reject("${broken}" "output-range expandChoice")
string(REPLACE "var anchor = position == 0 ? left : prior;" "var anchor = position <= 1 ? left : prior;" broken "${original}")
reject("${broken}" "update-value peer")
string(REPLACE "anchor == right ? left : 0;" "anchor == right ? left : right;" broken "${original}")
reject("${broken}" "update-value peer")
string(REPLACE "[anchor,other] return other == 0 ? 0 : anchor;" "[anchor,other] return other == 0 ? anchor : 0;" broken "${original}")
reject("${broken}" "proof-required ChoicePeer")
# The chosen column must cover exactly the live prefix, even on ties.
string(REPLACE "[first,second,winner] winner[0] = first >= second ? first : second;"
               "[first,second,winner] winner[0] = first >= second ? second : first;" broken "${original}")
reject("${broken}" "update-value winner")
string(REPLACE "second > first && i < amount ? peers[i] : entries[i];"
               "second >= first && i < amount ? peers[i] : entries[i];" broken "${original}")
reject("${broken}" "update-value entries")
string(REPLACE "second > first && i < amount ? peers[i] : entries[i];"
               "second > first && i <= amount ? peers[i] : entries[i];" broken "${original}")
reject("${broken}" "update-value entries")
string(REPLACE "second > first && i < amount ? peers[i] : entries[i];"
               "second > first && i+1 < amount ? peers[i] : entries[i];" broken "${original}")
reject("${broken}" "update-value entries")
string(REPLACE "second > first && i < amount ? peers[i] : entries[i];"
               "second > first && i < amount ? peers[7-i] : entries[i];" broken "${original}")
reject("${broken}" "update-value entries")
string(REPLACE "[amount] return amount;\n}\n\n// Both alternatives name"
               "[amount] return amount == 8 ? 7 : amount;\n}\n\n// Both alternatives name" broken "${original}")
reject("${broken}" "proof-required SelectPeers")
string(REPLACE "accepted == 1 ? meter[0] + cost : meter[0];"
               "accepted == 1 ? meter[0] + cost : 0;" broken "${original}")
reject("${broken}" "update-value meter")
string(REPLACE "[used,work,premises] used[0] = used[0] + work + 1 + premises;"
               "[used,work,premises] used[0] = used[0] + work + 0 + premises;" broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "[modulo,firstRow] return modulo == 0 ? firstRow : -1;"
               "[modulo,firstRow] return modulo == 1 ? firstRow : -1;" broken "${original}")
reject("${broken}" "proof-required.*DoubleDivision")
# A clean sentinel terminates both kinds of lookup. A hit must retain
# its own row, and a miss must advance by exactly one row.
string(REPLACE "[cursorCell,stop] cursorCell[0] = stop;"
               "[cursorCell,stop] cursorCell[0] = stop-1;" broken "${original}")
reject("${broken}" "update-value cursorCell")
string(REPLACE "return -65536; }\n    [declared] if (declared == 0) { [] return 0; }"
               "return -65536; }\n    [declared] if (declared == 0) { [] return 1; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "if (first <= position - 8) { [] return -65535; }"
               "if (first <= position - 7) { [] return -65535; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "if (first <= position - 8) { [] return -65535; }"
               "if (first <= position - 8) { [] return -65534; }" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "return [probe,first] = probe != -65535 ? 0 : first;"
               "return [probe,first] = probe == -65536 ? 0 : first;" broken "${original}")
reject("${broken}" "(output-range edgeStart|proof-required EdgeStart|postcondition EdgeStart)")
string(REPLACE "binding != 0 ? position + 1 : -position"
               "binding == 0 ? position + 1 : -position" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "declared != requested ? position + 1 : -position"
               "declared != requested ? position : -position" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "[requested,declared] if (declared != requested) {\n        [binding] binding[0] = binding[0];"
               "[requested,declared] if (declared != requested) {\n        [binding,requested] binding[0] = requested == 0 ? 1 : binding[0];" broken "${original}")
reject("${broken}" "update-value binding")
string(REPLACE "[requested] return requested == 0 ? -2 : -3;"
               "[requested] return requested == 0 ? 0 : -3;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RecordDependency")
string(REPLACE "return reference == -1 || binding[0] == reference ? position : -1;"
               "return reference == -1 || binding[0] == reference || reference == 1 ? position : -1;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RecordDependency")
# Keep both positions independent and the list's exclusive upper bound intact.
string(REPLACE "owner == 0 ? ownerPos * 65536 + position"
               "owner == 1 ? ownerPos * 65536 + position" broken "${original}")
reject("${broken}" "update-value positions")
string(REPLACE "var duplicate = previous >= first"
               "var duplicate = previous > first" broken "${original}")
reject("${broken}" "update-value entry")
string(REPLACE "duplicate == 0 && position < 65535"
               "duplicate == 0 && position < 65534" broken "${original}")
reject("${broken}" "update-value entry")
string(REPLACE "position < first || position >= active[owner+2]"
               "position < first || position > active[owner+2]" broken "${original}")
reject("${broken}" "output-range indexedEdge")
string(REPLACE "[owner,packed] var position: 0..65535 = owner == 1"
               "[owner,packed] var position: 0..65535 = owner == 0" broken "${original}")
reject("${broken}" "proof-required IndexedEdge")
string(REPLACE "[active,owner,probe,stop] active[owner+2] = probe == -65535 ? stop : active[owner+2];"
               "[active,owner,probe,stop] active[3-owner] = probe == -65535 ? stop : active[owner+2];" broken "${original}")
reject("${broken}" "update-index active")
string(REPLACE "[requested,cached,first] if (requested != 0 && cached == first)"
               "[requested,cached,first] if (requested == 0 && cached == first)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) ScanEdge")
string(REPLACE "[binding,reference] binding[0] = reference > 0 && binding[0] == 0 ? reference : binding[0];"
               "[binding,reference] binding[0] = reference == -1 ? 1 : reference > 0 && binding[0] == 0 ? reference : binding[0];" broken "${original}")
reject("${broken}" "update-value binding")
string(REPLACE "[reference] return reference > 0 ? -1 : 0;"
               "[reference] return reference >= -1 ? -1 : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RecordDependency")
string(REPLACE "if (first == 0 || position < first || declared == 0)"
               "if (first == 0 || position < first-1 || declared == 0)" broken "${original}")
reject("${broken}" "(proof-required|postcondition) RecordDependency")
string(REPLACE "[active,owner,probe,first] active[owner] = probe == -65535 ? first : active[owner];"
               "[active,owner,probe,first] active[owner] = probe == -65536 ? first : active[owner];" broken "${original}")
reject("${broken}" "update-value active")
string(REPLACE "[probe] return -probe;"
               "[probe] return 0-probe-1;" broken "${original}")
reject("${broken}" "(output-range indexedEdge|overflow|proof-required IndexedEdge|postcondition IndexedEdge)")
string(REPLACE "return [status] = status == -3 ? \"internal-edge\" :"
               "return [status] = status == -2 ? \"internal-edge\" :" broken "${original}")
reject("${broken}" "(proof-required|postcondition) EdgeFault")
string(REPLACE "ownerSpec > 0 ? bound : named" "ownerSpec > 0 ? named : bound" broken "${original}")
reject("${broken}" "proof-required CalledFunction")
# A repeated callee must preserve the free slot and the queue length.
string(REPLACE "prior == 1 ? 0 : callee" "prior == 1 ? callee : 0" broken "${original}")
reject("${broken}" "update-value queueSlot")
string(REPLACE "prior == 1 ? tail : tail + 1" "prior == 1 ? tail : 1" broken "${original}")
reject("${broken}" "proof-required.*PushEffect")
string(REPLACE "[seenCell] seenCell[0] = 1;" "[seenCell] seenCell[0] = 0;" broken "${original}")
reject("${broken}" "update-value seenCell")
# The closure, last contracted definition and opt-out are independent.
set(selection "definition <= contractsEnd && optedOut == 0 ? 0 : selected")
foreach(wrong "definition < contractsEnd && optedOut == 0 ? 0 : selected"
              "definition <= contractsEnd && optedOut == 0 ? 0 : 1-selected"
              "definition <= contractsEnd && optedOut == 1 ? 0 : selected")
  string(REPLACE "${selection}" "${wrong}" broken "${original}")
  reject("${broken}" "proof-required.*IsExempt")
endforeach()
# Elimination cannot round a fraction or use an overflowing intermediate.
string(REPLACE "productFits(a,b) == 1 ? a*b"
               "productFits(a,b) == 0 ? a*b" broken "${original}")
reject("${broken}" "overflow i64 multiplication")
string(REPLACE "subtractionFits(a,b) == 0 ? -9223372036854775808"
               "subtractionFits(a,b) == 1 ? -9223372036854775808" broken "${original}")
reject("${broken}" "proof-required.*WitnessDifference")
string(REPLACE "divisor == 0 || numerator % divisor != 0) {"
               "divisor == 0 || numerator % divisor == 0) {" broken "${original}")
reject("${broken}" "proof-required.*WitnessOffset")
string(REPLACE "candidate > 18014398509481984) { [] return -1;"
               "candidate > 18014398509481983) { [] return -1;" broken "${original}")
reject("${broken}" "proof-required.*WitnessOffset")
string(REPLACE "[offset,chosen] offset[0] = chosen;"
               "[offset,chosen] offset[0] = chosen+1;" broken "${original}")
reject("${broken}" "update-value offset")
# Equation proofs require current exact facts and a complete support check.
string(REPLACE "side == 0 ? affineFact(factType) : 0"
               "side != 0 ? affineFact(factType) : 0" broken "${original}")
reject("${broken}" "postcondition.*EquationFact")
string(REPLACE "[axis,active] if (axis >= active)"
               "[axis,active] if (axis > active)" broken "${original}")
reject("${broken}" "proof-required.*EquationColumn")
string(REPLACE "[cells,right] cells[2] = right;" "[cells,left] cells[2] = left;" broken "${original}")
reject("${broken}" "update-value cells")
string(REPLACE "[rowId,last,ambiguous,owner,base,c,pivot] return owner != rowId"
               "[rowId,last,ambiguous,owner,base,c,pivot] return owner == rowId" broken "${original}")
reject("${broken}" "(proof-required|postcondition).*BasisWidth")
string(REPLACE "[span,width] if (span % width != 0)"
               "[span,width] if (span % width == 0)" broken "${original}")
reject("${broken}" "proof-required.*ExactSlope")
string(REPLACE "[base,offset] var value = base+offset;"
               "[base,offset] var value = base-offset;" broken "${original}")
reject("${broken}" "proof-required.*ForcedInput")
string(REPLACE "return equalValue(idA,idB,loA,hiA,loB,hiB) == 1 ? 1 : -1;"
               "return equalValue(idA,idB,loA,hiA,loB,hiB) == 0 ? 1 : -1;" broken "${original}")
reject("${broken}" "proof-required RootMatch")
string(REPLACE "return equalValue(idA,idB,loA,hiA,loB,hiB) == 1 ? 1 : -1;"
               "return equalValue(idA,idB,loA,hiA,loB,hiB) == 1 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required RootMatch")
string(REPLACE "[hiA,loB,hiB,loA] if (hiA < loB || hiB < loA) { [] return 0; }"
               "[hiA,loB,hiB,loA] if (hiA <= loB || hiB < loA) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required RootMatch")
string(REPLACE "(amount >= 8 ? rows[7]-rowId : 1) == 0 ? 1 : 0;"
               "(amount >= 9 ? rows[7]-rowId : 1) == 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required.*ContainsRow")
string(REPLACE "(amount >= 8 ? rows[7]-rowId : 1) == 0 ? 1 : 0;"
               "(amount >= 8 ? rows[7]-rowId : 0) == 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required.*ContainsRow")
string(REPLACE "(amount >= 7 ? rows[6]-rowId : 1) * (amount >= 8 ? rows[7]-rowId : 1) == 0 ? 1 : 0;"
               "(amount >= 6 ? rows[6]-rowId : 1) * (amount >= 8 ? rows[7]-rowId : 1) == 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required.*ContainsRow")
string(REPLACE "return prior * against < 0 ? 1 : 0;"
               "return prior * against > 0 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required.*OpposingBound")
string(REPLACE "if (prior == 3 || against == 3) { [] return 0; }"
               "if (prior == 3 && against == 3) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required.*OpposingBound")
string(REPLACE "[boundSlots,position,side] boundSlots[position] = side;"
               "[boundSlots,position,side] boundSlots[7-position] = side;" broken "${original}")
reject("${broken}" "update-index.*boundSlots")
string(REPLACE "[ids,i] ids[i] = 0;"
               "[ids,i] ids[i] = 1;" broken "${original}")
reject("${broken}" "update-value ids")
string(REPLACE "[sides,i] sides[i] = 0;"
               "[sides,i] sides[i] = 1;" broken "${original}")
reject("${broken}" "update-value sides")
string(REPLACE "[ids,sides,i] ids[i] = sides[ids[i]];"
               "[ids,sides,i] ids[i] = sides[i];" broken "${original}")
reject("${broken}" "update-value ids")
string(REPLACE "[ids,sides,i] ids[i] = sides[ids[i]];"
               "[ids,sides,i] ids[i] = sides[ids[7-i]];" broken "${original}")
reject("${broken}" "update-value ids")
string(REPLACE "(amount >= 8 ? (sides[7]-first)*(sides[7]-first) : 0)"
               "(amount >= 8 ? (sides[6]-first)*(sides[6]-first) : 0)" broken "${original}")
reject("${broken}" "proof-required.*CommonExtreme")
string(REPLACE "(amount >= 8 ? (sides[7]-first)*(sides[7]-first) : 0)"
               "(amount >= 7 ? (sides[7]-first)*(sides[7]-first) : 0)" broken "${original}")
reject("${broken}" "proof-required.*CommonExtreme")
# Validate the temporary end cursor and the slice window independently.
string(REPLACE "peakWords <= 64"
               "peakWords < 64" broken "${original}")
reject("${broken}" "proof-required.*TempUse")
string(REPLACE "allocated <= position"
               "allocated < position" broken "${original}")
reject("${broken}" "proof-required.*TempSlot")
# Evaluating a skipped operand would change the observable effects.
string(REPLACE "kind == \"&&\" || kind == \"||\"" "kind == \"&&\" || kind == \"&&\"" broken "${original}")
reject("${broken}" "proof-required SaveOperands")
string(REPLACE "if (kind == \"call\") { [] return 1;" "if (kind == \"call\") { [] return 0;" broken "${original}")
reject("${broken}" "proof-required SaveOperands")
# Fast paths are still proved against the decimal spelling of each slot.
string(REPLACE "index == 0 ? \"t[0]\" : \"t[1]\"" "index == 0 ? \"t[1]\" : \"t[0]\"" broken "${original}")
reject("${broken}" "proof-required Tmp")
# A leading zero changes a C subscript to octal. Preserve the decimal
# width and the inclusive comparison for adjacent half-open slices.
string(REPLACE "index/10 == 0 ? \"\"" "index/10 == 1 ? \"\"" broken "${original}")
reject("${broken}" "proof-required Tmp")
string(REPLACE [=[[digits,width] return (width < 100 ? "" : width >= 1000]=]
               [=[[digits,width] return (width < 100 ? "" : width > 1000]=] broken "${original}")
reject("${broken}" "slice-range digits")
string(REPLACE [=[[digits,width] return (width < 100 ? "" : width >= 1000]=]
               [=[[digits,width] return (width <= 100 ? "" : width >= 1000]=] broken "${original}")
reject("${broken}" "proof-required WidthText")
string(REPLACE [=[[digits,width] return (width < 100 ? "" : width >= 1000 ? "10"]=]
               [=[[digits,width] return (width < 100 ? "" : width >= 1000 ? "11"]=] broken "${original}")
reject("${broken}" "proof-required WidthText")
string(REPLACE "[mode] return mode == 0 ? \"[1]\" : \",[1]\";"
               "[mode] return mode == 0 ? \"[1]\" : \"[1]\";" broken "${original}")
reject("${broken}" "proof-required ShowView")
string(REPLACE [=[return asText == 1 ? "_t" : "_" + widthText]=]
               [=[return asText == 1 ? "_0" : "_" + widthText]=] broken "${original}")
reject("${broken}" "proof-required LayoutKey")
string(REPLACE [=[(writes == 0 ? "" : "!");]=]
               [=[(writes <= 1 ? "" : "!");]=] broken "${original}")
reject("${broken}" "proof-required LayoutKey")
string(REPLACE [=[return tags + (",[" + widthText]=]
               [=[return tags + ("[" + widthText]=] broken "${original}")
reject("${broken}" "proof-required LayoutKey")
string(REPLACE "[width] if (width == 0) { [tags] return tags; }"
               "[width] if (width == 0) { [] return \"\"; }" broken "${original}")
reject("${broken}" "proof-required LayoutKey")
string(REPLACE "+ decimal + showUnit(unit,mode) + \"]\";"
               "+ decimal + showUnit(unit,0) + \"]\";" broken "${original}")
reject("${broken}" "proof-required ShowView")
string(REPLACE "[width] if (width == 0) { [] return \"\"; }"
               "[width] if (width == 0) { [] return \"[]\"; }" broken "${original}")
reject("${broken}" "proof-required ShowView")
string(REPLACE "widthText(digits,width) + \"<=\" + tmp" "widthText(digits,width) + \"<\" + tmp" broken "${original}")
reject("${broken}" "proof-required EmitBefore")
string(REPLACE [=[widthText(digits,width) + "+1"]=] [=[widthText(digits,width) + "+2"]=] broken "${original}")
reject("${broken}" "proof-required SliceBoundText")
string(REPLACE [=[return "cl_index(";]=] [=[return "(";]=] broken "${original}")
reject("${broken}" "proof-required RawOperation")
string(REPLACE [=[mathOp(kind);]=] [=[mathOp(kind == "+" ? "-" : kind);]=] broken "${original}")
reject("${broken}" "proof-required RawOperation")
string(REPLACE [=[if (kind == "neg") { [] return 2; }]=]
               [=[if (kind == "neg") { [] return 1; }]=] broken "${original}")
reject("${broken}" "proof-required MathOp")
string(REPLACE "out[0] = a - b;" "out[0] = b - a;" broken "${original}")
reject("${broken}" "overflow i64 addition or subtraction")
string(REPLACE "out[0] = code == 4 ? a / b : a % b;" "out[0] = code == 4 ? a % b : a / b;" broken "${original}")
reject("${broken}" "update-value out")
string(REPLACE "[out] out[0] = out[0]; [] return 0;" "[out] out[0] = 0; [] return 0;" broken "${original}")
reject("${broken}" "update-value out")
string(REPLACE "[a,b,isWide] if (b == 0 || (a == -9223372036854775808 || isWide == 0"
               "[a,b,isWide] if (b == 0 || (a == -9223372036854775808 || isWide == 1" broken "${original}")
reject("${broken}" "update-value out")
string(REPLACE [=[return code == 4 ? "invalid division" : "invalid remainder";]=]
               [=[return code == 4 ? "invalid remainder" : "invalid division";]=] broken "${original}")
reject("${broken}" "proof-required ArithmeticError")
string(REPLACE "window != expected"
               "window < expected" broken "${original}")
reject("${broken}" "proof-required.*ViewStarts")
# An unmatched import cannot publish a hit. Reused proofs pay their full cost.
string(REPLACE "matched == 0 || binding == 0"
               "matched == 0 && binding == 0" broken "${original}")
reject("${broken}" "proof-required.*NextImport")
string(REPLACE "accepted == 1 ? hits[0] + 1 : hits[0]"
               "accepted == 1 ? hits[0] : hits[0]" broken "${original}")
reject("${broken}" "update-value.*hits")
string(REPLACE "eligible == 1 && accepted == 0 ? 0 : own"
               "eligible == 0 && accepted == 0 ? 0 : own" broken "${original}")
reject("${broken}" "update-value.*published")
# Keep the dependencies while changing the row, sign or last column checked.
string(REPLACE "[q] return q*q;" "[q] return q-q;" broken "${original}")
reject("${broken}" "proof-required CoefficientExcess")
# Change one axis, order, signed bound or candidate at a time.
string(REPLACE "width != 0 && countCell[0] < 16 ? 1 : 0"
  "width != 0 && countCell[0] < 15 ? 1 : 0" broken "${original}")
reject("${broken}" "update-value countCell")
string(REPLACE "fresh == 1 ? width : 0;"
  "fresh == 1 ? 0 : width;" broken "${original}")
reject("${broken}" "update-value coefficient")
string(REPLACE "predicate == 6 ? 2 : predicate == 3 ? -2 : 0;"
  "predicate == 6 ? -2 : predicate == 3 ? 2 : 0;" broken "${original}")
reject("${broken}" "proof-required EntryOrder")
string(REPLACE "if (linear == 1 || collectingGuard == 0)"
  "if (linear == 1 && collectingGuard == 0)" broken "${original}")
reject("${broken}" "proof-required EntryOrder")
string(REPLACE "return\n        dLo > 0 && mLo >= 0 && (mHi <= dLo || side <= 0)"
               "return\n        dLo > 0 && mLo >= 0 && (mHi <= dLo || side <= 1)" broken "${original}")
reject("${broken}" "proof-required PartialProduct")
string(REPLACE "mLo >= dHi || side >= 0 && side <= 2)\n        ? source"
               "mLo >= dHi || side >= 0 && side <= 3)\n        ? source" broken "${original}")
reject("${broken}" "proof-required PartialProduct")
string(REPLACE "remainderBound(dLo < 0 ? dLo : dHi);"
  "remainderBound(dLo < 0 ? dHi : dLo);" broken "${original}")
reject("${broken}" "proof-required RemainderRange")
string(REPLACE "return [mode,xl,xh,yl,yh] = mode == 1 ? xl % yl :"
               "return [mode,xl,xh,yl,yh] = mode == 1 ? xl / yl :" broken "${original}")
reject("${broken}" "proof-required DivisionEnd")
string(REPLACE "xl / (xl > 0 ? yl : yh);" "xl / (xl > 0 ? yh : yl);" broken "${original}")
reject("${broken}" "proof-required DivisionEnd")
string(REPLACE "xl > -9223372036854775808 || yh != -1"
               "xl >= -9223372036854775808 || yh != -1" broken "${original}")
reject("${broken}" "overflow division")
string(REPLACE "[minCell,width,left,start] minCell[0] = width == 0 ? 0 : left - start;"
  "[minCell,width,left,start] minCell[0] = width == 0 ? 1 : left - start;" broken "${original}")
reject("${broken}" "update-value minCell")
string(REPLACE "[width] return width == 0 ? 1 : width;"
  "[width] return width == 0 ? 2 : width;" broken "${original}")
reject("${broken}" "proof-required TrialAxis")
string(REPLACE "var point = distance - gap/slope - minimum;"
  "var point = distance + gap/slope - minimum;" broken "${original}")
reject("${broken}" "proof-required ExcludeOffset")
string(REPLACE "point >= 0 && point <= 120 ? point : -1;"
  "point >= 0 && point < 120 ? point : -1;" broken "${original}")
reject("${broken}" "proof-required ExcludeOffset")
string(REPLACE "return [base,span,width,distance] = base +\n        span[0] / width[0] * distance[0]"
  "return [base,span,width,distance] = base +\n        span[0] / width[1] * distance[0]" broken "${original}")
reject("${broken}" "overflow i64 multiplication")
string(REPLACE "span[15] / width[15] * distance[15];\n}\n\n// Only exact equality"
  "span[14] / width[15] * distance[15];\n}\n\n// Only exact equality" broken "${original}")
reject("${broken}" "proof-required EntryValue")
string(REPLACE [=[-side - value / slope;]=] [=[side - value / slope;]=] broken "${original}")
reject("${broken}" "proof-required TrialMove")
string(REPLACE [=[return side - value / slope;]=] [=[return side + value / slope;]=] broken "${original}")
reject("${broken}" "proof-required TrialMove")
string(REPLACE [=[rest + slope * moved;]=] [=[rest - slope * moved;]=] broken "${original}")
reject("${broken}" "proof-required TrialResidual")
string(REPLACE [=[value - slope * prior;]=] [=[value + slope * prior;]=] broken "${original}")
reject("${broken}" "output-range trialResidual")
string(REPLACE "residualTerm(v[axis],a[axis],b[axis],ka,kb)"
               "residualTerm(v[axis],a[axis],b[axis],-ka,kb)" broken "${original}")
reject("${broken}" "update-value.*dst")
string(REPLACE "abs(base) > cap"
               "abs(base) >= cap" broken "${original}")
reject("${broken}" "proof-required.*ScaleLimit")
string(REPLACE "[relation,predicate,side] return relation(predicate,side) == 0 ? 1 : 0;"
               "[relation,predicate,side] return relation(predicate,side) == 1 ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required.*GuardExcludesZero")
# Only non-singleton inputs may claim a new independent coordinate.
string(REPLACE "var endValue = mode == 2 ? a : b"
               "var endValue = mode == 1 ? a : b" broken "${original}")
reject("${broken}" "update-value.*upperCell")
string(REPLACE "return mode == 1 && small == 1 ? b-a : 0;"
               "return mode == 1 && small == 1 ? a-b : 0;" broken "${original}")
reject("${broken}" "output-range.*initInterval")
string(REPLACE "return mode == 1 && small == 1 ? b-a : 0;"
               "return mode != 2 && small == 1 && a < b ? b-a : 0;" broken "${original}")
reject("${broken}" "proof-required.*InitInterval")
string(REPLACE "width == 0 ? flags[0] : 1 - fresh"
               "width == 0 ? 0 : 1 - fresh" broken "${original}")
reject("${broken}" "update-value.*flags")
string(REPLACE "[originCell,a] originCell[0] = a;"
               "[originCell,endValue] originCell[0] = endValue;" broken "${original}")
reject("${broken}" "update-value.*originCell")
string(REPLACE "a != endValue || small == 0"
               "a != endValue && small == 0" broken "${original}")
reject("${broken}" "update-value.*flags")
string(REPLACE "[ids,rowId] ids[0] = rowId;"
               "[ids,rowId] ids[0] = rowId-1;" broken "${original}")
reject("${broken}" "update-value.*ids")
string(REPLACE "return resetForm(rootCell,opCell,leftCell,rightCell,rowId);"
               "return resetForm(rootCell,opCell,leftCell,rightCell,33+rowId%10);" broken "${original}")
reject("${broken}" "update-value.*rootCell")
# A rejected entry may be skipped only when it ends the entire guard.
string(REPLACE "return -demand;"
               "return demand;" broken "${original}")
reject("${broken}" "proof-required.*DemandLeft")
string(REPLACE "kind == 2 && demand > 0 || kind == 3 && demand < 0"
               "kind == 2 && demand < 0 || kind == 3 && demand < 0" broken "${original}")
reject("${broken}" "proof-required.*DemandLeft")
string(REPLACE "kind == 2 && demand > 0 || kind == 3 && demand < 0"
               "kind == 2 && demand > 0 || kind == 3 && demand > 0" broken "${original}")
reject("${broken}" "proof-required.*DemandLeft")
string(REPLACE "[atEdge,truth] if (atEdge == truth)"
               "[atEdge,truth] if (atEdge != truth)" broken "${original}")
reject("${broken}" "proof-required.*DemandEnd")
string(REPLACE "atZero == truth && (nearSign <"
               "atZero != truth && (nearSign <" broken "${original}")
reject("${broken}" "proof-required.*DemandEnd")
string(REPLACE "nearSign < 0 && other > 0 || nearSign > 0 && other < 0"
               "nearSign < 0 && other >= 0 || nearSign > 0 && other < 0" broken "${original}")
reject("${broken}" "proof-required.*DemandEnd")
string(REPLACE "atOther == truth ? other : nearSign;"
               "atOther == truth ? nearSign : other;" broken "${original}")
reject("${broken}" "proof-required.*DemandEnd")
# Keep the operand order and the unknown branch when pruning a guard.
string(REPLACE "direct == 0 || position >= total"
               "direct == 1 || position >= total" broken "${original}")
reject("${broken}" "proof-required.*GuardInput")
string(REPLACE "direct == 0 || position >= total"
               "direct == 0 || position > total" broken "${original}")
reject("${broken}" "index-range.*lowInput")
string(REPLACE "if (width == 1) { [head,tail] return head == 33"
               "if (width == 2) { [head,tail] return head == 33" broken "${original}")
reject("${broken}" "proof-required.*GuardKind")
string(REPLACE "[head,tail] return head == 38 && tail == 38 ? 2"
               "[head,tail] return head == 38 && tail == 38 ? 3" broken "${original}")
reject("${broken}" "proof-required.*GuardKind")
string(REPLACE "kind == 4 && test <= 0 ? operands[2]"
               "kind == 4 && test < 0 ? operands[2]" broken "${original}")
reject("${broken}" "proof-required.*GuardChild")
string(REPLACE "kind == 3 && test == 1 || (kind == 2"
               "kind == 3 && test == -1 || (kind == 2" broken "${original}")
reject("${broken}" "proof-required.*GuardChild")
string(REPLACE "[operands] return operands[1];"
               "[operands] return operands[0];" broken "${original}")
reject("${broken}" "output-range.*guardChild")
string(REPLACE "guardTruth(test,second,-1)"
               "guardTruth(test,second,1)" broken "${original}")
reject("${broken}" "proof-required.*GuardBranch")
string(REPLACE "guardTruth(test,1,second)"
               "guardTruth(test,-1,second)" broken "${original}")
reject("${broken}" "proof-required.*GuardBranch")
string(REPLACE "guardTruth(test,second,third)"
               "guardTruth(test,third,second)" broken "${original}")
reject("${broken}" "proof-required.*GuardBranch")
# Branch agreement is required when the guard's condition is unknown.
string(REPLACE "positive == negative) { [positive] return positive;"
               "positive != negative) { [positive] return positive;" broken "${original}")
reject("${broken}" "proof-required.*GuardTruth")
set(whenZero "test < 0 ? negative : test > 0 ? positive : 0")
foreach(wrong "test < 0 ? positive : test > 0 ? negative : 0"
              "test < 0 ? negative : test > 0 ? positive : negative")
  string(REPLACE "${whenZero}" "${wrong}" broken "${original}")
  reject("${broken}" "proof-required.*GuardTruth")
endforeach()
string(REPLACE "2 * relation(predicate,0) - 1"
               "2 * relation(predicate,1) - 1" broken "${original}")
reject("${broken}" "proof-required.*ZeroPredicate")
string(REPLACE "matched == 0 ? 0 : rulesOut == 0 ? 1 : -1"
               "matched == 0 ? -1 : rulesOut == 0 ? 1 : -1" broken "${original}")
reject("${broken}" "postcondition.*ZeroPredicate")
string(REPLACE "rulesOut == 0 ? 1 : -1"
               "rulesOut == 0 ? -1 : 1" broken "${original}")
reject("${broken}" "proof-required.*ZeroPredicate")
string(REPLACE "[side] if (side == -2) { [upperEnd,opposite,prior] return upperEnd == 1"
               "[side] if (side == -2) { [upperEnd,opposite,prior] return upperEnd == 0" broken "${original}")
reject("${broken}" "proof-required.*OrderBound")
string(REPLACE "loA != hiA || loB != hiB" "loA != hiA && loB != hiB" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "side < 0 && opposite == -9223372036854775808" "side < 0 && opposite == -9223372036854775807" broken "${original}")
reject("${broken}" "overflow|proof-required")
string(REPLACE "right[0] = (1 - da) * (1 - db) > 0 && highCandidate"
               "right[0] = (1 - da) * (1 + db) > 0 && highCandidate" broken "${original}")
reject("${broken}" "update-value right")
string(REPLACE "if (width > available)" "if (width >= available)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[terms,axis] terms[axis] = 0;"
               "[axis] if (axis < 15) { [terms,axis] terms[axis] = 0; }" broken "${original}")
reject("${broken}" "update-required")
string(REPLACE "[originCell,a] originCell[0] = a;" "[originCell,b] originCell[0] = b;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[keys,position,keyId] keys[position] = keyId;" "[keys,position,keyId] keys[15-position] = keyId;" broken "${original}")
reject("${broken}" "update-index")
string(REPLACE "a[14] == b[14] && a[15] == b[15]"
               "a[14] == b[14] && a[15] == b[14]" broken "${original}")
reject("${broken}" "(postcondition|proof-required) SameTerms")
string(REPLACE "orderBound(lowOld,lowPeer,side,0)" "orderBound(lowOld,lowPeer,side,1)" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[relationCell,joined] relationCell[0] = joined;" "[relationCell,joined] relationCell[0] = -joined;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "signs[dest] = side;" "signs[dest] = -side;" broken "${original}")
reject("${broken}" "update-value")
# Crossed arguments must never identify a subtraction, quotient or remainder.
foreach(op 45 47 37)
  set(guard "head == 45 || head == 47 || head == 37")
  string(REPLACE "head == ${op}" "head == 43" altered "${guard}")
  string(REPLACE "${guard}" "${altered}" broken "${original}")
  reject("${broken}" "(postcondition|proof-required) SharedOperand")
endforeach()
string(REPLACE "entries < 96 ? 0 : 1;" "entries < 96 ? 0 : 2;" broken "${original}")
reject("${broken}" "(postcondition|proof-required) OperandProbe")
string(REPLACE "request < 2 ? prior : total" "request < 2 ? 4 - prior : total" broken "${original}")
reject("${broken}" "(postcondition|proof-required) ShiftPair")
string(REPLACE "hiY == 0 ? 0 : 2*stepDirection" "hiY == 0 ? 0 : stepDirection" broken "${original}")
reject("${broken}" "(postcondition|proof-required) StepOrder")
string(REPLACE "selector == 0 ? (pair == 1 || pair == 3 ? a : b) : (pair == 1 || pair == 3 ? b : a)"
               "selector == 0 ? (pair == 1 || pair == 3 ? b : a) : (pair == 1 || pair == 3 ? a : b)" broken "${original}")
reject("${broken}" "(postcondition|proof-required) OperandRow")
string(REPLACE "right < 0 ? -1 : left > 0 ? 1 : 0" "right < 0 ? -1 : left >= 0 ? 1 : 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "(known == 0 || (upperSide == 0 ? formal > actual : formal < actual))"
  "(known == 1 || (upperSide == 0 ? formal > actual : formal < actual))" broken "${original}")
reject("${broken}" "proof-required WriteBound")
string(REPLACE "upperSide == 0 ? formal > actual : formal < actual"
  "upperSide == 0 ? formal < actual : formal < actual" broken "${original}")
reject("${broken}" "proof-required WriteBound")
string(REPLACE "upperSide == 0 ? formal > actual : formal < actual"
  "upperSide == 0 ? formal > actual : formal > actual" broken "${original}")
reject("${broken}" "proof-required WriteBound")
string(REPLACE "[declared,known,upperSide,formal,actual] if (declared == 1 &&"
  "[declared,known,upperSide,formal,actual] if (declared == 0 &&" broken "${original}")
reject("${broken}" "proof-required WriteBound")
string(REPLACE "[literalOffset,known,actual] return literalOffset(known,actual);"
  "[literalOffset,actual] return literalOffset(1,actual);" broken "${original}")
reject("${broken}" "proof-required WriteBound")
string(REPLACE "firstIndex>=pastIndex || firstIndex>=width || pastIndex>width"
  "firstIndex>=pastIndex || firstIndex>=width || pastIndex>=width" broken "${original}")
reject("${broken}" "proof-required ProjectRegion")
string(REPLACE "first+((startHigh-startLow)+(pastIndex-firstIndex));"
  "first+((startHigh-startLow)+(pastIndex-firstIndex)) - 1;" broken "${original}")
reject("${broken}" "local-range limit")
string(REPLACE "first:0..1048575 = startLow+firstIndex;"
  "first:0..1048575 = startLow+firstIndex + 1048576;" broken "${original}")
reject("${broken}" "local-range first")
string(REPLACE "startHigh>=cellLimit+1-width"
  "startHigh>=cellLimit-width" broken "${original}")
reject("${broken}" "proof-required ProjectRegion")
string(REPLACE "(startHigh+width);"
  "(startHigh+width-1);" broken "${original}")
reject("${broken}" "proof-required ProjectRegion")
string(REPLACE "if (lowGap >= widthA)" "if (lowGap >= widthA-1)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "if (highGap <= -widthB)" "if (highGap <= 1-widthB)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[dst,src,axis] dst[axis] = src[axis];"
               "[dst,src,axis] dst[axis] = src[axis == 15 ? 14 : axis];" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[base,oldBase] base[0] = oldBase[0];" "[base,oldLeft] base[0] = oldLeft[0];" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[flags,oldFlags] flags[0] = oldFlags[0];" "[flags,oldFlags] flags[0] = 1-oldFlags[0];" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[left,max,minimum] left[0] = max(left[0],minimum);" "[left,min,minimum] left[0] = min(left[0],minimum);" broken "${original}")
string(REPLACE "[right,min,maximum] right[0] = min(right[0],maximum);" "[right,max,maximum] right[0] = max(right[0],maximum);" broken "${broken}")
reject("${broken}" "update-value")
string(REPLACE "left[0] = (1 + da) * (1 + db) > 0 && lowCandidate"
               "left[0] = (1 + da) * (1 + db) >= 0 && lowCandidate" broken "${original}")
reject("${broken}" "update-value left")
# Each strict pair gets two orientations. An equality must cover all four.
string(REPLACE "var remaining: 0..4 = prior == 0 ? (signs == 0 ? 4 : 2)"
               "var remaining: 0..4 = prior == 0 ? (signs == 0 ? 2 : 4)" broken "${original}")
reject("${broken}" "update-value weights")
string(REPLACE "remaining == 2 || remaining == 4 ? 1 : -1;" "remaining == 2 || remaining == 3 ? 1 : -1;" broken "${original}")
reject("${broken}" "update-value weights")
string(REPLACE "signs != 1 && remaining <= 2 ? -first : first;" "signs != 1 && remaining < 2 ? -first : first;" broken "${original}")
reject("${broken}" "update-value weights")
string(REPLACE "var highCandidate = base" "var highCandidate = base + 1" broken "${original}")
reject("${broken}" "update-value right")
string(REPLACE "+ terms[15] - negative + da + db;" "+ terms[14] - negative + da + db;" broken "${original}")
reject("${broken}" "update-value right")
string(REPLACE "var lowCandidate = base + negative + da + db;" "var lowCandidate = base + negative + da - db;" broken "${original}")
reject("${broken}" "update-value left")
# The projection must preserve every coordinate, scale and sign. No
# dependency list or reviewed contract should change in these mutations.
string(REPLACE "x < -18014398509481984 || x > 18014398509481984" "x < -18014398509481984 || x >= 18014398509481984" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "return [coefficient,originalSign] = coefficient * originalSign;" "return [coefficient,originalSign] = -coefficient * originalSign;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "return [value,ka,a,kb,b] = value - ka*a - kb*b" "return [value,ka,a,kb,b] = value - ka*a + kb*b" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "residualTerm(v[axis],a[axis],b[axis],ka,kb)"
               "residualTerm(v[axis],a[axis],b[axis == 15 ? 14 : axis],ka,kb)" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "+ negativePart(terms[15])" "+ negativePart(terms[14])" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "coefficientExcess(terms[15]);" "coefficientExcess(terms[14]);" broken "${original}")
reject("${broken}" "proof-required RowExcess")
string(REPLACE "= coefficientExcess(base) +" "= coefficientExcess(0*base) +" broken "${original}")
reject("${broken}" "proof-required RowExcess")
string(REPLACE "if (same == 0) { [prior] return prior; }" "if (same == 1) { [prior] return prior; }" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "return left < -limit ? 0 : 1;" "return left <= -limit ? 0 : 1;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "return endpoint < -limit ? -limit : endpoint;" "return endpoint > -limit ? -limit : endpoint;" broken "${original}")
reject("${broken}" "postcondition|proof-required|output-range")
# Uniqueness rules must distinguish a usable public expression from
# uniqueness alone, and reject inconsistent multipliers on any axis.
string(REPLACE "if (wanted / fact != 0)" "if (wanted / fact > 0)" broken "${original}")
reject("${broken}" "proof-required path")
string(REPLACE "[plan,value] plan[1] = value*16;" "[plan,value] plan[1] = value;" broken "${original}")
reject("${broken}" "update-value plan")
string(REPLACE "return wanted % fact == 0 ? wanted / fact : 0;" "return wanted % fact == 0 ? wanted / fact : 1;" broken "${original}")
reject("${broken}" "proof-required PivotScale")
# Keep the locked specification intact when changing only the implementation.
string(FIND "${original}" "fn zeroMultiple implements ZeroMultiple" marker)
string(SUBSTRING "${original}" 0 ${marker} before_multiple)
string(SUBSTRING "${original}" ${marker} -1 multiple)
string(REPLACE "fact[0] / scale == wanted[0]" "fact[0] / scale == -wanted[0]" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "fact[15] / scale - wanted[15]" "fact[15] / scale - wanted[14]" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "(fact[0] % scale - 72057594037927936) % 72057594037927936" "fact[0] % scale" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "fact[3] % scale + 72057594037927936" "fact[3] % scale - 72057594037927936" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "fact[15] % scale" "fact[14] % scale" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "fact[4] / scale - wanted[4]" "fact[3] / scale - wanted[3]" broken "${multiple}")
reject("${before_multiple}${broken}" "postcondition|proof-required")
string(REPLACE "head >= 42 && head <= 43" "head >= 42 && head <= 45" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "head == 42 && nonzero == 0" "head == 42 && nonzero == 1" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "left > 0 || right < 0 ? 1 : 0" "left >= 0 || right < 0 ? 1 : 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[right] if (right != 0) { [right] return right; }" "[right] if (right > 0) { [right] return right; }" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "return loR >= 0 && value >= 0" "return loR >= 0 || value >= 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "if (loR < 0 && hiR > 0)" "if (loR <= 0 && hiR > 0)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "position >= total) { [] return -1; }" "position > total) { [] return -1; }" broken "${original}")
reject("${broken}" "index-range highInput")
string(REPLACE [=[if (leftOp == "id" && leftSlot == ret && right == solved)]=]
               [=[if (leftOp == "id" && (leftSlot == ret || right == solved))]=] broken "${original}")
reject("${broken}" "proof-required DirectPost")
string(REPLACE "return left > 0 ? side : -side;" "return left > 0 ? -side : side;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
# Mutation checks for half-open regions, the interpreter's continuation
# slots, the reachability queue and the exact cost of a cached proof.
string(REPLACE "right<span/2097152 || left>=span%2097152 ? 1 : 0" "right<=span/2097152 || left>=span%2097152 ? 1 : 0" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "var whole = span==0 || used[0]==8191"
  "var whole = span==0 || used[0]==8190" broken "${original}")
reject("${broken}" "update-value head")
string(REPLACE "return [prior,span] = (prior+16384)*2199023255552+span;"
  "return [prior,span] = (prior+16384)*2199023255552+span/2*2;" broken "${original}")
reject("${broken}" "proof-required EncodeRegion")
string(REPLACE "whole==1 ? record[0] : encodeRegion(head[0],span);"
  "whole==1 ? 0 : encodeRegion(head[0],span);" broken "${original}")
reject("${broken}" "update-value record")
string(REPLACE "whole==1 ? -8192-site : -1-used[0]"
  "whole==1 ? -8192-site : -used[0]" broken "${original}")
reject("${broken}" "update-value head")
string(REPLACE "whole==1 ? used[0] : used[0]+1"
  "whole==1 ? used[0] : used[0]" broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "[pointSlot] pointSlot[0] = 0;" "[pointSlot] pointSlot[0] = 1;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[linkId] = linkId % 8 + 1;" "[linkId] = linkId % 7 + 1;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[capacityLimit] return capacityLimit;" "[capacityLimit] return capacityLimit - 1;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "[seenCell] seenCell[0] = 1;" "[seenCell] seenCell[0] = 0;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "binding == 0 || binding != mappedIntent"
               "binding == 0 || binding == mappedIntent" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdvanceVisit")
string(REPLACE "return mappedName == declared ? callee : 0;"
               "return mappedName != declared ? callee : 0;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) AdvanceVisit")
string(REPLACE "[scanCell,priorEdge] scanCell[0] = priorEdge + 1;" "[scanCell,priorEdge] scanCell[0] = priorEdge;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "[scanCell] scanCell[0] = -1;" "[scanCell] scanCell[0] = 0;" broken "${original}")
reject("${broken}" "update-value")
# Finishing a visit adds this frame only once and updates its caller.
string(REPLACE "[caller,prior,calleePeak] = caller == 0 || prior >= calleePeak ? prior : calleePeak;"
               "[caller,prior,calleePeak] = caller != 0 || prior >= calleePeak ? prior : calleePeak;" broken "${original}")
reject("${broken}" "proof-required IncludePeak")
string(REPLACE "prior >= calleePeak ? prior : calleePeak;"
               "prior <= calleePeak ? prior : calleePeak;" broken "${original}")
reject("${broken}" "proof-required IncludePeak")
string(REPLACE "[ownPeak,localSize] ownPeak[0] = ownPeak[0] + localSize;"
               "[ownPeak,localSize] ownPeak[0] = ownPeak[0] + localSize*0;" broken "${original}")
reject("${broken}" "update-value ownPeak")
string(REPLACE "includePeak(resumeAt,parentPeak[0],ownPeak[0]);"
               "includePeak(resumeAt,parentPeak[0],ownPeak[0]*0);" broken "${original}")
reject("${broken}" "update-value parentPeak")
string(REPLACE "includePeak(resumeAt,parentPeak[0],ownPeak[0]);"
               "includePeak(resumeAt*0,parentPeak[0],ownPeak[0]);" broken "${original}")
reject("${broken}" "update-value parentPeak")
string(REPLACE "return writing == 2 ? 0 : writing == 0 ? bits % 2 : bits / 2;"
               "return writing == 2 ? 0 : writing == 0 ? bits % 2 : bits % 2;" broken "${original}")
reject("${broken}" "(proof-required|postcondition) TakeAccess")
# Alter just the implementation. Duplicate registration must leave both
# directions unchanged, and an edge must never be rebound to a new target.
string(REPLACE "forward[0] = prior == 0 ? id : prior;" "forward[0] = prior == 0 ? id : 0;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "declaration[0] = prior == 0 ? specId : 0;" "declaration[0] = prior == 0 ? specId : 1;" broken "${original}")
reject("${broken}" "update-value")
string(REPLACE "binding[0] = reference > 0 && declared == requested && prior == 0 ? reference : prior;"
               "binding[0] = reference > 0 && declared == requested && prior >= 0 ? reference : prior;" broken "${original}")
reject("${broken}" "update-value binding")
string(REPLACE "[packed] var cost: 0..1000000 = packed % 1000001;" "[packed] var cost: 0..1000000 = packed % 1000000;" broken "${original}")
reject("${broken}" "assertion|update-value|postcondition|proof-required")
# Round-trip statements are proof obligations even though they do not
# appear in emitted C. Test both directions independently.
string(REPLACE "result / 1000001 == totalPaths" "result / 1000000 == totalPaths" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "savedPaths[0] * 1000001 + cost" "savedPaths[0] * 1000000 + cost" broken "${original}")
reject("${broken}" "assertion")
string(REPLACE "if (yLo <= -1 && yHi >= -1)" "if (yLo < -1 && yHi >= -1)" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "lowDigit < -limit || highDigit > limit ? 0 : 1;"
               "lowDigit < -limit || highDigit >= limit ? 0 : 1;" broken "${original}")
reject("${broken}" "(postcondition|proof-required) ResidualFits")
string(REPLACE "return\n        lowPart < 0 && (subtracting == 0 ? highDigit > 0 : lowDigit < 0)"
               "return\n        lowPart < 0 && (subtracting == 1 ? highDigit > 0 : lowDigit < 0)" broken "${original}")
reject("${broken}" "(postcondition|proof-required) ResidualFits")
string(REPLACE "if (endpoint > limit) { [endpoint,limit] return endpoint - limit;" "if (endpoint > limit) { [endpoint,limit] return endpoint - limit - 1;" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "    [reads] reads[1] = 0;" "    [reads] reads[1] = reads[1];" broken "${original}")
reject("${broken}" "update-value reads")
string(REPLACE "[minimum,owner] return (owner*17 + minimum) % 64;" "[minimum,owner] return (owner*17 + minimum) % 63;" broken "${original}")
reject("${broken}" "proof-required ReadBucket")
string(REPLACE "hint > reads[1] || hint > reads[0] ? 0 : hint-1;" "hint >= reads[1] || hint > reads[0] ? 0 : hint-1;" broken "${original}")
reject("${broken}" "proof-required ReadCandidate")
string(REPLACE "version > reads[2]) { [reads] return reads[0];" "version >= reads[2]) { [reads] return reads[0];" broken "${original}")
reject("${broken}" "proof-required ReadCandidate")
string(REPLACE "version > reads[2]) { [reads] return reads[0];" "version > reads[0]) { [reads] return reads[0];" broken "${original}")
reject("${broken}" "proof-required ReadCandidate")
string(REPLACE "hint > reads[1] || hint > reads[0] ? 0 : hint-1;" "hint > reads[1] ? 0 : hint-1;" broken "${original}")
reject("${broken}" "proof-required")
string(REPLACE "active[2] = active[2] >= version ? active[2] : version;" "active[2] = active[2] > 0 ? active[2] : version;" broken "${original}")
reject("${broken}" "update-value active")
string(REPLACE "[reads] reads[2] = 0;" "[reads] reads[2] = reads[2];" broken "${original}")
reject("${broken}" "update-value reads")
string(REPLACE "sameSnapshot(ownerA,versionA,ownerB,versionB) == 1 ? position : 0;" "sameSnapshot(ownerA,versionA,ownerB,versionB) == 0 ? position : 0;" broken "${original}")
reject("${broken}" "proof-required ReadStart")
string(REPLACE "-backlink > active" "-backlink >= active" broken "${original}")
reject("${broken}" "proof-required ReadSlot")
string(REPLACE "head != 0 && head > -8192 ? 1 : 0" "head != 0 && head >= -8192 ? 1 : 0" broken "${original}")
reject("${broken}" "proof-required LiveHistory")
string(REPLACE "head != 0 && head > -8192 ? 1 : 0" "head > -8192 ? 1 : 0" broken "${original}")
reject("${broken}" "proof-required LiveHistory")
string(REPLACE "[original,candidate] if (original == candidate)" "[original,candidate] if (original != candidate)" broken "${original}")
reject("${broken}" "proof-required CopyRead")
string(REPLACE "return newLo < oldLo || newHi > oldHi" "return newLo < oldLo && newHi > oldHi" broken "${original}")
reject("${broken}" "proof-required CopyRead")
string(REPLACE "return newLo < oldLo || newHi > oldHi" "return newLo <= oldLo || newHi > oldHi" broken "${original}")
reject("${broken}" "proof-required CopyRead")
string(REPLACE "[versions,version] versions[0] = version;" "[versions,version] versions[0] = version*0;" broken "${original}")
reject("${broken}" "update-value versions")
string(REPLACE "var publish = fixed[0] == position && bucket < 64 ? 1 : 0;" "var publish = fixed[0] <= position && bucket < 64 ? 1 : 0;" broken "${original}")
reject("${broken}" "update-value fixed")
string(REPLACE "[hint,publish,position] hint[0] = publish == 1 ? position+1 : hint[0];" "[hint,publish,position] hint[0] = publish == 1 ? position : hint[0];" broken "${original}")
reject("${broken}" "update-value hint")
string(REPLACE "[backlink,position] backlink[0] = -position - 1;" "[backlink,position] backlink[0] = -position;" broken "${original}")
reject("${broken}" "assertion|update-value")
string(REPLACE "right - left >= leftWidth" "right - left > leftWidth" broken "${original}")
reject("${broken}" "postcondition|proof-required")
string(REPLACE "if (subscript <= -1 || subscript >= width) { [] return -1; }"
               "if (subscript <= -1 || subscript >= width) { [] return 0; }" broken "${original}")
reject("${broken}" "proof-required ElementAt")
# Each caller-owned write must consume exactly one declared change.
string(REPLACE "countCell[0] == 0 ? owners[0] + 1 : owners[0]"
               "countCell[0] == 0 ? owners[0] : owners[0]" broken "${original}")
reject("${broken}" "update-value owners")
string(REPLACE "[descriptor,owner] = descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8);"
  "[descriptor,owner] = descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8) + 1;" broken "${original}")
reject("${broken}" "proof-required WritePosition")
string(REPLACE "[remaining,declared] remaining[0] = declared;"
               "[remaining,declared] remaining[0] = 16 - declared;" broken "${original}")
reject("${broken}" "update-value remaining")
string(REPLACE "((prior + 16384) * 32768 + first) * 32768 + second;"
  "((prior + 16384) * 32768 + second) * 32768 + first;" broken "${original}")
reject("${broken}" "proof-required HistoryEntry")
string(REPLACE "[entry] = entry / 32768 / 32768 - 16384;"
  "[entry] = entry / 32768 / 32768 - 16383;" broken "${original}")
reject("${broken}" "output-range historyPrevious")
string(REPLACE "[entry] = entry / 32768 % 32768;"
  "[entry] = entry % 32768;" broken "${original}")
reject("${broken}" "proof-required HistoryFirst")
string(REPLACE "[entry] = entry % 32768;"
  "[entry] = entry / 32768 % 32768;" broken "${original}")
reject("${broken}" "proof-required HistorySecond")
string(REPLACE "return viewOwner(binding) == descriptor ? 1 : 0;"
  "return viewOwner(binding) != descriptor ? 1 : 0;" broken "${original}")
reject("${broken}" "proof-required WriteBorrow")
string(REPLACE "site == 0 || indexId < 33"
  "site == 0 || indexId < 32" broken "${original}")
reject("${broken}" "proof-required WriteBorrow")
string(REPLACE "position == 8 || available > 0 ? 1 : 0"
  "position == 7 || available > 0 ? 1 : 0" broken "${original}")
reject("${broken}" "update-value record")
string(REPLACE "used[0] == 32767 ? -1 : position"
  "used[0] == 32767 ? 0 : position" broken "${original}")
reject("${broken}" "proof-required RecordWrite")
string(REPLACE "available : available - 1;"
  "available : available;" broken "${original}")
reject("${broken}" "update-value remaining")
string(REPLACE "historyEntry(head[0],indexId,valueId) : record[0];"
  "historyEntry(head[0],valueId,indexId) : record[0];" broken "${original}")
reject("${broken}" "update-value record")
string(REPLACE "historyEntry(head[0],indexId,valueId) : record[0];"
  "historyEntry(head[0],indexId,valueId) : 0;" broken "${original}")
reject("${broken}" "update-value record")
string(REPLACE "status == 1 ? used[0]+1 : head[0];"
  "status == 1 ? used[0]+1 : 0 * head[0];" broken "${original}")
reject("${broken}" "update-value head")
string(REPLACE "[used,status] used[0] = status == 1 ? used[0]+1 : used[0];"
  "[used,status] used[0] = status != -1 ? used[0]+1 : used[0];" broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "[used,status] used[0] = status == 1 ? used[0]+1 : used[0];"
  "[used,status] used[0] = status == 1 ? used[0] : used[0];" broken "${original}")
reject("${broken}" "update-value used")
string(REPLACE "proc writeDebt implements WriteDebt {\n    [declared] if (declared == 0) { [] return 0; }"
               "proc writeDebt implements WriteDebt {\n    [declared] if (declared == 0) { [] return 1; }" broken "${original}")
reject("${broken}" "postcondition WriteDebt")
string(REPLACE "return declared * (remaining + 1);"
               "return declared * (remaining + 0);" broken "${original}")
reject("${broken}" "proof-required WriteDebt")
string(REPLACE "missing == 8 && writeDebt("
               "missing >= 0 && writeDebt(" broken "${original}")
reject("${broken}" "proof-required FinishWrites")
string(REPLACE "writeDebt(declared[j],remaining[j],head[j])"
               "writeDebt(declared[j],remaining[0],head[j])" broken "${original}")
reject("${broken}" "proof-required FinishWrites")
string(REPLACE "[missing,start] return missing == 8 ? 0 : start + missing;"
               "[missing,start] return missing == 8 ? start : start + missing;" broken "${original}")
reject("${broken}" "proof-required FinishWrites")
string(REPLACE "[saved,j,head] saved[j] = 32768 + head[j];"
               "[saved,j,head] saved[j] = 32768 + head[7-j];" broken "${original}")
reject("${broken}" "update-value saved")
string(REPLACE "[saved,j,head] saved[j] = 32768 + head[j];"
               "[saved,j,head] saved[j] = head[j];" broken "${original}")
reject("${broken}" "update-value saved")
string(REPLACE "[head,j] head[j] = 0;"
               "[head,j] head[j] = 1;" broken "${original}")
reject("${broken}" "update-value head")
# The root keeps decoded values, a nested frame receives the exact operand.
string(REPLACE "baseFrame != 0 ? passed : cell[0]" "baseFrame == 0 ? passed : cell[0]" broken "${original}")
reject("${broken}" "update-value cell")
string(REPLACE "cell[0] < minValue || cell[0] > maxValue" "cell[0] <= minValue || cell[0] > maxValue" broken "${original}")
reject("${broken}" "(proof-required|postcondition) FrameArgument")
# A failed node entry can neither spend a step nor install an edge.
string(REPLACE "chargeSteps(meter,1)" "chargeSteps(meter,0)" broken "${original}")
reject("${broken}" "update-value meter")
string(REPLACE "accepted == 1 ? linkId : 0" "accepted == 1 ? linkId : 8" broken "${original}")
reject("${broken}" "update-value edgeSlot")
string(REPLACE "accepted == 1 ? nodeId : 0" "accepted == 1 ? nodeId : 1" broken "${original}")
reject("${broken}" "(proof-required|postcondition) EnterNode")

# Keep contracts fixed. Change frame ownership, entry bounds and the
# packing of alias checks independently of their declarations.
string(REPLACE "[baseFrame,position] = baseFrame + position;"
               "[baseFrame,position] = baseFrame + (position == 63 ? 0 : position);" broken "${original}")
reject("${broken}" "proof-required.*FrameSlot")
string(REPLACE "return [width] = width == 0 ? 1 : width;" "return [width] = width == 0 ? 2 : width;" broken "${original}")
reject("${broken}" "postcondition.*InputWidth")
string(REPLACE "inputWidth(widths[7])" "inputWidth(widths[6])" broken "${original}")
reject("${broken}" "proof-required.*EntryOffset")
string(REPLACE "[frameSlot,baseFrame,position] = frameSlot(baseFrame,position);"
               "[frameSlot,baseFrame,position] = frameSlot(baseFrame,7 - position);" broken "${original}")
reject("${broken}" "proof-required.*ArgumentSlot")
string(REPLACE "[rowId,functionId] var relative: 0..31 = rowId - functionId * 32;"
               "[rowId,functionId] var relative: 0..31 = 31 - (rowId - functionId * 32);" broken "${original}")
reject("${broken}" "proof-required.*DataSlot")
string(REPLACE "[startCell,position] = startCell + position;"
               "[startCell,position] = startCell + (position == 1023 ? 0 : position);" broken "${original}")
reject("${broken}" "proof-required.*EntryCell")
string(REPLACE "[entryCell,startCell,width] = entryCell(startCell,width,width - 1) + 1;"
               "[entryCell,startCell,width] = entryCell(startCell,width,width - 1);" broken "${original}")
reject("${broken}" "output-range.*entryEnd")
string(REPLACE "[address] = address - 1048576;" "[address] = 1049599 - address;" broken "${original}")
reject("${broken}" "proof-required.*EntrySlot")
string(REPLACE "if (subscript <= -1 || subscript >= width)" "if (subscript <= 0 || subscript >= width)" broken "${original}")
reject("${broken}" "proof-required.*ElementAt")
string(REPLACE "if (startCell >= baseFrame * 16 && startCell < 1048576)"
               "if (startCell > baseFrame * 16 && startCell < 1048576)" broken "${original}")
reject("${broken}" "proof-required.*ElementAt")
string(REPLACE "[identifier,binding] if (identifier == 1 && binding != 0)"
               "[identifier,binding] if (identifier == 1 || binding != 0)" broken "${original}")
reject("${broken}" "proof-required AdvanceTemp")
string(REPLACE "[identifier,binding] if (identifier == 1 && binding != 0)"
               "[identifier,binding] if (identifier == 1 && binding != 0 || binding > 512)" broken "${original}")
reject("${broken}" "proof-required AdvanceTemp")
string(REPLACE "[saved,needed] = saved * 2 + needed;"
               "[saved,needed] = saved + needed;" broken "${original}")
reject("${broken}" "proof-required.*AppendGuard")
string(REPLACE "knownAlias(capacityLimit,leftWidth,rightWidth,left,right)"
               "knownAlias(capacityLimit,rightWidth,leftWidth,left,right)" broken "${original}")
reject("${broken}" "proof-required.*LoanGuard")
string(REPLACE "if (firstOwner != secondOwner || writes == 0)"
               "if (firstOwner != secondOwner || writes == 1)" broken "${original}")
reject("${broken}" "proof-required.*LoanGuard")
string(REPLACE "left > capacityLimit - leftWidth || right > capacityLimit - rightWidth ? 1 : 0"
               "left > capacityLimit - leftWidth && right > capacityLimit - rightWidth ? 1 : 0" broken "${original}")
reject("${broken}" "proof-required.*LoanGuard")
string(REPLACE "amount = signOp < 0 ? -right : right"
               "amount = signOp < 0 ? right : -right" broken "${original}")
reject("${broken}" "proof-required.*LoanShift")
string(REPLACE "key = secondKey;"
               "key = secondKey - 1;" broken "${original}")
reject("${broken}" "update-value originCell")
string(REPLACE "signOp > 0 && secondKey > 0 && left != -1"
               "signOp != 0 && secondKey > 0 && left != -1" broken "${original}")
reject("${broken}" "update-value originCell")
string(REPLACE "if (firstKey == 0 || firstKey != secondKey)"
               "if (firstKey != secondKey)" broken "${original}")
reject("${broken}" "proof-required.*RelativeGuard")
string(REPLACE "if (leftWidth * rightWidth == 0)" "if (leftWidth + rightWidth == 0)" broken "${original}")
reject("${broken}" "proof-required.*KnownAlias")
string(REPLACE "[left,leftWidth,right,rightWidth] return right - left >= leftWidth"
               "[left,leftWidth,right,rightWidth] return right - left > leftWidth" broken "${original}")
reject("${broken}" "proof-required.*KnownAlias")
string(REPLACE "[right,left,leftWidth,rightWidth] return right - left >= leftWidth || left - right >= rightWidth"
               "[right,left,leftWidth,rightWidth] return right - left >= rightWidth || left - right >= leftWidth" broken "${original}")
reject("${broken}" "proof-required.*RelativeGuard")
string(REPLACE "siteCell[0] = entry;"
               "siteCell[0] = entry / 2;" broken "${original}")
reject("${broken}" "update-value siteCell")
string(REPLACE "[mask,pairCell] pairCell[0] = mask;"
               "[mask,pairCell] pairCell[0] = mask / 2;" broken "${original}")
reject("${broken}" "update-value pairCell")
string(REPLACE "lastCell[0] = entry > lastCell[0] ? entry : lastCell[0];"
               "lastCell[0] = entry;" broken "${original}")
reject("${broken}" "update-value lastCell")
# Changing both the spec and implementation yields another valid program,
# but not the reviewed one. A cache hit may never override this check.
string(REPLACE " 2000000" " 1999999" changed "${original}")
file(WRITE "${sample}" "${changed}")
execute_process(COMMAND "${CLC}" check "${sample}" --strict RESULT_VARIABLE rc OUTPUT_QUIET ERROR_VARIABLE err)
if(NOT rc STREQUAL "0")
  message(FATAL_ERROR "Expected internally consistent alternative contract: ${err}")
endif()
reject("${changed}" "contract-mismatch" --require-contracts "${lock}")
foreach(compiler "${START}" "${FIRST}" "${CLC}")
  execute_process(COMMAND "${compiler}" check "${core}" --strict --require-contracts "${lock}"
    RESULT_VARIABLE rc OUTPUT_VARIABLE verified ERROR_VARIABLE err)
  if(NOT rc STREQUAL "0" OR "${verified}" MATCHES "EXEMPT" OR NOT "${verified}" MATCHES "VERIFIED canReuse.*VERIFIED withinBudget")
    message(FATAL_ERROR "Core proof audit failed: ${err}")
  endif()
  execute_process(COMMAND "${compiler}" check "${project}" --require-contracts "${lock}" --require-effects "${ROOT}/compiler/effects.json"
    RESULT_VARIABLE rc OUTPUT_VARIABLE status ERROR_VARIABLE err)
  if(NOT rc STREQUAL "0" OR NOT "${status}" MATCHES "EXEMPT.*dependencies checked")
    message(FATAL_ERROR "Compiler audit failed: ${err}")
  endif()
endforeach()
file(REMOVE "${sample}")

# Exercise the projection kernels with their strict dependencies and
# without the project locks. Reuse the sample file for every invocation.
file(WRITE "${sample}" "")
foreach(unit checked numbers order projection transfers residuals affine uniqueness)
  file(READ "${ROOT}/compiler/${unit}.cl" content)
  file(APPEND "${sample}" "${content}\n")
endforeach()
function(check_residual name expected)
  foreach(compiler "${START}" "${FIRST}" "${CLC}")
    execute_process(COMMAND "${compiler}" run "${sample}" "${name}" ${ARGN} --strict
      RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err OUTPUT_STRIP_TRAILING_WHITESPACE TIMEOUT 10)
    if(NOT rc STREQUAL "0" OR NOT "${out}" STREQUAL "${expected}")
      message(FATAL_ERROR "${compiler} ${name} expected ${expected}, got ${out} / ${err}")
    endif()
  endforeach()
endfunction()

set(coefficient 18014398509481984)
set(residual 54043195528445952)
foreach(sign "" "-")
  check_residual(fitsCoefficient 1 "${sign}${coefficient}")
  check_residual(fitsCoefficient 0 "${sign}18014398509481985")
endforeach()
check_residual(residualTerm -${residual} -${coefficient} ${coefficient} -${coefficient} 1 -1)
check_residual(residualTerm 0 ${coefficient} ${coefficient} -${coefficient} 0 -1)

# Before the residual overwrites the scratch row, untouched cells must survive.
set(tail "3 4 5 6 7 8 9 10 11 12 13 14 15")
set(scratch 6 7 8 3 4 5 6 7 8 9 10 11 12 13 14 15)
check_residual(pivotScale "-1 0 524272 512 ${tail}" ${scratch} 32 32767 ${coefficient} -${coefficient})
check_residual(pivotScale "-${coefficient} 1 512 524272 ${tail}" ${scratch} 32 32767 ${coefficient} -1)
check_residual(pivotScale "0 1 512 524272 ${tail}" ${scratch} 32 32767 3 2)
check_residual(projectionPair "4 6 1 1 ${tail}" ${scratch} 0 0 1)
check_residual(projectionPair "2 6 1 -1 ${tail}" ${scratch} 0 -1 1)
check_residual(projectionPair "1 6 -1 -1 ${tail}" ${scratch} 2 -1 -1)
check_residual(projectionPair "0 6 0 0 ${tail}" ${scratch} 1 1 0)

# The origin plus sixteen coefficients can reach either extremum.
set(zeros)
set(positive)
set(negative)
foreach(i RANGE 1 15)
  list(APPEND zeros 0)
  list(APPEND positive ${residual})
  list(APPEND negative -${residual})
endforeach()
check_residual(lowerEnvelope -864691128455135232 ${negative} -${residual})
check_residual(projectFact "0 ${residual} 918734323983581184" -9223372036854775808 9223372036854775807
  ${positive} ${residual} ${residual} 0 0 0)
check_residual(projectFact "0 -918734323983581184 -${residual}" -9223372036854775808 9223372036854775807
  ${negative} -${residual} -${residual} -864691128455135232 0 0)
# Include the origin and last coefficient. Opposite violations cannot cancel.
set(extremes)
foreach(i RANGE 1 8)
  list(APPEND extremes -9223372036854775808 9223372036854775807)
endforeach()
check_residual(rowExcess 4439057 -9223372036854775808 ${extremes})
check_residual(rowExcess 0 -${coefficient} ${zeros} ${coefficient})
check_residual(rowExcess 2 18014398509481985 ${zeros} -18014398509481985)
string(JOIN " " diff 0 ${zeros} 36028797018963968)
check_residual(residualTerms "${diff}" ${extremes} ${zeros} ${coefficient} ${zeros} -${coefficient} ${zeros} -${coefficient} 1 0)
check_residual(rowExcess 1 0 ${zeros} 36028797018963968)
string(JOIN " " diff 0 ${zeros} 0)
check_residual(residualTerms "${diff}" ${extremes} ${zeros} ${coefficient} ${zeros} -${coefficient} ${zeros} -${coefficient} -1 0)
# All destination cells start nonzero. Only axis 15 has a contribution.
string(JOIN " " last_axis 0 ${zeros} ${residual})
check_residual(residualTerms "${last_axis}" ${negative} -${residual}
  ${zeros} ${coefficient} ${zeros} -${coefficient} ${zeros} ${coefficient} 1 -1)
check_residual(lowerEnvelope -17 ${zeros} -17)
check_residual(projectFact "0 -7 10" -100 100 ${zeros} 17 -7 0 0 0)
check_residual(projectFact "0 -3 4" -3 4 ${zeros} 17 -7 0 0 0)
check_residual(projectFact "0 -10 7" -100 100 ${zeros} -17 7 -17 0 0)
check_residual(projectFact "0 -8 100" -100 100 ${zeros} -17 7 -17 1 1)
check_residual(projectFact "0 -100 5" -100 100 ${zeros} -17 7 -17 -1 -1)
check_residual(projectFact "0 -100 100" -100 100 ${zeros} -17 7 -17 1 -1)
# The subtotal is an explicit witness. A plausible but incorrect one must fail.
foreach(compiler "${START}" "${FIRST}" "${CLC}")
  execute_process(COMMAND "${compiler}" run "${sample}" projectFact -100 100 ${zeros} -17 7 -16 1 1 --strict
    RESULT_VARIABLE rc ERROR_VARIABLE err TIMEOUT 10)
  if(rc STREQUAL "0" OR NOT err MATCHES "precondition ProjectFact")
    message(FATAL_ERROR "incorrect subtotal accepted or wrong diagnostic: ${err}")
  endif()
endforeach()

# A negative divisor reverses the numerator order. Keep signed truncation
# at the far positive divisor and the dividend's sign for a singleton %.
file(WRITE "${sample}" "${original}")
check_residual(divisionEnd -6 -9 13 -6 -2 0)
check_residual(divisionEnd 0 -31 -5 2 9 2)
check_residual(divisionEnd -1 -7 -7 -3 -3 1)
# An unrepresentable corner of a product interval is not an actual
# division. Clip its inverse and leave an unfixed or zero peer unconstrained.
check_residual(inverseEnd 9223372036854775807 -9223372036854775808 3 -1 -1 -2 1)
check_residual(inverseEnd -3 -9223372036854775808 3 -1 -1 2 0)
check_residual(inverseEnd -9223372036854775808 12 12 2 3 2 0)
check_residual(inverseEnd 9223372036854775807 0 0 0 0 -2 1)

# Each parameter spans exactly 2^54. Two strict integer comparisons
# give a gap of two, including when the premises have opposite signs.
function(check_gap guard minimum status)
  file(WRITE "${sample}" "intent Gap<i64>(x: -9007199254740992..9007199254740992,
    y: -9007199254740992..9007199254740992, z: -9007199254740992..9007199254740992)
    -> ${minimum}..18014398509481984 {
    uses []; requires ${guard}; ensures result == z-x;
}
fn gap implements Gap { return [x,z] = z-x; }
")
  foreach(compiler "${START}" "${FIRST}" "${CLC}")
    execute_process(COMMAND "${compiler}" check "${sample}" --strict
      RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err TIMEOUT 10)
    if(NOT rc STREQUAL "${status}" OR
       (status STREQUAL "1" AND (NOT "${out}" STREQUAL "" OR NOT err MATCHES "output-range")))
      message(FATAL_ERROR "${compiler} failed gap ${guard} / ${minimum}, got ${rc} / ${err}")
    endif()
  endforeach()
endfunction()
check_gap("x < y && z > y" 2 0)
check_gap("y > x && y < z" 2 0)
check_gap("x < y && z >= y" 2 1)
check_gap("x < y && z > y" 3 1)
# A single strict premise contributes one unit even when passed twice
# to the projection helper with a zero second multiplier.
check_gap("x < z" 1 0)
check_gap("x < z" 2 1)
file(REMOVE "${sample}")

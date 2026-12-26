cmake_minimum_required(VERSION 3.16)
project(codelang VERSION 1.245.0 LANGUAGES C)
set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(COMPILER_SOURCE "${CMAKE_CURRENT_SOURCE_DIR}/compiler/compiler.cl")
set(COMPILER_CONTRACTS "${CMAKE_CURRENT_SOURCE_DIR}/compiler/contracts.json")
set(COMPILER_EFFECTS "${CMAKE_CURRENT_SOURCE_DIR}/compiler/effects.json")
set(TRANSLATE "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/translate.cmake")
include(bootstrap/sources.cmake)
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${COMPILER_SOURCE}")
compiler_sources("${COMPILER_SOURCE}" COMPILER_MEMBERS)
set(CORE src/diagnostic.c src/parse.c src/resolve.c src/proof.c src/emit.c)
set(NATIVE_RECORD "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/native.json")
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS
  "${NATIVE_RECORD}" tools/audit_native.py tools/prove_runtime.py tools/prove_intern.py tools/prove_products.py
  tools/prove_stream.py tools/prove_capture.py tools/prove_strings.py tools/prove_capture_cache.py
  tools/prove_cache_file.py tools/prove_cache_rows.py tools/prove_cache_commit.py tools/prove_reference.py)
file(READ "${NATIVE_RECORD}" native_graph)
foreach(file bootstrap/cl_runtime.h bootstrap/local_cache.h src/cl.h src/main.c src/run.c ${CORE})
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${file}")
  file(READ "${CMAKE_CURRENT_SOURCE_DIR}/${file}" native_text)
  string(REPLACE "\r\n" "\n" native_text "${native_text}")
  string(SHA256 digest "${native_text}")
  string(FIND "${native_graph}" "\"${file}\":{\"sha256\":\"${digest}\"" known)
  if(known EQUAL -1)
    message(FATAL_ERROR "${file}: native source differs from reviewed dependency graph. Review tools/audit_native.py --preview.")
  endif()
endforeach()
# Scripts invoke the compiler directly, outside CMake's -isysroot handling.
# Keep the selected toolchain and give it the same macOS headers and libraries.
if(CMAKE_SYSTEM_NAME STREQUAL "Darwin")
  set(mac_sdk "${CMAKE_OSX_SYSROOT}")
  if(NOT IS_ABSOLUTE "${mac_sdk}")
    if(NOT mac_sdk)
      set(mac_sdk macosx)
    endif()
    execute_process(COMMAND xcrun --sdk "${mac_sdk}" --show-sdk-path
      OUTPUT_VARIABLE mac_sdk OUTPUT_STRIP_TRAILING_WHITESPACE)
  endif()
  if(NOT IS_DIRECTORY "${mac_sdk}")
    message(FATAL_ERROR "Cannot locate the macOS SDK. Set CMAKE_OSX_SYSROOT to its path.")
  endif()
  set(cc_env "${CMAKE_COMMAND}" -E env "SDKROOT=${mac_sdk}")
endif()
find_package(Python3 3.9 QUIET COMPONENTS Interpreter)
if(Python3_Interpreter_FOUND AND CMAKE_C_COMPILER_ID MATCHES "GNU|Clang" AND NOT MSVC)
  execute_process(COMMAND "${Python3_EXECUTABLE}" -B -c "import pycparser"
    RESULT_VARIABLE no_parser ERROR_QUIET)
  if(no_parser STREQUAL "0")
    set(AUDIT_NATIVE ${cc_env} "${Python3_EXECUTABLE}" -B "${CMAKE_CURRENT_SOURCE_DIR}/tools/audit_native.py"
        --cc "${CMAKE_C_COMPILER}")
    execute_process(COMMAND ${AUDIT_NATIVE} RESULT_VARIABLE audit_status)
    if(NOT audit_status STREQUAL "0")
      message(FATAL_ERROR "C proof or dependency audit failed")
    endif()
  endif()
endif()
if(NOT AUDIT_NATIVE)
  string(REPLACE "\r\n" "\n" native_graph "${native_graph}")
  string(SHA256 native_digest "${native_graph}")
  file(STRINGS tools/audit_native.py pinned REGEX "^AUDITED_GRAPH = ")
  if(NOT pinned STREQUAL "AUDITED_GRAPH = \"${native_digest}\"")
    message(FATAL_ERROR "Modified native graph requires Python 3.9+, pycparser and GCC/Clang.")
  endif()
  message(STATUS "Reusing the checked native graph and matching source fingerprints.")
endif()
set(CL_HOST_COMPILER "" CACHE FILEPATH "Existing clc executable to use instead of the C seed")
option(CL_INCREMENTAL "Reuse the host's verification and C output on Windows" ON)
# The C seed is an exact reproducible snapshot of the checked compiler.
# It uses the same dependency, contract, sequencing and bounds checks.
# Keep source literals and command-line string arguments in the same encoding.
if(WIN32)
  if(MSVC)
    set(CL_UTF8 bootstrap/utf8.manifest)
  else()
    enable_language(RC)
    set(CL_UTF8 bootstrap/utf8.rc)
    set_property(SOURCE bootstrap/utf8.rc PROPERTY OBJECT_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/utf8.manifest")
  endif()
endif()
add_executable(clc-seed EXCLUDE_FROM_ALL bootstrap/seed.c ${CL_UTF8})
target_include_directories(clc-seed PRIVATE bootstrap)
# Independent pure-function implementation. Never used to translate procedures.
add_executable(clc-reference EXCLUDE_FROM_ALL src/main.c src/run.c ${CORE})

function(compiler_generation target previous source)
  set(output "${CMAKE_CURRENT_BINARY_DIR}/${source}.c")
  set(producer "$<TARGET_FILE:${previous}>")
  # Keep both generations used for the reproducibility check independent.
  set(snapshot "")
  set(dispatch_check "")
  set(dispatch_inputs "")
  if(AUDIT_NATIVE AND target STREQUAL "clc-first")
    # Check dispatch and frame accesses once per compiler before GCC.
    set(dispatch_check COMMAND ${AUDIT_NATIVE} --compiler "${producer}")
    set(dispatch_inputs bootstrap/exemptions.json "${NATIVE_RECORD}" tools/audit_native.py tools/prove_runtime.py tools/prove_products.py
        tools/prove_strings.py tools/prove_intern.py)
  endif()
  if(WIN32 AND CL_INCREMENTAL AND previous STREQUAL "clc-host")
    set(snapshot "${CMAKE_CURRENT_BINARY_DIR}/compiler.clcache")
    set_property(DIRECTORY APPEND PROPERTY ADDITIONAL_CLEAN_FILES "${snapshot}")
  endif()
  add_custom_command(OUTPUT "${output}"
     ${dispatch_check}
     COMMAND "${CMAKE_COMMAND}" "-DPRODUCER=${producer}" "-DINPUT=${COMPILER_SOURCE}"
             "-DOUTPUT=${output}" "-DCONTRACTS=${COMPILER_CONTRACTS}" "-DEFFECTS=${COMPILER_EFFECTS}" "-DSNAPSHOT=${snapshot}" -P "${TRANSLATE}"
     DEPENDS ${previous} "${COMPILER_SOURCE}" ${COMPILER_MEMBERS} "${COMPILER_CONTRACTS}" "${COMPILER_EFFECTS}" "${TRANSLATE}" bootstrap/sources.cmake ${dispatch_inputs}
     COMMENT "Compiling compiler.cl with ${previous}" VERBATIM)
  add_executable(${target} "${output}" ${CL_UTF8})
  target_include_directories(${target} PRIVATE bootstrap)
  if(WIN32)
    target_compile_definitions(${target} PRIVATE CLC_LOCAL_CACHE)
    target_link_libraries(${target} PRIVATE crypt32 cabinet)
  endif()
  if(MINGW)
    target_link_options(${target} PRIVATE -Wl,--no-insert-timestamp)
    if(CMAKE_BUILD_TYPE STREQUAL "Release")
      target_link_options(${target} PRIVATE -s)
    endif()
  endif()
  if(CMAKE_C_COMPILER_ID MATCHES "GNU|Clang")
    # The last two generations must use the same flags.
    if(target STREQUAL "clc-first")
      target_compile_options(${target} PRIVATE "$<$<COMPILE_LANGUAGE:C>:-O0;-ftrapv>")
    else()
      target_compile_options(${target} PRIVATE "$<$<AND:$<COMPILE_LANGUAGE:C>,$<CONFIG:Release>>:-O1>")
      # Align the final two bootstrap generations consistently on MinGW x64.
      if(MINGW AND CMAKE_C_COMPILER_ID STREQUAL "GNU" AND CMAKE_SIZEOF_VOID_P EQUAL 8
          AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(AMD64|amd64|x86_64|X86_64)$")
        target_compile_options(${target} PRIVATE "$<$<AND:$<COMPILE_LANGUAGE:C>,$<CONFIG:Release>>:-falign-functions=32>")
      endif()
    endif()
  endif()
endfunction()

if(CL_HOST_COMPILER)
  execute_process(COMMAND "${CL_HOST_COMPILER}" check "${COMPILER_SOURCE}"
    --require-effects "${COMPILER_EFFECTS}" --require-contracts "${COMPILER_CONTRACTS}" ERROR_QUIET OUTPUT_QUIET
    RESULT_VARIABLE host_core TIMEOUT 20)
  if(NOT host_core STREQUAL "0")
    message(STATUS "Host cannot verify the locked compiler project. Using checked C seed.")
    set(CL_HOST_COMPILER "")
  endif()
endif()
if(CL_HOST_COMPILER)
  # An older host may emit different C. Build one compiler with the new
  # backend before comparing two generations produced by that backend.
  add_executable(clc-host IMPORTED)
  set_property(TARGET clc-host PROPERTY IMPORTED_LOCATION "${CL_HOST_COMPILER}")
  compiler_generation(clc-first clc-host first)
  set(BOOTSTRAP_CHECKER clc-host)
else()
  compiler_generation(clc-first clc-seed first)
  set(BOOTSTRAP_CHECKER clc-seed)
endif()
compiler_generation(clc-second clc-first second)
compiler_generation(clc clc-second third)
# The emitter deliberately parenthesizes every comparison, including in if().
if(CMAKE_C_COMPILER_ID STREQUAL "AppleClang")
  set(generated_c_flag -Wno-parentheses-equality)
  foreach(target clc-seed clc-first clc-second clc)
    target_compile_options(${target} PRIVATE ${generated_c_flag})
  endforeach()
endif()
add_custom_target(bootstrap ALL
  COMMAND "${CMAKE_COMMAND}" -E compare_files second.c third.c
  DEPENDS clc
  COMMENT "Checking stage 2 and 3 C output for byte equality")
if(MINGW AND CMAKE_C_COMPILER_ID STREQUAL "GNU" AND CMAKE_BUILD_TYPE STREQUAL "Release")
  add_custom_command(TARGET bootstrap POST_BUILD
    COMMAND "${CMAKE_COMMAND}" -E compare_files "$<TARGET_FILE:clc-second>" "$<TARGET_FILE:clc>"
    COMMENT "Checking reproducibility of the two stripped MinGW executables")
endif()

enable_testing()
if(WIN32 OR CMAKE_SYSTEM_NAME STREQUAL "Linux")
  add_subdirectory(native)
elseif(CMAKE_SYSTEM_NAME STREQUAL "Darwin" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(arm64|aarch64)$")
  set(MACOS_SELF "" CACHE FILEPATH "Path to a trusted Codelang macOS ARM64 seed")
  if(MACOS_SELF)
    add_test(NAME self-macos-arm64 COMMAND /bin/sh tests/macos_arm64.sh "${MACOS_SELF}")
    set_tests_properties(self-macos-arm64 PROPERTIES WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")
  endif()
endif()
add_custom_target(check-reference
  COMMAND ${cc_env} "${CMAKE_COMMAND}" "-DREFERENCE=$<TARGET_FILE:clc-reference>" "-DCC=${CMAKE_C_COMPILER}"
    "-DCLC=$<TARGET_FILE:clc>" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/tests/reference.cmake"
  DEPENDS clc-reference clc
  COMMENT "Comparing the compiler's pure core with the independent C implementation")
if(AUDIT_NATIVE)
  set(CHECK_TRANSLATION COMMAND "${Python3_EXECUTABLE}" -B
      "${CMAKE_CURRENT_SOURCE_DIR}/tests/generated_graph.py" "$<TARGET_FILE:clc>" "${CMAKE_CURRENT_BINARY_DIR}/third.c")
endif()
add_custom_target(refresh-seed
  ${CHECK_TRANSLATION}
  COMMAND "${CMAKE_COMMAND}" -E copy_if_different third.c "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/seed.c"
  DEPENDS bootstrap
  COMMENT "Refreshing checked C source after comparing self-hosted generations")
add_test(NAME seed-source COMMAND "${CMAKE_COMMAND}" -E compare_files --ignore-eol
  "${CMAKE_CURRENT_SOURCE_DIR}/bootstrap/seed.c" "${CMAKE_CURRENT_BINARY_DIR}/third.c")
if(AUDIT_NATIVE)
  add_test(NAME native-rules COMMAND ${cc_env} "${Python3_EXECUTABLE}" -B
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/native_rules.py" "${CMAKE_C_COMPILER}")
  add_test(NAME generated-graph COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/generated_graph.py" "$<TARGET_FILE:clc>")
endif()
add_test(NAME compiler-rules COMMAND "${CMAKE_COMMAND}"
    "-DCLC=$<TARGET_FILE:clc>" "-DFIRST=$<TARGET_FILE:clc-first>" "-DSTART=$<TARGET_FILE:${BOOTSTRAP_CHECKER}>"
    "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/tests/compiler_rules.cmake")
foreach(suite check bootstrap)
  add_test(NAME ${suite} COMMAND ${cc_env} "${CMAKE_COMMAND}"
    "-DCLC=$<TARGET_FILE:clc>" "-DCC=${CMAKE_C_COMPILER}" "-DMSVC_CC=${MSVC}"
    "-DGENERATED_C_FLAG=${generated_c_flag}"
    "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/tests/${suite}.cmake")
endforeach()
if(Python3_Interpreter_FOUND)
  set(AMD64_BOOTSTRAP "${Python3_EXECUTABLE}" -B
      "${CMAKE_CURRENT_SOURCE_DIR}/tools/bootstrap_amd64.py" --clc "$<TARGET_FILE:clc>")
  add_custom_target(refresh-amd64
    COMMAND ${AMD64_BOOTSTRAP} --refresh
    DEPENDS clc compiler/amd64.clproj compiler/amd64.cl compiler/amd64_contracts.json
    COMMENT "Rebuilding the checked AMD64 operand fields" VERBATIM)
  add_test(NAME amd64-bootstrap COMMAND ${AMD64_BOOTSTRAP})
  add_test(NAME amd64-fields COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/amd64_fields.py")
  add_test(NAME amd64-images COMMAND "${Python3_EXECUTABLE}" -B -S
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/amd64_images.py" "$<TARGET_FILE:clc>")
  foreach(suite bootstrap procedures)
    add_test(NAME native-${suite} COMMAND "${Python3_EXECUTABLE}" -B -S
      "${CMAKE_CURRENT_SOURCE_DIR}/tests/native_${suite}.py" "$<TARGET_FILE:clc>")
    set_tests_properties(native-${suite} PROPERTIES
      SKIP_REGULAR_EXPRESSION "Native ${suite} requires? a Windows or Linux AMD64 host")
  endforeach()
  foreach(target windows-amd64 linux-amd64)
    add_test(NAME native-${target} COMMAND "${Python3_EXECUTABLE}" -B
      "${CMAKE_CURRENT_SOURCE_DIR}/tests/native_amd64.py" "$<TARGET_FILE:clc>" "${target}")
  endforeach()
  add_test(NAME local-graph COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/local_graph.py" "$<TARGET_FILE:clc>")
  if(CMAKE_C_COMPILER_ID STREQUAL "GNU")
    execute_process(COMMAND "${CMAKE_C_COMPILER}" -print-file-name=libgomp.a
      OUTPUT_VARIABLE gomp_path OUTPUT_STRIP_TRAILING_WHITESPACE)
    if(EXISTS "${gomp_path}")
      set(TEST_PARALLEL openmp)
    endif()
  endif()
  add_test(NAME verified-procedures COMMAND ${cc_env} "${Python3_EXECUTABLE}" -B
    "${CMAKE_CURRENT_SOURCE_DIR}/tests/flow.py" "$<TARGET_FILE:clc>" "${CMAKE_C_COMPILER}" "${MSVC}" ${TEST_PARALLEL})
endif()
if(WIN32 AND CMAKE_C_COMPILER_ID STREQUAL "GNU" AND Python3_Interpreter_FOUND)
    add_test(NAME incremental COMMAND "${Python3_EXECUTABLE}" -B
      "${CMAKE_CURRENT_SOURCE_DIR}/tests/incremental.py" "$<TARGET_FILE:clc>" "${CMAKE_C_COMPILER}")
endif()

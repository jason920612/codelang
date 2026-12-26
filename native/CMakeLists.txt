cmake_minimum_required(VERSION 3.16)
# This directory can be configured independently of the reference toolchain.
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
  project(clbuild LANGUAGES C)
  enable_testing()
endif()
add_executable(clbuild driver.c graph.c lower.c amd64.c runtime.c pack.c host.c common.c)
set_target_properties(clbuild PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED YES C_EXTENSIONS NO)
if(MSVC)
  target_sources(clbuild PRIVATE ../bootstrap/utf8.manifest)
  set_property(TARGET clbuild PROPERTY MSVC_RUNTIME_LIBRARY "MultiThreaded$<$<CONFIG:Debug>:Debug>")
elseif(WIN32)
  enable_language(RC)
  target_sources(clbuild PRIVATE ../bootstrap/utf8.rc)
  target_include_directories(clbuild PRIVATE ../bootstrap)
endif()
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
  # A relocatable first build needs just the driver, reviewed inputs and
  # language sources. It creates the local verifier on first use.
  install(TARGETS clbuild RUNTIME DESTINATION .)
  install(FILES ../bootstrap/amd64.json ../bootstrap/exemptions.json ../bootstrap/seed.json
          DESTINATION bootstrap)
  install(DIRECTORY ../compiler DESTINATION .
          FILES_MATCHING PATTERN "*.cl" PATTERN "*.clproj" PATTERN "*.json")
  install(FILES ../examples/checkout.cl ../examples/strings.cl DESTINATION examples)
  install(FILES START.md DESTINATION .)
endif()
if((WIN32 OR CMAKE_SYSTEM_NAME STREQUAL "Linux") AND
   CMAKE_SYSTEM_PROCESSOR MATCHES "^(AMD64|amd64|x86_64|X86_64)$" AND CMAKE_SIZEOF_VOID_P EQUAL 8)
  add_test(NAME standalone-amd64 COMMAND "${CMAKE_COMMAND}"
    "-DDRIVER=$<TARGET_FILE:clbuild>" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}/.."
    "-DEXT=${CMAKE_EXECUTABLE_SUFFIX}" -P "${CMAKE_CURRENT_SOURCE_DIR}/../tests/standalone.cmake")
endif()

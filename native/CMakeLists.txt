cmake_minimum_required(VERSION 3.16)
# This directory can be configured independently of the reference toolchain.
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
  project(clbuild LANGUAGES C)
  enable_testing()
endif()
add_executable(clbuild driver.c graph.c lower.c amd64.c runtime.c pack.c host.c common.c)
set_target_properties(clbuild PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED YES C_EXTENSIONS NO)
if(CMAKE_SYSTEM_NAME STREQUAL "Darwin")
  if(NOT CMAKE_SYSTEM_PROCESSOR MATCHES "^(arm64|aarch64)$" OR
     (CMAKE_OSX_ARCHITECTURES AND NOT CMAKE_OSX_ARCHITECTURES STREQUAL "arm64"))
    message(FATAL_ERROR "macOS clbuild requires an Apple Silicon host and an arm64 build")
  endif()
  target_sources(clbuild PRIVATE macos_seed.c)
  target_link_options(clbuild PRIVATE -Wl,-stack_size,0x1000000)
  add_test(NAME standalone-macos-arm64 COMMAND "${CMAKE_COMMAND}"
    "-DDRIVER=$<TARGET_FILE:clbuild>" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}/.."
    -P "${CMAKE_CURRENT_SOURCE_DIR}/../tests/macos_arm64.cmake")
elseif(MSVC)
  target_sources(clbuild PRIVATE ../bootstrap/utf8.manifest)
  set_property(TARGET clbuild PROPERTY MSVC_RUNTIME_LIBRARY "MultiThreaded$<$<CONFIG:Debug>:Debug>")
elseif(WIN32)
  enable_language(RC)
  target_sources(clbuild PRIVATE ../bootstrap/utf8.rc)
  target_include_directories(clbuild PRIVATE ../bootstrap)
endif()
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
  # Install the reviewed inputs and language sources needed for bootstrap.
  install(TARGETS clbuild RUNTIME DESTINATION .)
  if(CMAKE_SYSTEM_NAME STREQUAL "Darwin")
    install(FILES ../bootstrap/cl_runtime.h DESTINATION bootstrap)
  endif()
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

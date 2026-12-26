/* The Mac driver runs this C11 seed in a fresh process for each clc
   command. No pre-existing executable in the build directory is trusted. */
#if defined(__APPLE__) && defined(__arm64__)
#pragma clang diagnostic ignored "-Wparentheses-equality"
#define main clc_main
#include "../bootstrap/seed.c"
#endif

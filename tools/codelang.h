#ifndef CODELANG_AMD64_H
#define CODELANG_AMD64_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Native AMD64 ABI v1. The caller owns a contiguous, writable array.
   Numeric arguments occupy cells in declaration order. Fixed arrays
   occupy one cell per element. The last cell receives the result.
   Both f32 (exactly widened) and f64 use the double member.
   Successful calls copy back every declared mutable array as a whole.
   Floating-point zeros in those arrays are normalized to +0.0.
   The host must keep the frame valid and exclusively borrowed throughout. */
typedef union cl_slot {
    int64_t integer;
    double real;
} cl_slot;

#define CL_ABI_VERSION UINT64_C(1)
typedef int32_t (*cl_entry)(uint64_t version, uint64_t slots, cl_slot *frame);

enum cl_status {
    CL_OK = 0,
    CL_VERSION = 1,
    CL_LENGTH = 2,
    CL_FRAME = 3,
    CL_RANGE = 4,
    CL_PRECONDITION = 5,
    CL_RUNTIME = 6
};

#ifdef __cplusplus
}
#endif
#endif

/* External test library, linked independently of the C caller. */
#include "../tools/codelang.h"
#include <math.h>
#ifdef _WIN32
__declspec(dllexport)
#endif
int64_t readWeights(const cl_slot *request, uint64_t count, cl_slot *reply, uint64_t capacity) {
    if (count != 2 || capacity != 2 || request[1].real != 8) return -1;
    reply[0].real = 0.25;
    reply[1].real = 0.75;
    if (request[0].real == -1) return 1;
    if (request[0].real == -2) return 3;
    if (request[0].real == -3) return -1;
    if (request[0].real == -4) reply[1].real = NAN;
    if (request[0].real == -5) reply[0].real = -1;
    return 2;
}

#ifndef CL_PACK_H
#define CL_PACK_H
#include "lower.h"

/* One local pack per output. The input graph is always checked first. */
void build_image(Plan *p, int windows, const char *output, const char *stamp,
                 const char *expected, int clean);
#endif

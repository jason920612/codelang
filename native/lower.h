#ifndef CL_LOWER_H
#define CL_LOWER_H

#include "graph.h"

typedef struct {
    const unsigned char *data;
    size_t size;
    const char *key;
    unsigned helpers;
    int reused;
} Fragment;

unsigned char *lower(Plan *p, int windows, Fragment *parts, size_t *length);

#endif

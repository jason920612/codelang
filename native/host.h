#ifndef CL_NATIVE_HOST_H
#define CL_NATIVE_HOST_H

#include <stddef.h>

const char *driver_path(const char *fallback);
int file_present(const char *path);
/* argv is NULL-terminated, with the compiler path at argv[0]. */
const char *run_graph(const char *const argv[], size_t *len);
const char *read_file(const char *path, size_t limit, size_t *len);
int same_file(const char *a, const char *b);
int regular_output(const char *path);
int executable(const char *path);
void make_parents(const char *path);

/* Staging never changes out. Any unpublished stages are removed at exit. */
const char *stage_file(const char *out, const void *data, size_t length, int executable_bit);
void publish_file(const char *staged, const char *out);

#endif

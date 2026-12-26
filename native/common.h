#ifndef CL_NATIVE_COMMON_H
#define CL_NATIVE_COMMON_H

#include <stddef.h>
#include <stdint.h>

/* One compilation per process. Allocations are zeroed and live to exit. */
void *alloc(size_t bytes);
const char *format(const char *fmt, ...);
_Noreturn void fail(const char *fmt, ...);
const char *digest(const void *bytes, size_t length);

/* The input to parse_json must remain live. start and len delimit the
   original JSON, whereas str holds decoded bytes or a decimal spelling.
   In an object, each item carries its key. */
typedef struct Node {
    size_t n;
    struct Node **items;
    const char *str;
    const char *start;
    size_t len;
    const char *key;
} Node;

Node *parse_json(const char *text, size_t size);
Node *get(Node *obj, const char *key);
Node *at(Node *seq, size_t index);
const char *str(Node *value);
int64_t number(Node *value);
int is_array(Node *value);
int is_string(Node *value);
int is_null(Node *value);
int is_true(Node *value);
int is_false(Node *value);

#endif

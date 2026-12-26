#ifndef CL_NATIVE_AMD64_H
#define CL_NATIVE_AMD64_H

#include <stddef.h>
#include <stdint.h>

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
typedef const char *Label;

/* One image per invocation. Public labels compare by value. The '@'
   namespace is private to this encoder and its storage allocations. */
void amd64_init(int windows, int procedures);
Label fresh(void);
Label bss(size_t bytes);
Label literal(const char *value);
void alias_label(Label name, Label target);
void mark(Label name);
void raw(const char *hex);
void byte(unsigned value);
void disp32(int32_t value);
void call(Label target);
void api(const char *name);
void jmp(Label target);
void jcc(const char *cc, Label target);
void boolean_cc(const char *cc);
void ret(void);
void addr(int reg, Label target);
void load(int reg, Label target);
void store(Label target, int reg);
void mov(int dst, int src);
void add(int dst, int src);
void sub(int dst, int src);
void cmp(int left, int right);
void test(int reg);
void imm(int reg, int64_t value);
void push(int reg);
void pop(int reg);
void fragment_begin(void);
const unsigned char *fragment_end(size_t *bytes);
int fragment_replay(const unsigned char *p, size_t bytes);
unsigned char *amd64_finish(size_t *bytes);

#endif

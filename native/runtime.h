#ifndef CODELANG_RUNTIME_H
#define CODELANG_RUNTIME_H

#include <stddef.h>

/* Emit the command-line entry and only the helpers used by this entry. */
void io_start(int windows, int argc);
void io_argument(int text);
void io_begin(size_t bytes);
void io_append(int text);
void io_space(void);
void io_finish(void);

/* Procedure programs share a process-wide string table and output stream. */
void emit_system(int windows);
void emit_pool(void);
void emit_stream(void);

#endif

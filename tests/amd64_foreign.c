/* Load an independent C provider and the checked Codelang consumer. */
#include "../tools/codelang.h"
#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <dlfcn.h>

_Static_assert(offsetof(cl_provider, read) == 80, "callback layout");
_Static_assert(sizeof(cl_slot) == 8, "AMD64 cell width");

static void rejected(cl_import_entry consume, const cl_provider *provider,
                     double x, int status) {
    cl_slot frame[3] = { {.real=x}, {.real=8}, {.real=123} }, before[3];
    memcpy(before, frame, sizeof frame);
    assert(consume(CL_PROVIDER_VERSION, 3, frame, provider) == status);
    assert(!memcmp(frame, before, sizeof frame));
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *plugin = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    void *app = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
    assert(plugin && app);
    cl_import_entry consume = (cl_import_entry)dlsym(app, "weightedPoint");
    assert(consume);
    cl_provider provider = {CL_PROVIDER_VERSION, 1, "readWeights", NULL};
    cl_slot frame[3] = {{.real=4}, {.real=8}, {.real=123}};
    assert(consume(CL_ABI_VERSION, 3, frame, &provider) == CL_VERSION);
    assert(consume(CL_PROVIDER_VERSION, 2, frame, &provider) == CL_LENGTH);
    rejected(consume, NULL, 0, CL_MISSING);
    provider.read = (cl_read)dlsym(plugin, "absent");
    rejected(consume, &provider, 0, CL_MISSING);
    provider.read = (cl_read)dlsym(plugin, provider.symbol);
    assert(provider.read);
    provider.version = 1;
    rejected(consume, &provider, 0, CL_VERSION);
    provider.version = CL_PROVIDER_VERSION;
    strcpy(provider.symbol, "readWeights2");
    rejected(consume, &provider, 0, CL_MISSING);
    strcpy(provider.symbol, "readWeights");
    rejected(consume, &provider, 10, CL_PRECONDITION);
    rejected(consume, &provider, -1, CL_REPLY_LENGTH);
    rejected(consume, &provider, -2, CL_REPLY_LENGTH);
    rejected(consume, &provider, -3, CL_EXTERNAL);
    rejected(consume, &provider, -4, CL_RANGE);
    rejected(consume, &provider, -5, CL_RANGE);
    assert(consume(CL_PROVIDER_VERSION, 3, frame, &provider) == CL_OK);
    assert(frame[0].real == 4 && frame[1].real == 8 && frame[2].real == 7);
    provider.active = 0;
    provider.read = NULL;
    assert(!dlclose(plugin));
    rejected(consume, &provider, 0, CL_INACTIVE);
    assert(!dlclose(app));
    puts("C provider, Codelang consumer, length, version, name, range and inactive state passed");
    return 0;
}

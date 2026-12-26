#ifndef CL_REVIEW_H
#define CL_REVIEW_H

/* Reviewed release inputs. Check before generating or running stage zero.
   Changes to these pins require independent review. */
#define SEED "bootstrap/seed.json"
#define PROJECT "compiler/compiler.cl"
#define CONTRACTS "compiler/contracts.json"
#define EFFECTS "compiler/effects.json"
#define RUNTIME_HEADER "bootstrap/cl_runtime.h"
#define RUNTIME_HASH "1acf4818ad7e9ca9e7417838275d4168462a7fa0f4ba4522d3c75414220951b6"
#define SEED_C_HASH "b122031bccce56a41b57e4424fc8f50982fcc5ea58fa27777450c462e17be7c7"

static const char *const images[2] = {
    "ca6f34f08216195c6ddf1ed017786c6b21b05561a995ac4b0a43b81e144e2725",
    "41f3d4ea1ffaa1d8b51f7ba3bf92c15ccac374aa749fcf9d3c98b066dd030101"
};
static const struct { const char *file, *hash; } pins[] = {
    {"compiler/amd64.clproj","501420dc5847705fae81db056135be018f9135b8cdd3145d285e56b3bee91a37"},
    {"compiler/amd64.cl","293d0bccd91be7d6184c9451d9ca66cf7813f4d796469e8ab7b2293e042184d2"},
    {"compiler/amd64_contracts.json","e52b941d4ea73b581da35ed2e7bbbfdbc24e3bea15385fb17379c7ba5bf9a4f0"},
    {"bootstrap/amd64.json","ae74b21410f390032122e8f04ab48e3b768da405095d613f70bb8cbb4841d7f3"},
    {"compiler/images.clproj","eed0a76b43df66c0f2dc9fea2cd31a4fb1f8dfd9ea16715136fc41039fc3bca1"},
    {"compiler/image_layout.cl","15e228ccf31ee7c5931fc7c83f9272d3515ea4810d6070b9cfc1d01caad75b3e"},
    {"compiler/pe64.cl","e638ba237f03c3f819270b150ebf50863fbcf45d709c6f5df33a892b94174ab0"},
    {"compiler/elf64.cl","4a183b0998be482a0661d9cf183710acf2bbf8efb7666f234f73ff9d330dcac6"},
    {"compiler/image_contracts.json","28b39f94c9e7093f513f882c7af78abea36693d1c02887f0a464066ce5b4930c"},
    {"bootstrap/exemptions.json","3cefc36d64a97f23e287f4ae724937b65b448b5e894f9064d222dc638f3d955e"},
    {"compiler/contracts.json","f8a16ff5d36db4ff50e05957b62afee1a3444001731274829bf7d07a18024c36"},
    {"compiler/effects.json","cf1774b27145fa1de219b5b2c8011e01fb76c933c7e49167df07c8fb6197b27a"},
    {"bootstrap/seed.json","b7c72a9e65a13f85155c200a6d1eebfab8d0b307601519d5ac211f127727b0dc"}
};
#endif

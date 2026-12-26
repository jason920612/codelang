#ifndef CL_REVIEW_H
#define CL_REVIEW_H

/* Reviewed release inputs. Check before generating or running stage zero.
   Changes to these pins require independent review. */
#define SEED "bootstrap/seed.json"
#define PROJECT "compiler/compiler.cl"
#define CONTRACTS "compiler/contracts.json"
#define EFFECTS "compiler/effects.json"

static const char *const images[2] = {
    "ca6f34f08216195c6ddf1ed017786c6b21b05561a995ac4b0a43b81e144e2725",
    "41f3d4ea1ffaa1d8b51f7ba3bf92c15ccac374aa749fcf9d3c98b066dd030101"
};
static const struct { const char *file, *hash; } pins[] = {
    {"compiler/amd64.clproj","501420dc5847705fae81db056135be018f9135b8cdd3145d285e56b3bee91a37"},
    {"compiler/amd64.cl","7bc799a47bc18101a84da676e2a4cc13333aa540d100ca23b930d4e63777ed0b"},
    {"compiler/amd64_contracts.json","e52b941d4ea73b581da35ed2e7bbbfdbc24e3bea15385fb17379c7ba5bf9a4f0"},
    {"bootstrap/amd64.json","e14d9a4a9f6397455c2ded9a36f5b3566cc23c285e18aa083f67a7e19bd8adb8"},
    {"compiler/images.clproj","eed0a76b43df66c0f2dc9fea2cd31a4fb1f8dfd9ea16715136fc41039fc3bca1"},
    {"compiler/image_layout.cl","b33c86e191e8f07b06dd3a6c6c10d7a0f84f2d01500b7c1fabd7550a128e8fb5"},
    {"compiler/pe64.cl","e638ba237f03c3f819270b150ebf50863fbcf45d709c6f5df33a892b94174ab0"},
    {"compiler/elf64.cl","6f81b01c56e494624818f4e02b31a93a97c70ae83a841039cb900f7692db6809"},
    {"compiler/image_contracts.json","7a65638f64a6bef8bf070fbb9e6a926c3f31338c88c439f414d6cbaf2991543c"},
    {"bootstrap/exemptions.json","3cefc36d64a97f23e287f4ae724937b65b448b5e894f9064d222dc638f3d955e"},
    {"compiler/contracts.json","f8a16ff5d36db4ff50e05957b62afee1a3444001731274829bf7d07a18024c36"},
    {"compiler/effects.json","cf1774b27145fa1de219b5b2c8011e01fb76c933c7e49167df07c8fb6197b27a"},
    {"bootstrap/seed.json","b7c72a9e65a13f85155c200a6d1eebfab8d0b307601519d5ac211f127727b0dc"}
};
#endif

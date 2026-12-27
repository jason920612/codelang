#!/bin/sh
# Prepare a single-source project for the classic Mac reader. The compiler
# checks the original three baselines even when the input has been packed.
set -eu
if [ "$#" != 1 ] || [ -z "$1" ]; then
    echo 'Usage: sh bootstrap/pack-arm64.sh NEW_DIRECTORY' >&2
    exit 2
fi
export LC_ALL=C
out=$1
mkdir "$out"
awk -v profile=arm64 -f bootstrap/pack-reference.awk compiler/arm64.clproj > "$out/arm64.cl"
cp compiler/arm64_contracts.json compiler/arm64_effects.json compiler/arm64.clproj.limits.json "$out/"
printf '%s\n' 'project [' '    "arm64.cl"' '];' 'contracts "arm64_contracts.json";' 'effects "arm64_effects.json";' > "$out/arm64.clproj"

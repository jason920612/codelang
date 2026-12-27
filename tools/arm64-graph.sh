#!/bin/sh
# Expand checked integer lanes on the front end, then independently
# verify the scalar graph on the ARM64 compiler before creating an image.
set -eu
if [ "$#" -ne 5 ] && [ "$#" -ne 7 ]; then
    echo "Usage: sh tools/arm64-graph.sh FRONTEND ARM64_COMPILER SOURCE ENTRY OUTPUT [CONTRACTS EFFECTS]" >&2
    exit 2
fi
front=$1
arm=$2
source=$3
entry=$4
output=$5
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-graph.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
if [ "$#" -eq 7 ]; then
    contracts=$6
    effects=$7
else
    contracts="$work/contracts.json"
    effects="$work/effects.json"
    native "$front" contracts "$source" --strict > "$contracts"
    native "$front" effects "$source" --strict > "$effects"
fi
# Validate the requested interface on both sides. Never drop a failing
# declaration or switch to unchecked mode for an unsupported graph.
native "$front" graph "$source" --strict --require-contracts "$contracts" \
    --require-effects "$effects" > "$work/graph.json"
native "$arm" build "$work/graph.json" "$entry" --strict --target macos-arm64 \
    --require-contracts "$contracts" --require-effects "$effects" -o "$output" || {
    status=$?
    echo "ARM64 build failed. For a single file with heap arrays, floats or dynamic views use clref run." >&2
    exit "$status"
}

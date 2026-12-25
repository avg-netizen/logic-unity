#!/bin/bash
# builds.sh TAG MOD...: one guarded official build of these modules, summary to build-TAG.sum
cd "$(dirname "$0")"; t=$1; shift; s=
for m in "$@"; do s="$s LogicUnity.CrossRepo.$m"; done
../../tools/build.sh build-$t.log "$s" > build-$t.sum 2>&1
echo "$(date +%H:%M) $t: $(tail -2 build-$t.sum | tr '\n' ' ')" >> builds.txt

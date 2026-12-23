#!/bin/bash
# full5.sh: Full5.lean on full5.in; result in full5.log
cd "$(dirname "$0")"; export LEAN_PATH=$(cat ${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path); s=$(date +%s)
prlimit --as=$((22<<30)) --core=1 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run Full5.lean < full5.in > full5.log 2>&1; echo "EXIT $? in $(( $(date +%s)-s )) s" >> full5.log

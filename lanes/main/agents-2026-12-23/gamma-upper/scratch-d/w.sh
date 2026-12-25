#!/bin/bash
# w.sh NAME...: checks modules of this folder in the WSL, in this order, and stops at the first error
S=$(cd "$(dirname "$0")" && pwd)
for n in "$@"; do o=$(timeout ${T:-170} bash $S/../../tools/wsl.sh check $S/$n.lean ${T:-160}); echo "$o" | head -c ${CH:-6000}; echo; echo "$o" | grep -q "EXIT 0" || exit 1; done

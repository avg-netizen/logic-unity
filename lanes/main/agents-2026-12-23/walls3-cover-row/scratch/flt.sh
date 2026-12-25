#!/bin/bash
# flt.sh <Name> [timeout]: chk.sh without the lists of suggestions
"$(dirname "$0")/chk.sh" $1 ${2:-500} 200000 | grep -v '^  \[apply\]\|unused in theorem\|^  \[Fintype\|^consider restr\|^  omit' | head -c ${3:-7000}

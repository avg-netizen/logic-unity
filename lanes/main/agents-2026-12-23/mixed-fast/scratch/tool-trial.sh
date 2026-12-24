#!/bin/bash
# tool-trial.sh LIMIT NAME...: the same tape for tape.sh (LIMIT seconds for each question) and for MixedTape.lean
SLOT=/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot; l=$1; shift
for a in "$@"; do
  echo "== tape.sh --limit $l $a"; ( time $SLOT ../../tape-tool/tape.sh --limit $l @tapes/$a.txt; echo "exit $?" ) 2>&1 </dev/null | grep -v "^user\|^sys\|^$\|^tape:" | cut -c1-150
  echo "-- MixedTape.lean $a"; ( time bash run-script.sh @tapes/$a.txt ) 2>&1 </dev/null | grep -v "^user\|^sys\|^$" | cut -c1-70
done

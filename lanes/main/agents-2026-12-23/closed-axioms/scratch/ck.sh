#!/bin/bash
# ck.sh <file.lean>: check one file against the official library build, without lake (no lock, writes nothing)
B=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake
Q=; for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$B/packages/$p/.lake/build/lib/lean:; done
P=/home/other/storage/projects/palace2/projects/inverse
export LEAN_PATH=$B/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
start=$(date +%s)
/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 "$1" 2>&1 | head -c ${2:-7000}; echo "EXIT ${PIPESTATUS[0]} in $(( $(date +%s)-start )) s"

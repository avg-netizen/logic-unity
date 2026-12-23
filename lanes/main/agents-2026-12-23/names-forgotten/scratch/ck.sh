#!/bin/bash
# ck.sh <Name> [chars]: check <Name>.lean against the official library build; own compiled files go to the own mirror folder
S=$(pwd); O=/home/other/.cache/logic-unity-olean-mirror/agents/names-forgotten; mkdir -p $O
B=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake
Q=; for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$B/packages/$p/.lake/build/lib/lean:; done
P=/home/other/storage/projects/palace2/projects/inverse
export LEAN_PATH=$O:$B/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
mkdir -p $O/src; sed 's/^import LogicUnity.CrossRepo.RoadCrossRootMainBenchForget/import RoadCrossRootMainBenchForget/' $S/$1.lean > $O/src/$1.lean
start=$(date +%s)
cd $O/src; /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $O/$1.olean $O/src/$1.lean > $S/$1.log 2>&1; c=$?
grep -v 'linter' $S/$1.log | head -c ${2:-6000}; echo "$1 EXIT $c in $(( $(date +%s)-start )) s"

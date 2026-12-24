#!/bin/bash
# run.sh NAME: check NAME.lean here, own oleans in the cache (LogicUnity/CrossRepo/NAME.olean first in the path)
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse; O=/home/other/.cache/logic-unity-scratch/kruskal-above
mkdir -p $O/LogicUnity/CrossRepo
for p in $R/.lake/packages/*/.lake/build/lib/lean; do Q=$Q$p:; done
B=$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean
# olean search is by package root, so the project's own build folder is linked file by file into $O when missing
export LEAN_PATH=$O:$B:$Q
time /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2  /home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/closure-e-transfer/scratch/$1.lean 2>&1 | head -c ${2:-6000}

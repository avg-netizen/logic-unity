#!/bin/bash
# chk.sh OUT NAME...: joins the files RoadWeakBaseFiniteEq<NAME>.lean into OUT and checks it
R=/home/other/storage/projects/palace2/projects/logic-unity; O=$1; shift
F=(); for n in "$@"; do F+=("$R/lean/LogicUnity/CrossRepo/RoadWeakBaseFiniteEq$n.lean"); done
python3 $R/lanes/main/agents-2026-12-23/finite-equivalence/scratch/join.py $O "${F[@]}"
bash $R/lanes/main/agents-2026-12-23/wo-kruskal-back/scratch/lrun.sh $O 2>&1 | cut -c1-${W:-1100} | head -${H:-120}

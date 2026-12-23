#!/bin/bash
# make.sh: writes lanes/main/cross-root/MODULES.md again for the present commit. Everything has to be built (tools/build.sh). Reads the compiled files, changes no module.
# Afterwards: modules under "Not yet sorted" need a line in lines.txt, those under "Not yet judged" one in guess.txt. try.sh compiles the worst imports (needed if they changed).
set -e; cd "$(dirname "$0")"; . ../../recheck/scratch/path.sh; export LEAN_PATH=${LEAN_PATH#*:}; L="lean +leanprover/lean4:v4.32.0-rc1 --run"
git ls-tree -r --name-only --full-tree HEAD lean/LogicUnity/CrossRepo | grep '/RoadCrossRoot[^/]*\.lean$' | sed 's#lean/##; s#/#.#g; s#\.lean$##' | sort > mods.txt
$L ../../recheck/scratch/Graph.lean mods.txt > graph.txt; if grep MISSING graph.txt; then echo "not built"; exit 1; fi
$L Edges.lean graph.txt edges.txt; $L Uses.lean graph.txt mods.txt uses.txt
python3 imports.py > imports.log; [ "$1" = try ] && ./try.sh; python3 impmd.py; python3 make.py

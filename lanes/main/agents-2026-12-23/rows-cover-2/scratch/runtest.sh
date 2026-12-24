#!/bin/bash
# runtest.sh: interpret TestMain.lean (after chk.sh Test) on tapes.txt and skel.txt (Lean queue)
S=$(cd "$(dirname "$0")" && pwd); M=/home/other/.cache/logic-unity-olean-mirror; B=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean
K=$(ls -d /home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
R=/home/other/storage/projects/palace2/projects/inverse/logic-lineages/lean/.lake/build/lib/lean
export LEAN_PATH=$M/agents/rows-cover-2:$B:$R:$K$M
cd $S; /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout 3000 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 --run $S/TestMain.lean $S/${1:-tapes.txt} $S/${2:-skel.txt} > $S/Test.log 2>&1; echo "EXIT $?"; head -c 3000 $S/Test.log

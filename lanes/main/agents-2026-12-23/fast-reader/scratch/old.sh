#!/bin/bash
# The reader descT on the twelve tapes, one process and 60 s for each (3 s more for the imports).
export LEAN_PATH=/home/other/.cache/logic-unity-olean-mirror/agents/fast-reader:/home/other/.cache/logic-unity-olean-mirror/scratch:/home/other/.cache/logic-unity-olean-mirror
for i in 0 1 2 3 4 5 6 7 8 9 10 11; do
  TAPE=$i timeout 63 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j1 FastOld.lean 2>&1 | grep "^old" || echo "old $i: no answer in 60 s"
done

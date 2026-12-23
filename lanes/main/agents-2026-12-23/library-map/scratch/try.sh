#!/bin/bash
# the first modules of imports.json (without files that only import), each compiled once without the import in question; nothing in the library is changed
cd "$(dirname "$0")"; : > try.log; . ../../recheck/scratch/path.sh; export LEAN_PATH=${LEAN_PATH#*:}; S=/home/other/storage/projects/palace2/projects/logic-unity/lean; T=/tmp/claude-1002/s/862958720427/scratchpad/try; mkdir -p $T
python3 - <<'P' > $T/list
import json
k=0
for a,p,m,y in json.load(open('imports.json'))['unu']:
    if m.split('RoadCrossRoot')[-1] in ('Main','MainStage','MainBench'): continue
    print(m,y,a,p);k+=1
    if k==14: break
P
while read m y a p; do
  f=$(basename ${m//.//}); grep -vx "import $y" $S/${m//.//}.lean > $T/$f.lean; s=$(date +%s)
  o=$(cd $T && lean +leanprover/lean4:v4.32.0-rc1 $f.lean 2>&1); n=$(echo "$o" | grep -c 'error')
  echo "$f without ${y#LogicUnity.CrossRepo.}: $a modules less, $p of the project; errors $n; $(($(date +%s)-s)) s; $(echo "$o" | grep error | head -1 | cut -c1-160)" >> try.log
done < $T/list
echo END >> try.log

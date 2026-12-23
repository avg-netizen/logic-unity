#!/bin/bash
# after the snapshot of the later commit: the parts that were stopped, then the family modules whose olean is new or different, then axioms, names and the whole project again
cd "$(dirname "$0")"
until grep -q "modules, .* differences" fresh2.log 2>/dev/null; do sleep 10; done
grep RoadCrossRoot changed2.txt > changed2fam.txt
./replay.sh mods.txt replay.log 12 2
PATHFILE=path2.sh ./replay.sh changed2fam.txt replay2.log 12 2
T=/home/other/.cache/logic-unity-olean-mirror/agents/recheck-two; . ./path2.sh; L="lean +leanprover/lean4:v4.32.0-rc1 --run"
SNAP=$T/ $L AxAll.lean graph2.txt mods2.txt ax2.out > ax2.log 2>&1
$L Dup.lean graph2.txt mods2.txt $T > dup2.log 2>&1
echo "ROUND2 END $(date +%H:%M)" >> replay2.log

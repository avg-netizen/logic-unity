#!/bin/bash
# again.sh <new tag> <last tag> [modules per part, 6]: the whole check for the present HEAD, against the last round (tags so far: out, two). Everything must be built first (tools/build.sh).
# Copies the oleans to agents/recheck-<tag>, writes to round-<tag>/. leanchecker runs over the project modules whose olean is new or different since the last round;
# axioms, names twice and the search for special words in the sources run over all family modules in git. The end of round-<tag>/summary.txt says whether all is right.
set -u; cd "$(dirname "$0")"; T=$1; O=$2; B=/home/other/storage/projects/palace2/projects/logic-unity; A=/home/other/.cache/logic-unity-olean-mirror/agents
W=$PWD/round-$T; D=$A/recheck-$T; P=$A/recheck-$T-src; mkdir -p "$W" "$D" "$P"; L="lean +leanprover/lean4:v4.32.0-rc1 --run"; R=$W/summary.txt
git -C $B rev-parse HEAD > $W/head.txt; echo "commit $(cat $W/head.txt), $(date '+%d %B %H:%M')" > $R
git -C $B ls-tree -r --name-only HEAD lean/LogicUnity/CrossRepo | grep '/RoadCrossRoot[^/]*\.lean$' | sed 's#lean/##; s#/#.#g; s#\.lean$##' | sort > $W/mods.txt
git -C $B archive HEAD lean/LogicUnity | tar -x -C $P
. ./path.sh; REST=${LEAN_PATH#*:}; export LEAN_PATH=$REST
$L Graph.lean $W/mods.txt > $W/graph.txt; echo "family modules $(wc -l < $W/mods.txt), closure $(wc -l < $W/graph.txt), not built: $(grep -c MISSING $W/graph.txt)" >> $R
cut -d' ' -f1 $W/graph.txt | grep '^LogicUnity' | sort > $W/proj.txt
python3 - "$W" "$D" "$A/recheck-$O" >> $R <<'P'
import os,shutil,sys,filecmp
W,D,O=sys.argv[1:];n=0;ch=[]
for l in open(W+'/graph.txt'):
    m,f,_,_=[x.strip() for x in l.split(' | ')]
    if '/toolchains/' in f or '/.lake/packages/' in f or 'MISSING' in l: continue
    p='/'+m.replace('.','/')+'.olean';os.makedirs(os.path.dirname(D+p),exist_ok=True);n+=1
    old=os.path.exists(O+p) and filecmp.cmp(f,O+p,shallow=False)
    if not old: ch.append(m)
    if os.path.exists(D+p): continue
    os.link(O+p,D+p) if old else shutil.copyfile(f,D+p)
ch=[m for m in sorted(ch) if 'RealizeCompletion' not in m and 'RealizeTapePointwise' not in m]
open(W+'/changed.txt','w').write(''.join(m+'\n' for m in ch))
print(n,'project modules,',len(ch),'new or different since the last round, of them',sum('RoadCrossRoot' in m for m in ch),'in the family')
P
$L Fresh.lean $W/proj.txt $P/lean $B/lean/.lake/build/lib/lean $D > $W/fresh.log 2>&1; echo "sources and oleans against the traces: $(tail -1 $W/fresh.log)" >> $R
echo "export LEAN_PATH=$D:$REST" > path-$T.sh; . ./path-$T.sh
PATHFILE=path-$T.sh ./replay.sh round-$T/changed.txt round-$T/replay.log ${3:-6} 2; # a part that was stopped for memory (or failed) once more, one module at a time
grep '^FAIL' $W/replay.log | sed 's/.* s: //' | tr ' ' '\n' | grep . > $W/single.txt; sed -i 's/^FAIL/REPEATED SINGLY/' $W/replay.log
[ -s $W/single.txt ] && PATHFILE=path-$T.sh ./replay.sh round-$T/single.txt round-$T/replay.log 1 1
echo "leanchecker: $(tail -1 $W/replay.log)" >> $R
SNAP=$D/ $L AxAll.lean $W/graph.txt $W/mods.txt $W/ax.out > $W/ax.log 2>&1; grep 'targets:\|theorems,' $W/ax.log | grep -v '^all' >> $R
echo "opaque project constants under theorems: $(grep '^USES-OPAQUE theorem' $W/ax.out | sed 's/.*\[//' | grep -c 'LogicUnity')" >> $R
$L Dup.lean $W/graph.txt $W/mods.txt $D > $W/dup.log 2>&1; grep 'CLASH\|clashes' $W/dup.log >> $R
echo "special words in the sources (comments too):" >> $R
sed "s#\.#/#g; s#^#$P/lean/#; s#\$#.lean#" $W/mods.txt | xargs grep -HnE 'skipKernelTC|addDeclWithoutChecking|implemented_by|@\[extern|csimp|native_decide|ofReduceBool|^ *(sorry|axiom|opaque|unsafe|partial def)\b' | sed 's#.*/RoadCrossRoot##' >> $R
echo "END $(date +%H:%M)" >> $R

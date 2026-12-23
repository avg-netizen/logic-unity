#!/bin/bash
# dot.sh: compile Dot's inbox modules, in dependency order, into the SSD mirror
M=/home/other/.cache/logic-unity-olean-mirror; I=/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity
export LEAN_PATH=$M; D=$M/LogicUnity/CrossRepo; L=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean
cd $I
todo=$(ls DotCrossRootJunk*.lean | sed 's/.lean//')
while [ -n "$todo" ]; do
  ready=""; rest=""
  for m in $todo; do ok=1
    for d in $(grep -h '^import LogicUnity.CrossRepo.DotCrossRootJunk' $m.lean | sed 's/.*CrossRepo.//' | tr -d '\r '); do [ -f $D/$d.olean ] || ok=0; done
    [ $ok = 1 ] && ready="$ready $m" || rest="$rest $m"; done
  [ -z "$ready" ] && { echo "stuck: $rest"; exit 1; }
  echo $ready | tr ' ' '\n' | xargs -P 4 -I{} sh -c "timeout 100 $L -j1 -o $D/{}.olean {}.lean > $M/scratch/{}.log 2>&1 && echo ok {} || echo FAIL {}"
  for m in $ready; do [ -f $D/$m.olean ] || { echo "failed $m"; grep -m3 error $M/scratch/$m.log; exit 1; }; done
  todo=$rest
done

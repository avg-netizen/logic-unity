#!/bin/bash
# big.sh: Ax.lean, then GeminiTrackAInvPullback, with lean itself against the built library (no lake, no output files), through guard.sh and bigrun.sh (limit 16 GB)
O=$(cd "$(dirname "$0")" && pwd); T=$(cd $O/../../tools && pwd); B=$(cd $O/../../../../../lean && pwd)
export "$(grep -o 'LEAN_PATH=[^ ]*' $O/b-all.log | tail -1)"; L=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean; cd $B
$T/guard.sh $T/bigrun.sh $L -j2 $O/Ax.lean > $O/ax.log 2>&1; echo "EXIT $?" >> $O/ax.log
$T/guard.sh $T/bigrun.sh $L -j2 LogicUnity/CrossRepo/GeminiTrackAInvPullback.lean > $O/big-pullback.log 2>&1; echo "EXIT $?" >> $O/big-pullback.log

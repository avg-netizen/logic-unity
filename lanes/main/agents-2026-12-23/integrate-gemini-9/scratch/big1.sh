#!/bin/bash
# big1.sh: GeminiTrackAInvPullback with one thread, same guard and limit as big.sh (with two threads it was stopped at 16.3 GB)
O=$(cd "$(dirname "$0")" && pwd); T=$(cd $O/../../tools && pwd); B=$(cd $O/../../../../../lean && pwd)
export "$(grep -o 'LEAN_PATH=[^ ]*' $O/b-all.log | tail -1)"; L=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean; cd $B
LEAN_NUM_THREADS=1 $T/guard.sh $T/bigrun.sh $L -j1 -DElab.async=false LogicUnity/CrossRepo/GeminiTrackAInvPullback.lean > $O/big1-pullback.log 2>&1; echo "EXIT $?" >> $O/big1-pullback.log

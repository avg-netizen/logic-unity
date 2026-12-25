#!/bin/bash
# t.sh NAME...: pushes the modules of this folder to the T14 and builds them there; prints the errors with their context
S=$(cd "$(dirname "$0")" && pwd); T=$S/../../tools/t14.sh; f=; for n in "$@"; do f="$f $S/$n.lean"; done
bash $T push $f; date +%T; bash $T build "$@" > $S/t14.out 2>&1; tail -3 $S/t14.out | cut -c1-200
l=$(sed -nE 's/.*log on the T14: (.*)$/\1/p' $S/t14.out)
grep -q "EXIT 0" $S/t14.out || ssh -F /dev/null -o BatchMode=yes other@192.168.0.157 "sed -n '/RoadWeakBaseGamUp[A-Za-z0-9]*.lean:[0-9]*:[0-9]*:/,\$p' $l" | grep -v "linter\|^\$\|^info\|Replayed" | head -c ${CH:-7000}
ssh -F /dev/null -o BatchMode=yes other@192.168.0.157 "grep 'depends on axioms' $l | grep Gup"; date +%T

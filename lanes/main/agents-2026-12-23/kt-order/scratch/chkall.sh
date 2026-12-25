#!/bin/bash
# chkall.sh <name>...: check the modules RoadWeakBaseKtOrd<name> (Top, A*, B*) one after the other with tools/check.sh, which waits for 10 GB; K and F come from the official build; none starts after 21:43
S=$(cd "$(dirname "$0")" && pwd); T=$S/../../tools/check.sh; mkdir -p $S/../chk; cd $S/../chk
for n in "$@"; do
  [ "$(date +%H%M)" -ge 2143 ] && { echo "stop before $n: $(date +%T)"; exit 2; }
  sed 's#^import LogicUnity.CrossRepo.RoadWeakBaseKtOrd\(Top\|A\|B\)#import RoadWeakBaseKtOrd\1#' $S/RoadWeakBaseKtOrd$n.lean > RoadWeakBaseKtOrd$n.lean
  $T RoadWeakBaseKtOrd$n 1500 4000 > out-$n 2>&1; cat out-$n; date +%T
  grep -q "EXIT 0" out-$n || exit 1
done

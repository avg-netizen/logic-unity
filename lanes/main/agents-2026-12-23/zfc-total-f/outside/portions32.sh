#!/bin/bash
# portions32.sh NAME LOG CMD...: as portions.sh, with box32.sh
O=~/outside; n=$1; l=$O/logs/$2; shift 2; t=240; old=-1; : > $l
for i in $(seq 1 100); do
  $O/tools/run.sh -t $t $O/tools/box32.sh $n "$@" > $l.part 2>&1; e=$?
  { echo "### portion $i exit $e $(date +%H:%M:%S)"; cat $l.part; } >> $l
  c=$(grep -c "^ok" $l); echo "portion $i exit $e, modules so far $c"
  [ $e = 124 ] || [ $e = 137 ] || break
  [ $c = $old ] && t=$((t*2)); old=$c; sleep 8
done
tail -1 $l.part; grep -E "^FAIL" $l | head

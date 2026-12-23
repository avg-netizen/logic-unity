#!/bin/bash
# replay.sh <list of modules> <log> [modules per part] [threads]: leanchecker over a list, in parts; each part is one bigrun, so that others get the lock in between.
# A part that is in the log as OK is skipped, so a stopped run can be started again.
cd "$(dirname "$0")"; . ./${PATHFILE:-path.sh}; L=$1; G=$2; N=${3:-12}; export LEAN_NUM_THREADS=${4:-4}
K=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker; touch $G
n=$(wc -l < $L); i=1
while [ $i -le $n ]; do
  m=$(sed -n "$i,$((i+N-1))p" $L | tr '\n' ' '); h=$(echo "$m" | md5sum | cut -c1-8)
  if ! grep -q "^OK $h" $G; then
    s=$(date +%s); o=$(../../tools/bigrun.sh $K -v $m 2>&1); c=$?
    r=$(echo "$o" | grep -c '^replaying'); e=$(($(date +%s)-s))
    if echo "$o" | grep -q 'bigrun: exit 0' && [ $r = $(echo $m | wc -w) ]; then echo "OK $h lines $i.. $r modules $e s $(echo "$o" | grep -o 'peak.*')" >> $G
    else echo "FAIL $h lines $i.. $e s: $m" >> $G; echo "$o" | grep -v '^replaying' >> $G; fi
  fi
  i=$((i+N))
done
echo "END $(date '+%H:%M'): $(grep '^OK' $G | awk '{s+=$5} END{print s}') modules OK, $(grep -c '^FAIL' $G) parts failed" >> $G

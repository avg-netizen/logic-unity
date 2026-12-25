#!/bin/bash
# replay.sh LIST: leanchecker over the modules of LIST, one process at a time, each through tools/guard.sh (starts with 18 GB available, stopped below 8 GB available).
# Restartable: a module that has a line "OK" in done.tsv with the present size and time of its olean is skipped. Another run of ours that waits at the guard goes first.
# done.tsv: module, OK, exit code, seconds, peak of anonymous memory in MB, modules replayed (1; 0 for a module without constants of its own), olean size:mtime, time of day. big.txt: more than LIMIT MB (not tried with more). fail.log: a failure; the run STOPS there.
cd "$(dirname "$0")"; W=$PWD; T=$(cd ../../tools && pwd); L=$1; LIMIT=${LIMIT:-6000}; touch done.tsv big.txt
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in $R/.lake/packages/*/.lake/build/lib/lean; do Q=$Q$p:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q LEAN_NUM_THREADS=2
K=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker
exec 8>$W/run.lock; flock -n 8 || { echo "already running"; exit 1; }
others() { pgrep -f 'tools/guard.sh' | while read p; do grep -qz REPLAY_ALL=1 /proc/$p/environ 2>/dev/null || echo $p; done | grep -c .; }
export REPLAY_ALL=1
while read m <&3; do
  o=$R/.lake/build/lib/lean/${m//.//}.olean; h=$(stat -c %s:%Y $o 2>/dev/null) || { echo "$m	NO OLEAN" >> fail.log; echo "STOPPED at $m: no olean"; exit 1; }
  grep -qP "^\Q$m\E\tOK\t.*\t\Q$h\E\t" done.tsv && continue; grep -qx "$m" big.txt && continue
  for try in 1 2 3 4 5; do
    while [ "$(others)" -gt 0 ]; do sleep 5; done
    s=$(date +%s); : > out.txt; : > peak.txt
    $T/guard.sh $W/one.sh $LIMIT $K -v $m > out.txt 2>&1 8>&-; c=$?; t=$(($(date +%s)-s))
    [ $c = 75 ] && { sleep 60; continue; }; break
  done
  n=$(grep -c '^replaying' out.txt); k=$(cat peak.txt)
  if [ $c = 76 ]; then echo "$m" >> big.txt; printf '%s\tBIG\t%s\t%s\t%s\t%s\t%s\t%s\n' $m $c $t "$k" $n $h $(date +%H:%M) >> done.tsv
  elif [ $c = 75 ]; then echo "STOPPED at $m: no memory on the machine five times"; exit 75
  elif [ $c = 0 ]; then printf '%s\tOK\t%s\t%s\t%s\t%s\t%s\t%s\n' $m $c $t "$k" $n $h $(date +%H:%M) >> done.tsv
  else { echo "== $m exit $c $(date)"; grep -v '^replaying' out.txt | head -60; } >> fail.log; printf '%s\tFAIL\t%s\t%s\t%s\t%s\t%s\t%s\n' $m $c $t "$k" $n $h $(date +%H:%M) >> done.tsv; echo "STOPPED at $m: exit $c"; exit 1; fi
done 3< $L
echo "END $(date +%F_%H:%M) $(grep -c '	OK	' done.tsv) lines OK, $(wc -l < big.txt) big"

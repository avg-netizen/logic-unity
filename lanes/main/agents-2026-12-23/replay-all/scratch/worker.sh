#!/bin/bash
# worker.sh N RUN: one of the three replay workers; modules N, N+3, N+6, … of list.txt (or of $LIST; with NW=2 there are two workers, modules N, N+2, …; with NW=1 one; GUARD=../../tools/guard.sh takes the shared guard, one Lean run of ours at a time), one at a time. Working files in wN/ (done.tsv, big.txt, fail.log, out.txt, peak.txt, run.lock, run.out).
# Skipped: a module with a line OK in any done.tsv with the present size and time of its olean, or in a big.txt. No new module is started while a Lean run of the lanes is at the shared guard.
# A failure writes the file stop-RUN: all workers of this RUN stop before their next module. For a new start take a new RUN.
cd "$(dirname "$0")"; S=$PWD; N=$1; RUN=$2; W=$S/w$N; mkdir -p $W; touch $W/done.tsv $W/big.txt; LIMIT=6000
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in $R/.lake/packages/*/.lake/build/lib/lean; do Q=$Q$p:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q LEAN_NUM_THREADS=2
K=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker
exec 8>$W/run.lock; flock -n 8 || { echo "worker $N already running"; exit 1; }
end() { echo "$1" >> $W/run.out; exit $2; }
fail() { echo "worker $N: $1" >> stop-$RUN; end "STOPPED at $1" 1; }
while read m <&3; do
  [ -e stop-$RUN ] && end "STOPPED by another worker: $(head -1 stop-$RUN)" 1
  o=$R/.lake/build/lib/lean/${m//.//}.olean; h=$(stat -c %s:%Y $o 2>/dev/null) || fail "$m: no olean"
  cat done.tsv w?/done.tsv | grep -qP "^\Q$m\E\tOK\t.*\t\Q$h\E\t" && continue; cat big.txt w?/big.txt | grep -qx "$m" && continue
  c=75
  for try in 1 2 3 4 5; do
    [ "$WAIT" = 0 ] || while pgrep -f '^(/bin/)?bash [^ ]*tools/guard[.]sh' > /dev/null; do sleep 3; done   # WAIT=0: for a short urgent list, beside the lanes
    s=$(date +%s); : > $W/out.txt; : > $W/peak.txt
    ${GUARD:-./guard3.sh} $S/one3.sh $W $LIMIT $K -v $m > $W/out.txt 2>&1 8>&- 3<&-; c=$?; t=$(($(date +%s)-s)); [ $c = 75 ] || break; sleep 60
  done
  n=$(grep -c '^replaying' $W/out.txt); k=$(cat $W/peak.txt); r=OK; [ $c = 0 ] || r=FAIL; [ $c = 76 ] && { r=BIG; echo "$m" >> $W/big.txt; }
  [ $c = 75 ] && fail "$m: no memory on the machine five times"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' $m $r $c $t "$k" $n $h $(date +%H:%M) >> $W/done.tsv
  [ $r = FAIL ] && { { echo "== $m exit $c $(date)"; grep -v '^replaying' $W/out.txt | head -60; } >> $W/fail.log; fail "$m: exit $c"; }
done 3< <(awk -v n=$N -v k=${NW:-3} 'NR%k==n%k' ${LIST:-list.txt})
end "END $(date +%F_%H:%M) $RUN" 0

#!/bin/bash
# run.sh LIST LOG: leanchecker over the modules of LIST, one at a time, each through tools/bigrun.sh. Waits while less than 8 GB are available.
# A module stopped for memory (exit 75) is tried once more. A module with a line "exit 0" in LOG is skipped, so a stopped run can be started again.
cd "$(dirname "$0")"; L=$1; G=$2; touch $G
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$R/.lake/packages/$p/.lake/build/lib/lean:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q LEAN_NUM_THREADS=2
K=/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker
one() { while [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -lt 8192 ]; do sleep 20; done
  s=$(date +%s); o=$(../../tools/bigrun.sh $K -v LogicUnity.CrossRepo.$1 2>&1); c=$?; [ $c = 0 ] && ! echo "$o" | grep -q '^replaying' && c=noreplay
  echo "$1: exit $c, $(echo "$o" | grep -o 'peak [0-9]* MB\|stopped at.*'), $(($(date +%s)-s)) s, $(date +%H:%M)" >> $G; [ "$c" = 0 ] || echo "$o" | grep -v '^replaying' | head -20 | sed 's/^/   /' >> $G; }
while read m <&3; do grep -q "^$m: exit 0" $G && continue; one $m; tail -1 $G | grep -q '^   ' && grep "^$m:" $G | tail -1 | grep -q 'exit 75' && { sleep 60; one $m; }; done 3< $L
echo "END $(date +%H:%M): $(grep -c ': exit 0' $G) modules exit 0, $(grep -c ': exit [^0]' $G) other" >> $G

#!/bin/bash
# r14.sh: runs ON the T14, in ~/lean-logs/last-build, inside lean.slice (started by last14.sh). Build of the six roots, name clashes, all in one import with the axioms.
D=$(cd "$(dirname "$0")" && pwd); P=/home/other/storage/projects/palace2/projects/logic-unity/lean; B=$HOME/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean
peak() { echo "memory of the unit so far, peak: $(( $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak) / 1048576 )) MB"; }
say() { echo "$(date +%T) $*" | tee -a $D/state.txt; }
fin() { peak >> $D/state.txt; say "END $*"; exit; }
: > $D/state.txt; say "waiting for the lake lock"
exec 9>$HOME/lean-logs/lake.lock; flock 9
cd $P; say "build"
$HOME/.elan/bin/lake build --old --no-ansi $(cat $D/mods.txt) > $D/build.log 2>&1; c=$?; [ $c = 0 ] || fin "BUILD FAILED $c"
say "build: $(grep 'Build completed' $D/build.log)"
export LEAN_PATH=$($HOME/.elan/bin/lake env printenv LEAN_PATH); cd $D
$B --run Scan.lean mods.txt scan.txt > scan.log 2>&1; c=$?; [ $c = 0 ] || fin "SCAN FAILED $c"
say "scan: $(tail -1 scan.log | cut -c1-300)"
$B All.lean > All.log 2>&1; c=$?; [ $c = 0 ] || fin "IMPORT FAILED $c"
say "import: $(cut -c1-400 All.log)"; fin "ALL DONE"

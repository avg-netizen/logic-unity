#!/bin/bash
# last.sh: one official build of the six roots, the search for name clashes, all in one import with the axioms. Starts only with 20 GB available; stops its own build when less than 5 GB are available.
cd "$(dirname "$0")"; T=../../tools
av() { awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo; }
echo "start $(date +%T), $(av) MB available"; [ "$(av)" -ge 20000 ] || { echo "NOT STARTED: less than 20 GB available"; exit 75; }
setsid bash $T/build.sh "$PWD/build.log" "$(tr '\n' ' ' < mods.txt)" </dev/null > build-tail.txt 2>&1 & p=$!
while kill -0 $p 2>/dev/null; do a=$(av); [ "$a" -lt 5000 ] && { echo "STOPPED my build: $a MB available"; kill -- -$p; exit 75; }; sleep 1; done
cat build-tail.txt; grep -q "^[0-9]*:EXIT 0" build-tail.txt || { echo "BUILD FAILED"; exit 1; }
bash ./lrun.sh --run Scan.lean mods.txt scan.txt > scan.log 2>&1; c=$?; tail -2 scan.log; [ $c = 0 ] || { echo "SCAN FAILED $c"; exit 1; }
bash ./lrun.sh All.lean > All.log 2>&1; c=$?; cat All.log; [ $c = 0 ] || { echo "IMPORT FAILED $c"; exit 1; }
echo "ALL DONE $(date +%T)"

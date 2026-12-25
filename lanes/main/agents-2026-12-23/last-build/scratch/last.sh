#!/bin/bash
# last.sh [part]: one official build of the six roots, the search for name clashes, all in one import with the axioms, on the main machine.
# Starts only with 20 GB available. Every step runs through tools/guard.sh: one run of ours at a time; it stops the step, and nothing else, when less than 8 GB are available.
# "part": mods-part.txt, own-part.txt, All-part.lean in place of mods.txt, own.txt, All.lean (a build without modules that are known to fail; it does not count as the full build).
cd "$(dirname "$0")"; T=../../tools; p=${1:+-$1}
av() { awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo; }
echo "start $(date +%T), $(av) MB available"; [ "$(av)" -ge 20000 ] || { echo "NOT STARTED: less than 20 GB available"; exit 75; }
bash $T/build.sh "$PWD/build$p.log" "$(tr '\n' ' ' < mods$p.txt)" </dev/null > build-tail$p.txt 2>&1
cat build-tail$p.txt; grep -q "^[0-9]*:EXIT 0" build-tail$p.txt || { tail -2 build$p.log | cut -c1-300; echo "BUILD FAILED (a line "guard: stopped" in the log means memory)"; exit 1; }
echo "build done $(date +%T), $(av) MB available"
bash ./lrun.sh --run Scan.lean mods$p.txt scan$p.txt > scan$p.log 2>&1; c=$?; tail -2 scan$p.log; [ $c = 0 ] || { echo "SCAN FAILED $c"; exit 1; }
echo "scan done $(date +%T), $(av) MB available"
bash ./lrun.sh All$p.lean > All$p.log 2>&1; c=$?; cat All$p.log; [ $c = 0 ] || { echo "IMPORT FAILED $c"; exit 1; }
echo "ALL DONE $p $(date +%T)"

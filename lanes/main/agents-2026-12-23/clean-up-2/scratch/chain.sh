#!/bin/bash
# chain.sh: official build of the modules in mods.txt, then the search for clashes, then all in one import with the axioms
cd "$(dirname "$0")"; T=../../tools
bash $T/build.sh "$PWD/build2.log" "$(tr '\n' ' ' < mods.txt)" </dev/null > build2-tail.txt 2>&1
bash ./lrun.sh --run Scan.lean mods.txt scan.txt > scan.log 2>&1
bash ./lrun.sh All.lean > All.log 2>&1
echo done > chain-done.txt

#!/bin/bash
# Lean in the WSL of the Windows machine (192.168.0.115): checks of single modules, one at a time for all agents, at most 9 GB.
#   wsl.sh check FILE.lean [seconds]   checks the file there; if it has no error, its compiled form is kept for later checks of files that import it
#   wsl.sh sync                        sends our compiled modules RoadWeakBase* that are new here since the last sync (or since 24 December, 22:57)
# The compiled modules there (/root/lu-lib) are a copy: all that RoadWeakBase* imports, 24 December, 22:57. A result here is a check, not an official build.
H=joe@192.168.0.115; W='wsl.exe -d archlinux -e bash'; q() { tr -d '\000\r' | grep -v '^\*\* '; }
c=$1; shift
case $c in
 check) f=$1; n=$(basename "$f" .lean); [ -r "$f" ] || { echo "no file $f"; exit 1; }
   scp -q -o BatchMode=yes "$f" $H:lu-$n.lean 2>&1 | q
   ssh -o BatchMode=yes $H "$W /root/lu-check.sh $n ${2:-300}" 2>&1 | q | grep -v linter | head -c 7000;;
 sync) t=/home/other/.cache/lu-wsl-sync; mkdir -p $t; [ -e $t/stamp ] || touch -d '2026-12-24 22:57' $t/stamp; touch $t/now
   cd "$(dirname "$0")"/../../../../lean/.lake/build/lib/lean && find LogicUnity -name 'RoadWeakBase*.olean' -newer $t/stamp > $t/list && n=$(wc -l < $t/list) && [ $n -gt 0 ] || { echo "nothing new"; exit; }
   tar cf - -T $t/list | zstd -q -f -o $t/new.tar.zst && scp -q -o BatchMode=yes $t/new.tar.zst $H:lu-new.tar.zst 2>&1 | q
   ssh -o BatchMode=yes $H "$W /root/lu-sync.sh" 2>&1 | q | tee $t/log; grep -q 'EXIT 0' $t/log && mv $t/now $t/stamp && echo "$n modules sent";;
 *) sed -n 2,7p "$0";;
esac

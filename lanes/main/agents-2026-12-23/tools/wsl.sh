#!/bin/bash
# Lean in the WSL of the Windows machine (192.168.0.115): checks of single modules, one at a time for all agents, at most 9 GB.
#   wsl.sh check FILE.lean [seconds]   checks the file there; if it has no error, its compiled form is kept for later checks of files that import it
# The compiled modules there are a copy from the T14 (tools/wsl.sh does not build). A result here is a check, not an official build.
H=joe@192.168.0.115; W='wsl.exe -d archlinux -e bash'; q() { tr -d '\000\r' | grep -v '^\*\* '; }
c=$1; shift
case $c in
 check) f=$1; n=$(basename "$f" .lean); [ -r "$f" ] || { echo "no file $f"; exit 1; }
   scp -q -o BatchMode=yes "$f" $H:lu-$n.lean 2>&1 | q
   ssh -o BatchMode=yes $H "$W /root/lu-check.sh $n ${2:-300}" 2>&1 | q | grep -v linter | head -c 7000;;
 *) sed -n 2,6p "$0";;
esac

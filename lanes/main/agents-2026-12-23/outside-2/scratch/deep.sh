#!/bin/bash
# one process per tape, each with its own time limit; $1 = depth, $2 = seconds
export LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path)
ulimit -v 32000000
: > deep$1.txt
while read -r l; do
  echo "$l" | timeout $2 lean +leanprover/lean4:v4.32.0-rc1 --run Pass.lean $1 > one.txt 2>/dev/null; e=$?
  if [ $e = 0 ]; then cat one.txt >> deep$1.txt; else echo "exit$e $l" >> deep$1.txt; fi
done < last.in
echo finished >> deep$1.txt

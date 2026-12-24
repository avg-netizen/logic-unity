#!/bin/bash
# after runall.sh: the two families that failed or were missing there
cd "$(dirname "$0")"
while ! grep -q "^finished" runall.log; do sleep 5; done
for n in large der; do echo "== $n"; LIM=900 RL=125 python3 anyb.py $n 2>&1 | tail -6 | cut -c1-700; done
echo finished

#!/bin/bash
# all families, one after the other
cd "$(dirname "$0")"
for n in eps feedTwo one ups bad0 bad1 bad2 bad3 no2 no2b no2c; do echo "== $n"; LIM=900 RL=125 python3 anyb.py $n 2>&1 | cut -c1-700; done
echo finished

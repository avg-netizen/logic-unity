#!/bin/bash
# run.sh "<seed> <number> <longest word> <rows>" ...: the relation of the note on random recognized tapes
for a in "$@"; do set -- $a; OUT=tmp/t$1$ABL. python3 star.py $a; OUT=tmp/t$1$ABL. ./incl3 | grep -v 'LARGER\|terms without'| sed 's/; terms.*//'; done

#!/bin/bash
# checklib.sh <Name>: check a file here against the official build; writes only <Name>.log
S=$(pwd); export LEAN_PATH=/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean:/home/other/.cache/logic-unity-olean-mirror
timeout 200 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $S/$1.lean > $S/$1.log 2>&1; c=$?
head -c 9000 $S/$1.log; echo "$1 EXIT $c"

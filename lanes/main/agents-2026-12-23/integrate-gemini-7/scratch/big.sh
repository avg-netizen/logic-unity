#!/bin/bash
# big.sh NAME: checks one module of lean/ with lean itself (no lake, no output files), through guard.sh and bigrun.sh (limit 16 GB)
cd "$(dirname "$0")"; T=$(cd ../../tools && pwd); B=$(cd ../../../../../lean && pwd)
P=$(grep -o 'LEAN_PATH=[^ ]*' build-g.log | tail -1); export "$P"
cd $B && $T/guard.sh $T/bigrun.sh /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 LogicUnity/CrossRepo/$1.lean > $OLDPWD/big-$1.log 2>&1; echo "$1 EXIT $?" >> $OLDPWD/big-$1.log

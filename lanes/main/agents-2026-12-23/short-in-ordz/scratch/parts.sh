#!/bin/bash
# parts.sh IN OUT SECONDS: NearPart on all lines of IN; starts it again after every six slow parts
export LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path); [ -e $2 ] || : > $2
while :; do n=$(wc -l < $2); lean --run NearPart.lean $1 $n $3 >> $2 2>$2.err; c=$?; [ $c = 3 ] || break; done; echo "exit $c, $(wc -l < $2) lines"

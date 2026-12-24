#!/bin/bash
# all.sh LOG: official build of all modules in others.txt
S=$(cd "$(dirname "$0")" && pwd)
bash $S/../../tools/build.sh "$1" "$(tr '\n' ' ' < $S/others.txt)"

#!/bin/bash
# all.sh LOG: official build of all modules in mods.txt
S=$(cd "$(dirname "$0")" && pwd)
bash $S/../../tools/build.sh "$1" "$(tr '\n' ' ' < $S/mods.txt)"

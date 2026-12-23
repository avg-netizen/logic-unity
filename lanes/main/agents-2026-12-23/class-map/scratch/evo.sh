#!/bin/bash
export LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path); ulimit -v 34000000
timeout $(($1+200)) lean +leanprover/lean4:v4.32.0-rc1 --run Evo2.lean $1 $2 $3 $4 $5 > evo-$2.out 2>&1

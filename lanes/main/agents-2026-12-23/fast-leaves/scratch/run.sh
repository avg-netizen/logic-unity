#!/bin/bash
# run.sh File args: interpreter run in this folder
S=$(pwd); M=/home/other/.cache/logic-unity-olean-mirror; A=$(basename "$(dirname "$S")"); mkdir -p $M/agents/$A
export LEAN_PATH=$M/agents/$A:$M/scratch:$M
f=$1; shift; timeout ${T:-110} /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run $f.lean "$@" 2>&1 | grep -v '^/home.*linter'; echo EXIT ${PIPESTATUS[0]}

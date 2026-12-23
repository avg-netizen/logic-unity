#!/bin/bash
# try.sh Name: checks Name.lean here against the private copy of the build outputs
export LEAN_PATH=/tmp/claude-1002/s/862958720427/scratchpad/ol:$(cat $HOME/.cache/logic-unity-tape-path)
cd "$(dirname "$0")"; s=$(date +%s); /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 $1.lean 2>&1 | cut -c1-${W:-900} | head -${N:-80}; echo "$(( $(date +%s)-s )) s"

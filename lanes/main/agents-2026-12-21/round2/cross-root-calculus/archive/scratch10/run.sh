#!/bin/sh
# usage: run.sh File.lean   (one Lean process at a time)
cd /home/other/storage/projects/palace2/projects/logic-unity/lean
LEAN_PATH=$(cat ../lanes/main/agents-2026-12-21/leanpath.txt) timeout 1500 lean ../lanes/main/agents-2026-12-21/round2/cross-root-calculus/scratch10/$1 2>&1 | head -${2:-80}

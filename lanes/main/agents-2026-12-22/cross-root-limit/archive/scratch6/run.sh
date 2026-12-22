#!/bin/sh
cd /home/other/storage/projects/palace2/projects/logic-unity/lean
LEAN_PATH=$(cat ../lanes/main/agents-2026-12-21/leanpath.txt) timeout 1500 lean ../lanes/main/agents-2026-12-22/cross-root-limit/scratch6/$1 2>&1 | head -${2:-80}

#!/bin/bash
cd "$(dirname "$0")"; LEAN_PATH=$(cat ~/.cache/logic-unity-tape-path) prlimit --as=$((24*1024*1024*1024)) lean --run P1.lean "$@"

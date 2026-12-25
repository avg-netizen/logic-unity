#!/bin/bash
# checks the given files in order, prints errors
cd "$(dirname "$0")"
for f in "$@"; do bash chk.sh $f 3000 >/dev/null 2>&1; echo "== $f"; grep -A40 "error" log/$f.log | cut -c1-260 | head -140; tail -5 log/$f.log; done

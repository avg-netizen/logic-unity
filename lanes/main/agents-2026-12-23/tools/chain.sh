#!/bin/bash
# chain.sh A B C: check in order, stop at the first failure
D=$(cd "$(dirname "$0")" && pwd)
for m in "$@"; do o=$($D/check.sh $m 300 4000 | cut -c1-300 | head -70); echo "$o"; grep -q "EXIT 0" <<<"$o" || break; done; date +%T

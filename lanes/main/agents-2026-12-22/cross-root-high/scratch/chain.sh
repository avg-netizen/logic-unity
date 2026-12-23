#!/bin/bash
# check in order, stop at the first failure
for m in "$@"; do o=$(./check.sh $m 300 4000 | cut -c1-300 | head -70); echo "$o"; grep -q "EXIT 0" <<<"$o" || break; done; date +%T

#!/bin/bash
# run.sh <Name>...: check in this order, stop at the first failure
cd "$(dirname "$0")"
for m in "$@"; do bash chk.sh RoadWeakBaseRac$m 1500 7000 > run.out; cat run.out; grep -q "EXIT 0" run.out || exit 1; done

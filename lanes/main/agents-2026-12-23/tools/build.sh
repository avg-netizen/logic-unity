#!/bin/bash
# build.sh <log file> <full module names in one string>: one official lake build at a time for all agents
D=$(cd "$(dirname "$0")" && pwd); log=$(realpath -m "$1"); shift
exec 9>/home/other/.cache/logic-unity-lake.lock; flock 9
until [ $(awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo) -ge ${OUR_MIN_GB:-10} ]; do sleep 3; done  # the machine is shared: wait for 10 GB
$D/runlake.sh "$*" 6000000 > "$log" 2>&1 9>&-
grep -n "error\|Build completed\|WATCHDOG\|EXIT" "$log" | tail -8

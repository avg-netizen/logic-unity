#!/bin/bash
# waits until at least 10 GB are available (at most $1 s), then exit 0
for i in $(seq 1 $(( ${1:-200} / 5 ))); do a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); [ "$a" -ge 10 ] && { echo "available: $a GB"; exit 0; }; sleep 5; done; echo "available: only $a GB"; exit 1

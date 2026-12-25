#!/bin/bash
# waits until MemAvailable is at least 8 GB, then runs the command; gives up after 8 minutes
for i in $(seq 48); do
  a=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  [ "$a" -ge 8388608 ] && exec "$@"
  sleep 10
done
echo "memok: less than 8 GB for 8 minutes, not run"; exit 9

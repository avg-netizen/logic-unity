#!/bin/bash
# guard3.sh COMMAND...: copy of tools/guard.sh for the replay workers, with other limits (starts with 18 GB available, stops its own command below 10 GB, exit 75; waits while tools/PAUSE exists),
# but without the lock that allows one run at a time: a replay needs about 0.2 GB. The shared guard is not changed.
av() { awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo; }
until [ ! -e "$(dirname "$0")/../../tools/PAUSE" ] && [ "$(av)" -ge 18 ]; do sleep 3; done
setsid "$@" & p=$!; trap 'kill -- -$p 2>/dev/null; exit 143' TERM INT HUP
while kill -0 $p 2>/dev/null; do [ "$(av)" -lt 10 ] && { echo "guard3: stopped, $(av) GB available" >&2; kill -- -$p; wait $p; exit 75; }; sleep 0.5; done
wait $p

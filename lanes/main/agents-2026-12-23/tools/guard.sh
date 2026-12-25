#!/bin/bash
# guard.sh COMMAND...: one Lean run of ours at a time on the main machine. Starts with 18 GB available; stops its own command, and nothing else,
# when less than 8 GB are available (exit 75: run it on the T14 with t14.sh, or again later). While tools/PAUSE exists it waits.
exec 7>/home/other/.cache/logic-unity-ours.lock; flock 7
av() { awk '/^MemAvailable/{print int($2/1048576)}' /proc/meminfo; }
until [ ! -e "$(dirname "$0")/PAUSE" ] && [ "$(av)" -ge ${OUR_MIN_GB:-18} ]; do sleep 3; done
setsid "$@" 7>&- & p=$!; trap 'kill -- -$p 2>/dev/null; exit 143' TERM INT HUP
while kill -0 $p 2>/dev/null; do [ "$(av)" -lt 8 ] && { echo "guard: stopped, $(av) GB available on this machine; use t14.sh" >&2; kill -- -$p; wait $p; exit 75; }; sleep 1; done
wait $p

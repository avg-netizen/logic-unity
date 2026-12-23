#!/bin/bash
# bigrun.sh COMMAND...: for a run that may need more than 6 GB. One at a time for all agents (it waits for the lock); it stops its own command, and nothing
# else, when the command passes 16 GB or less than 6 GB of memory is available on the machine. Exit code 75: stopped for memory.
exec 9>/home/other/.cache/logic-unity-bigrun.lock; flock 9
setsid "$@" 9>&- & p=$!
trap 'kill -- -$p 2>/dev/null' INT TERM
peak=0
while kill -0 $p 2>/dev/null; do
  r=$(ps -o rss= --sid $p 2>/dev/null | awk '{s+=$1} END{print int(s/1024)}'); a=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)
  [ "${r:-0}" -gt $peak ] && peak=$r
  if [ "${r:-0}" -gt 16000 ] || [ "$a" -lt 6000 ]; then echo "bigrun: stopped at $r MB, $a MB available" >&2; kill -- -$p; wait $p; exit 75; fi
  sleep 2
done
wait $p; c=$?; echo "bigrun: exit $c, peak $peak MB" >&2; exit $c

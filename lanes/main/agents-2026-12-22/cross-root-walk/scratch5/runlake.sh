#!/bin/bash
# `lake build <module>` with a watchdog on the anonymous memory of every descendant process.
# Usage: runlake.sh <Module> [limit kB].  Prints the peak over all descendants.
LIMIT_KB=${2:-1800000}
cd /home/other/storage/projects/palace2/projects/logic-unity/lean || exit 1
lake build "$1" &
pid=$!
peak=0
desc() { local c; for c in $(pgrep -P "$1"); do echo "$c"; desc "$c"; done; }
while kill -0 $pid 2>/dev/null; do
  for p in $(desc $pid); do
    rss=$(awk '/RssAnon/ {print $2}' /proc/$p/status 2>/dev/null)
    if [ -n "$rss" ]; then
      [ "$rss" -gt "$peak" ] && peak=$rss
      if [ "$rss" -gt "$LIMIT_KB" ]; then
        echo "WATCHDOG: process $p anonymous memory $rss kB, above $LIMIT_KB kB; stopped"
        kill $p 2>/dev/null
      fi
    fi
  done
  sleep 0.5
done
wait $pid
echo "EXIT $? ; PEAK anonymous memory of a descendant: $peak kB"

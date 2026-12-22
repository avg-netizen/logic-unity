#!/bin/bash
# Run one `lean` check with a memory watchdog: the process is stopped if its resident memory
# passes LIMIT_KB (default 1.8 GB).  Usage: runlean.sh <file.lean> [timeout seconds]
LIMIT_KB=${LIMIT_KB:-1800000}
cd /home/other/storage/projects/palace2/projects/logic-unity/lean || exit 1
export LEAN_PATH=$(cat ../lanes/main/agents-2026-12-21/leanpath.txt)
timeout "${2:-900}" lean "$1" &
pid=$!
while kill -0 $pid 2>/dev/null; do
  for p in $pid $(pgrep -P $pid); do
    rss=$(awk '/RssAnon/ {print $2}' /proc/$p/status 2>/dev/null)
    if [ -n "$rss" ] && [ "$rss" -gt "$LIMIT_KB" ]; then
      echo "WATCHDOG: process $p anonymous memory $rss kB, above $LIMIT_KB kB; stopped"
      kill $p $pid 2>/dev/null
    fi
  done
  sleep 1
done
wait $pid

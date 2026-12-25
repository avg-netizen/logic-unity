#!/bin/bash
# one.sh LIMIT COMMAND...: runs the command; stops it (exit 76) when its anonymous memory passes LIMIT MB; writes the peak to peak.txt
W=$(dirname "$0"); l=$1; shift; "$@" & p=$!; k=0
while kill -0 $p 2>/dev/null; do r=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null); [ "${r:-0}" -gt $k ] && k=$r
 [ "${r:-0}" -gt $l ] && { kill $p; wait $p; echo $k > $W/peak.txt; exit 76; }; sleep 0.25; done
wait $p; c=$?; echo $k > $W/peak.txt; exit $c

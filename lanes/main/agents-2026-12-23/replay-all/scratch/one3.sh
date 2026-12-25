#!/bin/bash
# one3.sh FOLDER LIMIT COMMAND...: runs the command; stops it (exit 76) when its anonymous memory passes LIMIT MB; writes the peak to FOLDER/peak.txt
W=$1; l=$2; shift 2; "$@" & p=$!; k=0
while kill -0 $p 2>/dev/null; do r=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null); [ "${r:-0}" -gt $k ] && k=$r
 [ "${r:-0}" -gt $l ] && { kill $p; wait $p; echo $k > $W/peak.txt; exit 76; }; sleep 0.25; done
wait $p; c=$?; echo $k > $W/peak.txt; exit $c

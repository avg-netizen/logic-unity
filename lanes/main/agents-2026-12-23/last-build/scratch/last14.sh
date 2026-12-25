#!/bin/bash
# last14.sh: the last full build on the T14, only if the main machine has no memory for last.sh (needs: `prep.sh write` was run here; nothing else is running there for long).
#   last14.sh start   sends the committed files of lean/, the six root files written by prep.sh (not committed yet) and the lists; starts the run there and waits for its end: run it in the background.
#                     Its connection keeps the login on the T14 open. Without any login of `other` the system there ends the run; then start again, what was built stays.
#   last14.sh state   shows how far it is
#   last14.sh fetch   copies state.txt, scan.log, All.log and the end of build.log here
# Limit there: 19 GB for all of lean.slice (memory above that: the run is ended by the system, and state.txt has no END line).
cd "$(dirname "$0")"; H=other@192.168.0.157; O="-F /dev/null -o BatchMode=yes -o ConnectTimeout=8"; X=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
case $1 in
 start) bash ../../tools/t14.sh sync || exit 1
   ssh $O $H '[ "$(cat /sys/class/power_supply/AC*/online)" = 1 ] && mkdir -p ~/lean-logs/last-build' || { echo "NOT STARTED: T14 not reachable or not on mains"; exit 75; }
   scp -q -p $O $(sed "s#^LogicUnity.CrossRepo.#$X/#; s#\$#.lean#" mods.txt) $H:$X/ && scp -q $O r14.sh mods.txt own.txt Scan.lean All.lean $H:lean-logs/last-build/ || { echo "NOT STARTED: copy failed"; exit 1; }
   ssh $O -o ServerAliveInterval=30 $H 'systemctl --user set-property --runtime lean.slice MemoryMax=19G MemorySwapMax=2G; systemd-run --user --unit=last-build --collect --wait --slice=lean.slice -p Nice=19 -E LEAN_NUM_THREADS=5 -E PATH=$HOME/.elan/bin:/usr/bin bash $HOME/lean-logs/last-build/r14.sh';;
 state) ssh $O $H 'cat ~/lean-logs/last-build/state.txt; systemctl --user is-active last-build; tail -1 ~/lean-logs/last-build/build.log | cut -c1-200';;
 fetch) scp -q $O "$H:lean-logs/last-build/{state.txt,scan.log,All.log}" . && ssh $O $H 'grep -n "error\|declaration uses\|Build completed" ~/lean-logs/last-build/build.log | tail -20' > build-tail.txt; cat state.txt;;
 *) sed -n 2,7p "$0";;
esac

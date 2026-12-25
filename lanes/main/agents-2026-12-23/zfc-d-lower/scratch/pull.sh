#!/bin/bash
# go2.sh: lake build of GeminiTrackAInvPullback with one thread, then leanchecker
export LEAN_NUM_THREADS=1; cd /home/other/storage/projects/palace2/projects/logic-unity/lean
/home/other/.elan/bin/lake build --old --no-ansi LogicUnity.CrossRepo.GeminiTrackAInvPullback > ~/lean-logs/pull/build.log 2>&1; echo "BUILD $?"; tail -1 ~/lean-logs/pull/build.log
cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak
/home/other/.elan/bin/lake env leanchecker LogicUnity.CrossRepo.GeminiTrackAInvPullback; echo "LEANCHECKER $?"
cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak

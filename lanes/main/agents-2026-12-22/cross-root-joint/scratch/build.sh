#!/bin/bash
cd "$(dirname "$0")/.."
timeout 580 scratch/runlake.sh LogicUnity.CrossRepo.RoadCrossRootJointWide 3000000 > build-full.log 2>&1
grep -n '^error\|error: \|WATCHDOG\|^EXIT\|Build completed' build-full.log | cut -c1-300 | head
grep -n 'warning.*RootJoint' build-full.log | cut -c1-200
grep -E 'RootJoint[A-Za-z]* \([0-9.]+m?s\)' build-full.log
grep -q '^EXIT 0' build-full.log

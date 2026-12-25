#!/bin/bash
# run.sh NAME: copy the module into the library, build it with build.sh, show its messages (form of lane F)
cd "$(dirname "$0")"; mkdir -p log
cp $1.lean ../../../../../lean/LogicUnity/CrossRepo/ && ../../tools/build.sh log/$1.log "LogicUnity.CrossRepo.$1"
awk -v n="$1" '/^(error|warning|info|⚠|✖|ℹ|✔)/{p=index($0,n)>0} p && !/^trace/' log/$1.log | head -c ${2:-7000}

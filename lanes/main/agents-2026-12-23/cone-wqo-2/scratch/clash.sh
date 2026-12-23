#!/bin/bash
# clash.sh files…: names declared in my files and also in a library module
ext(){ grep -hoE "^(noncomputable |private |protected |@\[[a-z]+\] )*(theorem|def|abbrev|structure|inductive|lemma) +[^ :({\[]+" "$@" | awk '{print $NF}' | sort -u; }
comm -12 <(ext "$@") <(ext $(ls ../../../../../lean/LogicUnity/CrossRepo/RoadCrossRoot*.lean | grep -v OpsLift))

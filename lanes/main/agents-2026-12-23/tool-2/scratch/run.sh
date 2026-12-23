#!/bin/bash
# run.sh File.lean args...: run a script here with the official library
S=$(cd "$(dirname "$0")" && pwd); P=$(cd $S/../../../../../lean && lake env printenv LEAN_PATH 2>/dev/null)
cd $S; LEAN_PATH=$P timeout ${T:-110} lean +leanprover/lean4:v4.32.0-rc1 --run "$@"

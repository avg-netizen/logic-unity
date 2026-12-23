#!/bin/bash
# dump.sh: writes tests/*.txt from the definitions in the modules
D=$(cd "$(dirname "$0")" && pwd); cd $D/../../../../../lean && lake env lean --run $D/Dump.lean $D/../tests 2>&1 | grep -v "local changes"

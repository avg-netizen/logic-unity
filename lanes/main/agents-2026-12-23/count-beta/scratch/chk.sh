#!/bin/bash
# chk.sh: copies BetaModels.lean to the sandbox on the T14 and compiles it there, with the modules of lane D's folder N
H=other@192.168.0.157; S="ssh -F /dev/null -o BatchMode=yes -o ConnectTimeout=8 $H"; D=$(dirname "$0")/..
scp -q -F /dev/null -o BatchMode=yes $D/outside/BetaModels.lean $H:outside/work/N/BetaModels.lean
$S 'cd ~/outside; tools/run.sh -t ${T:-280} $HOME/outside/tools/box32.sh N sh -c "LEAN_PATH=/w/N/out:\$OURS lean -o out/BetaModels.olean BetaModels.lean" 2>&1; echo EXIT $?' | head -c ${1:-6000}

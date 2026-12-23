#!/bin/bash
# install.sh <Name>...: copy checked scratch files Aud<Name>.lean to the library as RoadFiniteProofAud<Name>.lean
S=$(cd "$(dirname "$0")" && pwd); L=/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo
for n in "$@"; do sed 's/^import Aud/import LogicUnity.CrossRepo.RoadFiniteProofAud/' $S/Aud$n.lean > $L/RoadFiniteProofAud$n.lean; done

#!/bin/bash
# mk.sh OUT IMPORT body...: header, bodies, end
o=$1; i=$2; shift 2
{ echo "import LogicUnity.CrossRepo.$i"; cat hdr.txt; echo 'variable {Q : Pat}'; cat "$@"; echo; echo 'end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen'; } > $o.lean

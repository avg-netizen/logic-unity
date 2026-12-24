#!/bin/bash
# install.sh Module...: copy finished drafts to the library, with library imports
cd "$(dirname "$0")"
for m in "$@"; do sed -e 's/^import RoadWeakBaseFn\([fl]\)/import LogicUnity.CrossRepo.RoadWeakBaseFn\1/' -e '/^#print axioms/d' $m.lean > ../../../../../lean/LogicUnity/CrossRepo/$m.lean; done

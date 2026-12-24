#!/bin/bash
# install.sh Module...: copy finished drafts to the library, with library imports
cd "$(dirname "$0")"
for m in "$@"; do sed -e 's/^import RoadWeakBaseGtzHil/import LogicUnity.CrossRepo.RoadWeakBaseGtzHil/' -e '/^#print axioms/d' $m.lean > ../../../../../lean/LogicUnity/CrossRepo/$m.lean; done

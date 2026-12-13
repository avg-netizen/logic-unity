#!/usr/bin/env bash
# From the repository root, with existing dependencies and runs 1 and 2 compiled.
set -euo pipefail
cd lean
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
d=LogicUnity/Lanes/AstraA9
mkdir -p ".lake/build/lib/lean/$d"
for m in DeadCap StackAction StackMobile StackRead StackTail Repeated Bridges CopyStep CopyRead Receive Replica NodeTest Interrupted
do
  echo "Checking $m"
  lean -j3 "$d/$m.lean" -o ".lake/build/lib/lean/$d/$m.olean"
done

# Include earlier floor modules and check the target outside the lane namespace.
audit=$(mktemp --suffix=.lean)
{
  echo 'import LogicUnity.Lanes.AstraA9.Interrupted'
  echo 'import LogicUnity.Lanes.AstraA9.Bridges'
  sed -n '/^import Lean$/,$p' verification/i1/LaneAxiomAudit.lean |
    sed '/AstraA7\./d; s/AstraA8\./AstraA9./g'
  echo 'example : LogicUnity.Lanes.AstraA9.Repetition := LogicUnity.Lanes.AstraA9.repetition'
  echo 'example : LogicUnity.CrossRepo.RawMacroLeaves.Ranked LogicUnity.Lanes.AstraA.Named.bo := LogicUnity.Lanes.AstraA9.bo_ranked'
} > "$audit"
lean -j3 "$audit"

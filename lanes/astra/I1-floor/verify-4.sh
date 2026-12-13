#!/usr/bin/env bash
# From the repository root with previously compiled dependencies, including OrbitPanel.
set -euo pipefail
cd lean
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
d=LogicUnity/Lanes/AstraA9
mkdir -p ".lake/build/lib/lean/$d"
for m in Grammar Replay Gaps Single Double Children Opening Rules Closed Split Reduce BO Names Window Peel Witness Trees Rank
do
  echo "Checking Tape$m"
  lean -j3 "$d/Tape$m.lean" -o ".lake/build/lib/lean/$d/Tape$m.olean"
done
audit=$(mktemp --suffix=.lean)
{
  echo 'import LogicUnity.Lanes.AstraA9.TapeRank'
  echo 'import LogicUnity.Lanes.AstraA9.TapeWitness'
  sed -n '/^import Lean$/,$p' verification/i1/LaneAxiomAudit.lean |
    sed '/AstraA7\./d; s/AstraA8\./AstraA9.Tape/g'
  cat <<'LEAN'
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA9
open LogicUnity.CrossRepo.RawRelativeClosure LogicUnity.CrossRepo.RawMacroLeaves
example : ∀ X, Under (Stages.startTape 2) X → G₂ X := under_two
example : Ranked (Stages.startTape 2) := Tape.two_ranked
#print axioms under_two
#print axioms Tape.last_split
#print axioms Tape.all_trees
#print axioms Tape.two_ranked
LEAN
} > "$audit"
lean -j3 "$audit"

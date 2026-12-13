#!/usr/bin/env bash
# From the repository root with compiled dependencies and run 1 available.
set -euo pipefail
cd lean
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
d=LogicUnity/Lanes/AstraA9
mkdir -p ".lake/build/lib/lean/$d"
for m in Clauses Mirror RootTest Foundations Embedding Repetition Depth Occurrence Residual Recursion Fusion Saved Growth FixedRoot
do
  echo "Checking $m"
  lean -j3 "$d/$m.lean" -o ".lake/build/lib/lean/$d/$m.olean"
done

# Audit the imported A9 modules, including the ten from run 1.
audit=$(mktemp --suffix=.lean)
{
  echo 'import LogicUnity.Lanes.AstraA9.FixedRoot'
  sed -n '/^import Lean$/,$p' verification/i1/LaneAxiomAudit.lean |
    sed '/AstraA7\./d; s/AstraA8\./AstraA9./g'
} > "$audit"
lean -j3 "$audit"

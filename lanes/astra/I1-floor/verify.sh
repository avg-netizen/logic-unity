#!/usr/bin/env bash
# Run from the repository root with the existing Lean dependencies built.
set -eu
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA9
mkdir -p ".lake/build/lib/lean/$d"
for m in Grammar Replay Limits Copy Single Completion Cap Closed Shape Frontier
do
  echo "Checking $m"
  lean -o ".lake/build/lib/lean/$d/$m.olean" "$d/$m.lean"
done

# Select only the ten lane modules for the repository's ownership audit.
audit=$(mktemp --suffix=.lean)
{
  echo 'import LogicUnity.Lanes.AstraA9.Frontier'
  sed -n '/^import Lean$/,$p' verification/i1/LaneAxiomAudit.lean |
    sed '/AstraA7\./d; s/AstraA8\./AstraA9./g'
} > "$audit"
lean "$audit"

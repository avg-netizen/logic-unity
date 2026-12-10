#!/usr/bin/env bash
# Run from the repository root. Keep all new compilation products inside the lane.
set -eu
root="$(pwd -P)"
out="$root/lanes/astra/A-mixed/build"
mkdir -p "$out/LogicUnity/Lanes/AstraA5"
cd lean
for package in TrackA Lanes/AstraA Lanes/AstraA2 Lanes/AstraA3; do
  target="$out/LogicUnity/$package"
  if [[ ! -e "$target" ]]; then
    ln -s "$PWD/.lake/build/lib/lean/LogicUnity/$package" "$target"
  fi
done
paths=("$out" "$PWD/.lake/build/lib/lean")
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  paths+=("$lib")
done
paths+=("$root/../inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean" "$root/../inverse/logic-lineages/lean/.lake/build/lib/lean")
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
for name in "$@"; do
  case "$name" in *[!A-Za-z0-9_]*|'') exit 2;; esac
  file="LogicUnity/Lanes/AstraA5/$name"
  lean -o "$out/$file.olean" "$file.lean"
done

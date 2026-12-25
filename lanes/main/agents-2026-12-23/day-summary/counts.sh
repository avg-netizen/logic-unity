#!/bin/bash
# counts.sh: the numbers of SUMMARY.md, section 4. Reads git and the build record only.
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)" || exit 1
S='2026-12-23 22:09:00 -0600'; E="${1:-2026-12-24 22:10:00 -0600}"; H=$(git rev-list -1 --before="$E" HEAD)
B=$(git rev-list -1 --before="$S" "$H")
echo "base $(git log -1 --format='%h %ad' --date=iso "$B"); end $(git log -1 --format='%h %ad' --date=iso "$H")"
echo "commits: $(git rev-list --count "$B..$H" -- .)"
N=$(git diff --diff-filter=A --no-renames --name-only "$B" "$H" -- lean | grep '\.lean$' | sed 's|.*/||')
echo "new Lean files: $(echo "$N" | wc -l); Road* $(echo "$N" | grep -c '^Road'), Gemini* $(echo "$N" | grep -c '^Gemini'), Dot* $(echo "$N" | grep -c '^Dot'), others $(echo "$N" | grep -vcE '^(Road|Gemini|Dot)')"
echo "stops: $(git show "$H:./lanes/main/BLOCKED-OPUS56.md" | grep -cE '^\| (2[3-9]|[3-9][0-9]) \|') rows from 23 on"
echo "last full build:"; cat lanes/main/agents-2026-12-23/unprovable-rest/scratch/build-tail.txt | grep -E 'Build completed|EXIT' | tail -2

#!/bin/bash
# Build one CrossRepo module and print only that module's own diagnostics.
# usage: lanes/main/lb.sh ModuleName [max_lines]
cd "$(dirname "$0")/../../lean" || exit 1
lake build LogicUnity.CrossRepo.$1 2>&1 | awk -v m="$1" '
  /^(error|warning|info): / { show = (index($0, "CrossRepo/" m ".lean") > 0) }
  /^(✔|⚠|✖|ℹ) / { show = 0 }
  /^error: build failed|^Build completed|^Some required/ { print; next }
  show { print }' | grep -v "^$\|linter\|binding can be\|not explicitly referenced" | head -${2:-120}

#!/bin/bash
# t14-replay.sh, inside the sandbox of t14-box.sh: replay by the kernel of all modules of the project, one at a time. One line for each: module, exit code, output.
export LEAN_PATH=$(lake env printenv LEAN_PATH); s=$SECONDS; n=0; bad=0
for x in $(cd .lake/build/lib/lean && find . -name '*.olean' | LC_ALL=C sort | sed 's|^\./||; s|\.olean$||; s|/|.|g'); do
  o=$(leanchecker "$x" 2>&1); e=$?; echo "$x $e $(echo "$o" | head -c 300 | tr '\n' ' ')"; n=$((n+1)); [ $e = 0 ] || bad=$((bad+1))
done
echo "replayed $n modules, $bad not passed, $((SECONDS-s)) s"

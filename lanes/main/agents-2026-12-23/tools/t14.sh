#!/bin/bash
# Lean on the T14 (a second computer, 192.168.0.157) in place of the main machine. The project lies there at the same path.
#   t14.sh push FILE.lean...        copies module files into lean/LogicUnity/CrossRepo on the T14 (drafts too; nothing here changes)
#   t14.sh check NAME [seconds]     checks one pushed module there, without writing compiled output; its imports must be built
#   t14.sh build NAME...            lake build --old there (rebuilds only changed files), one at a time for all agents; short names, for example RoadWeakBaseCovUpKeep
#   t14.sh axioms NAME THEOREM...   prints the axioms of theorems of a built module
#   t14.sh sync                     sends all committed files of lean/ (HEAD) that differ there
# All runs there share 19 GB, run at low priority and only on mains power. Sources are committed here, never there.
H=other@192.168.0.157; S="ssh -F /dev/null -o BatchMode=yes -o ConnectTimeout=8 $H"
R=/home/other/storage/projects/palace2/projects/logic-unity; X=$R/lean/LogicUnity/CrossRepo; c=$1; shift
I=/home/other/storage/projects/palace2/projects/inverse; LP=$R/lean/.lake/build/lib/lean:$I/logic-lineages/lean/.lake/build/lib/lean:$I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do LP=$LP:$I/alexander-thesis-3-1-1-lean/.lake/packages/$p/.lake/build/lib/lean; done
unit='[ "$(cat /sys/class/power_supply/AC*/online)" = 1 ] || { echo "T14 is not on mains"; exit 75; }; until grep -q "^EXIT" ~/lean-logs/cov1.log; do sleep 2; done; systemctl --user set-property --runtime lean.slice MemoryMax=19G MemorySwapMax=2G; run() { systemd-run --user --pipe --wait --collect --quiet --slice=lean.slice -p Nice=19 -p WorkingDirectory='$R'/lean -E LEAN_NUM_THREADS=5 -E PATH=$HOME/.elan/bin:/usr/bin "$@"; }; '
case $c in
 push) for f in "$@"; do [ -r "$f" ] || { echo "no file $f"; exit 1; }; done; scp -q -p -F /dev/null -o BatchMode=yes "$@" $H:$X/ && echo "pushed $#";;
 check) $S "$unit run timeout ${2:-300} env LEAN_PATH=$LP /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 LogicUnity/CrossRepo/$1.lean 2>&1 | grep -v '^\$\|linter' | head -c 7000; echo \"$1 EXIT \${PIPESTATUS[0]}\"";;
 build) m=; for n in "$@"; do m="$m LogicUnity.CrossRepo.${n#LogicUnity.CrossRepo.}"; done
   $S "$unit mkdir -p ~/lean-logs; exec 9>~/lean-logs/lake.lock; flock 9; l=~/lean-logs/build-\$(date +%H%M%S).log; run /home/other/.elan/bin/lake build --old --no-ansi $m > \$l 2>&1; e=\$?; grep -nE 'error|declaration uses|Build completed' \$l | cut -c1-600 | tail -25; grep -q 'Build completed successfully' \$l || echo 'NOT BUILT'; echo \"EXIT \$e, log on the T14: \$l\"";;
 axioms) n=$1; shift; t=$(printf '#print axioms %s\n' "$@"); $S "$unit f=\$(mktemp /tmp/axXXXX.lean); cat > \$f <<'E'
import LogicUnity.CrossRepo.$n
$t
E
run /home/other/.elan/bin/lake env lean \$f; rm \$f";;
 sync) cd $R && git archive --format=tar HEAD lean | zstd -3 | $S "mkdir -p ~/t14-stage && zstd -d | tar x -C ~/t14-stage && rsync -rc --info=stats1 ~/t14-stage/lean/ $R/lean/ | grep -E 'files transferred'";;
 *) sed -n 2,8p "$0";;
esac

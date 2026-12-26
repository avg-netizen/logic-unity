#!/bin/bash
# check.sh <empty directory outside the repository> <tables of slim-closure (oleans.txt)> [project directory]: a copy of the project there, built from nothing; then
# comparison of all constants with the library, printed types and axioms of the end theorems on both sides, search for sorry, replay by the kernel.
H=$(cd "$(dirname "$0")" && pwd); W=$(realpath -m "$1"); T=$(realpath "$2"); L=$HOME/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin; G=$H/../tools/guard.sh; U=$H/../../../../lean; D=$(realpath "${3:-$H/project}")
[ "$BUILT" ] || {   # BUILT=1: the copy is there and built (for example on the T14)
[ -e "$W/p" ] && { echo "$W/p exists"; exit 1; }
mkdir -p "$W/p/.lake" && tar -C "$D" --exclude=.lake -cf - . | tar -C "$W/p" -xf - && ln -s "$(realpath "$U/.lake/packages")" "$W/p/.lake/packages"
bash "$H/fresh.sh" "$W/p" "$W/build.log" "${THREADS:-4}" || exit 1; }
Q=; for p in "$U"/.lake/packages/*; do Q=$Q:$(realpath "$p")/.lake/build/lib/lean; done
I=$U/../../inverse; new=$W/p/.lake/build/lib/lean$Q; old=$U/.lake/build/lib/lean:$I/logic-lineages/lean/.lake/build/lib/lean:$I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean$Q
find "$W/p/.lake/build/lib/lean" -name '*.olean' | sort > "$W/new.txt"
LEAN_PATH=$new "$G" "$L/lean" --run "$H/compare.lean" "$W/new.txt" "$T/oleans.txt" | tee "$W/compare.txt" | cut -c1-600
names=$(grep -v '^#\|^file' "$D/../targets.txt"); parts='LogicUnity.Romega.Results LogicUnity.CoreTwo.Results LogicUnity.Strength.Results LogicUnity.OrderThree.Results'; full=; [ -e "$D/LogicUnity/CrossRepo/RoadCompensOnePlainProof.lean" ] && full=1 && parts="$parts LogicUnity.CompensOne.Results"
{ echo 'set_option pp.all true'; for n in $names; do echo "#check @$n"; done; for n in $parts; do echo "#print $n"; done; } > "$W/types.body"
imp='import LogicUnity.CrossRepo.RoadRomegaPlainProof\nimport LogicUnity.CrossRepo.RoadCoreTwoPlainProof\nimport LogicUnity.CrossRepo.RoadCoreTwoPlainCount\nimport LogicUnity.CrossRepo.RoadOrderThreePlainProof\n'; [ $full ] && imp="${imp}import LogicUnity.CrossRepo.RoadCompensOnePlainProof\n"
{ printf "$imp"; cat "$W/types.body"; } > "$W/types.lean"
LEAN_PATH=$new "$G" "$L/lean" "$W/types.lean" > "$W/types-new.txt"; LEAN_PATH=$old "$G" "$L/lean" "$W/types.lean" > "$W/types-old.txt"
echo "printed types: $(grep -c . "$W/types-new.txt") lines, errors $(grep -c error "$W/types-new.txt" "$W/types-old.txt" | tr '\n' ' ')"; cmp "$W/types-new.txt" "$W/types-old.txt" && echo 'printed types: the same'
{ printf "$imp"; [ $full ] || { printf 'import Selected.Strength\nimport Selected.OrderThree\n'; names="$names LogicUnity.Strength.strength_without_twoRows LogicUnity.OrderThree.orderThree_without_wallsEnumerated_wallLaw"; }; for n in $names; do echo "#print axioms $n"; done; } > "$W/ax.lean"
LEAN_PATH=$new "$G" "$L/lean" "$W/ax.lean" > "$W/ax.txt"; sed "s/^'[^']*'//" "$W/ax.txt" | sort | uniq -c
echo "sorry, native_decide or axiom in the sources: $(grep -rnE '\bsorry\b|native_decide|^\s*axiom ' "$W/p" --include='*.lean' --exclude-dir=.lake | wc -l)"
grep -rnE '\bsorry\b|native_decide|^\s*axiom ' "$W/p" --include='*.lean' --exclude-dir=.lake | head -5 | cut -c1-200
[ "$NOREPLAY" ] && exit
s=$(date +%s); m=$(sed "s|^$W/p/.lake/build/lib/lean/||; s|\.olean$||; s|/|.|g" "$W/new.txt")
bad=0; : > "$W/replay.txt"     # one module at a time: all together need more than 20 GB
for x in $m; do while [ $(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo) -lt ${MARGIN:-14} ]; do sleep 20; done; LEAN_PATH=$new "$G" "$L/leanchecker" "$x" > "$W/one.txt" 2>&1; e=$?; echo "$x $e $(head -c 300 "$W/one.txt" | tr '\n' ' ')" >> "$W/replay.txt"; [ $e = 0 ] || bad=$((bad+1)); done
echo "replay by the kernel: $(grep -c . "$W/replay.txt") modules, $bad not passed, $(( $(date +%s)-s )) s"

#!/bin/bash
# make.sh <directory for tables> [project directory, project or full/project]: makes the project again from the present library (sources and compiled files). Then build.sh or check.sh.
H=$(cd "$(dirname "$0")" && pwd); T=$(realpath -m "$1"); D=$(realpath -m "${2:-$H/project}"); mkdir -p "$T"; S=$H/../slim-closure/scratch; U=$(realpath "$H/../../../../lean"); L=$HOME/.elan/toolchains/$(sed 's|/|--|; s|:|---|' "$U/lean-toolchain")/bin/lean
for p in "$U"/.lake/packages/*; do Q=$Q:$(realpath "$p")/.lake/build/lib/lean; done; export LEAN_PATH=${Q#:}
python3 "$S/graph.py" "$T" && "$H/../tools/guard.sh" "$L" --run "$S/deps.lean" "$T/oleans.txt" "$T/deps.tsv" || exit 1
[ -s "$T/names.txt" ] || OUT="$T/names.txt" "$H/../tools/guard.sh" "$L" "$H/names.lean" || exit 1
python3 "$H/cut.py" "$T" "$T/names.txt" "$D" && python3 "$H/base.py" "$U" "$D"
mkdir -p "$D/.lake"; [ -e "$D/.lake/packages" ] || ln -s "$U/.lake/packages" "$D/.lake/packages"

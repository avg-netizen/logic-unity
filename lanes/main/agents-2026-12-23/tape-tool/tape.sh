#!/bin/bash
# tape.sh [--limit SECONDS] [--times] [--cover] [--both] TAPE [TAPE], or tape.sh --batch FILE: see README.md
# The search path of `lake env` is kept in a file (it costs more than a second); it is asked for again when the lake files are newer.
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/../../../../lean" && pwd) || exit 1
args=(); prev=
for a in "$@"; do
  if [[ $a == @* && $a != @/* ]]; then a="@$(pwd)/${a#@}"; elif [[ $prev == --batch && $a != /* ]]; then a="$(pwd)/$a"; fi
  args+=("$a"); prev=$a
done
C=${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path
if [ ! -s "$C" ] || [ "$L/lake-manifest.json" -nt "$C" ] || [ "$L/lakefile.toml" -nt "$C" ] || [ "$L/lean-toolchain" -nt "$C" ]; then
  p=$(cd "$L" && lake env printenv LEAN_PATH 2>/dev/null) && [ -n "$p" ] || { echo "lake env gives no LEAN_PATH" >&2; exit 3; }
  mkdir -p "$(dirname "$C")" && echo "$p" > "$C"
fi
LEAN_PATH=$(cat "$C")
export LEAN_PATH
cd "$L" && exec lean --run "$D/Tape.lean" "${args[@]}"

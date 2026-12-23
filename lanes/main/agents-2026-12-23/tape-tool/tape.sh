#!/bin/bash
# tape.sh [--limit SECONDS] [--times] [--cover] TAPE [TAPE]: see README.md
D=$(cd "$(dirname "$0")" && pwd)
args=(); for a in "$@"; do [[ $a == @* && $a != @/* ]] && a="@$(pwd)/${a#@}"; args+=("$a"); done
cd "$D/../../../../lean" || exit 1
exec lake env lean --run "$D/Tape.lean" "${args[@]}" 2> >(grep -v '^warning: .*has local changes$' >&2)

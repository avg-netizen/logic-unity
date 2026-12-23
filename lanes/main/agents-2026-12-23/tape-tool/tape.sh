#!/bin/bash
# tape.sh: questions about a tape; usage in README.md, or run it without arguments.
# This script finds the library and has the clock. The questions are answered by a process of their own (Tape.lean). A question that takes
# longer than --limit, or too much memory, is ended with that process; a new one answers the other questions, and the lines printed before are not repeated.
# The search path of `lake env` is kept in a file (it costs more than a second); it is asked for again when the lake files are newer.
D=$(cd "$(dirname "$0")" && pwd); L=$(cd "$D/../../../../lean" && pwd) || exit 1
args=(); prev=; export TAPE_MEMORY=6
for a in "$@"; do
  if [[ $a == --memory && $prev != --write && $prev != --write-wide ]]; then prev=$a; continue; fi
  if [[ $prev == --memory ]]; then
    [[ $a =~ ^[1-9][0-9]{0,3}$ ]] || { echo "the memory is a whole number of GB" >&2; exit 1; }
    TAPE_MEMORY=$a; prev=; continue
  fi
  if [[ $a == @* && $a != @/* ]]; then a="@$(pwd)/${a#@}"; elif [[ $prev == --batch && $a != /* ]]; then a="$(pwd)/$a"; fi
  args+=("$a"); prev=$a
done
C=${XDG_CACHE_HOME:-$HOME/.cache}/logic-unity-tape-path
if [ ! -s "$C" ] || [ "$L/lake-manifest.json" -nt "$C" ] || [ "$L/lakefile.toml" -nt "$C" ] || [ "$L/lean-toolchain" -nt "$C" ]; then
  p=$(cd "$L" && lake env printenv LEAN_PATH 2>/dev/null) && [ -n "$p" ] || { echo "lake env gives no LEAN_PATH" >&2; exit 3; }
  mkdir -p "$(dirname "$C")" && echo "$p" > "$C"
fi
LEAN_PATH=$(cat "$C"); export LEAN_PATH
cd "$L" || exit 1
batch=; if [[ ${args[0]} == --batch && ${#args[@]} == 2 ]]; then batch=${args[1]}; [ -r "$batch" ] || { echo "no file $batch" >&2; exit 1; }; fi
W=; trap '[ -n "$W" ] && kill "$W" 2>/dev/null' EXIT; trap 'exit 130' INT TERM
now() { echo $(( ${EPOCHREALTIME/[.,]/} / 1000 )); }
MEM=$(( (16 + TAPE_MEMORY) * 1024*1024*1024 ))   # address space; the library takes about 16 GB of it
# (--core=1 above all: without it a program that ends for lack of stack writes a core file of its size)
dead=0; line=1; shown=0; worst=0; M=$'\x01'
while :; do                       # one round for each process
  if [ -n "$batch" ]; then a=(batch "$dead" "$line" "$batch"); else a=(one "$dead" "${args[@]}"); fi
  exec {in}< <(exec prlimit --core=1 --as=$MEM lean --run "$D/Tape.lean" "${a[@]}" </dev/null 2>/dev/null)
  W=$!; q=; seen=0; again=; coded=
  while :; do
    if [ -n "$q" ] && [ "$ms" -gt 0 ]; then
      left=$(( end - $(now) )); [ $left -lt 1 ] && left=1
      IFS= read -r -t "$(printf '%d.%03d' $((left/1000)) $((left%1000)))" -u "$in" s; r=$?
      if [ $r -gt 128 ]; then kill "$W" 2>/dev/null; wait "$W" 2>/dev/null; dead=$dead,$q; again=1; break; fi
    else IFS= read -r -u "$in" s; r=$?; fi
    if [ $r != 0 ]; then
      [ -n "$q" ] && { echo "a question ended without an answer (no memory or stack left); it counts as not decided" >&2; dead=$dead,$q; again=1; }
      break
    fi
    case $s in
      "$M"ask\ *) s=${s#* }; q=${s% *}; ms=${s#* }; [ "$q" -lt "${dead##*,}" ] && ms=0   # answered before; asked again without the clock
        end=$(( $(now) + ms )); coded=;;
      "$M"ok) q=;;
      "$M"line\ *) s=${s#* }; [ "$s" != "$line" ] && { line=$s; dead=0; shown=0; }; seen=0; coded=;;
      "$M"err\ *) printf '%s\n' "${s#* }" >&2;;
      "$M"code\ *) s=${s#* }; [ "$s" -gt $worst ] && worst=$s; coded=1;;
      *) seen=$((seen+1)); [ $seen -gt $shown ] && { printf '%s\n' "$s"; shown=$seen; coded=; };;
    esac
  done
  exec {in}<&-; W=
  [ -n "$again" ] && continue
  if [ -z "$coded" ]; then echo "the program stopped without an answer" >&2; [ $worst -lt 3 ] && worst=3; fi
  exit $worst
done

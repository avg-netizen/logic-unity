#!/bin/bash
# run.sh [name...]: runs the cases of cases.txt and prints a table. Exit code 0 if all pass.
T=$(cd "$(dirname "$0")" && pwd); bad=0; n=0; begin=$(date +%s)
trim() { local s=$1; s="${s#"${s%%[![:space:]]*}"}"; echo "${s%"${s##*[![:space:]]}"}"; }
printf '%-14s %-6s %8s   %s\n' case result 'wall s' 'questions in ms, in the order asked'
while IFS= read -r line; do
  [[ -z $line || $line == \#* ]] && continue
  name=$(trim "${line%% | *}"); rest=${line#* | }
  limit=$(trim "${rest%% | *}"); rest=${rest#* | }
  spec=$(trim "${rest%% | *}"); rest=${rest#* | }
  pats=${rest% | *}
  if [ $# -gt 0 ] && [[ " $* " != *" $name "* ]]; then continue; fi
  opt=(--times); [ "$limit" != - ] && opt+=(--limit "$limit"); [[ $spec == --batch* ]] && { opt=(); spec="--batch $T/${spec#--batch }.txt"; }
  args=(); for a in $spec; do [[ $a == @* ]] && a="@$T/${a#@}.txt"; args+=("$a"); done
  s=$(date +%s.%N)
  out=$("$T/../tape.sh" "${opt[@]}" "${args[@]}" 2>&1 </dev/null; echo "exit code: $?")
  w=$(awk -v a="$s" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f",b-a}')
  ok=pass
  while [ -n "$pats" ]; do
    p=${pats%%;;*}; [[ $pats == *";;"* ]] && pats=${pats#*;;} || pats=
    if [[ $p == !* ]]; then grep -qE -- "${p#!}" <<<"$out" && ok=FAIL; else grep -qE -- "$p" <<<"$out" || ok=FAIL; fi
  done
  n=$((n+1)); [ $ok = FAIL ] && { bad=$((bad+1)); echo "$out" | cut -c1-300; }
  printf '%-14s %-6s %8s   %s\n' "$name" $ok "$w" "$(grep -oE '\[[0-9]+ ms\]$' <<<"$out" | tr -d '[]ms ' | paste -sd' ')$(grep -q 'not decided within' <<<"$out" && echo '  (a limit was reached)')"
done < "$T/cases.txt"
echo "$n cases, $bad failed, $(( $(date +%s)-begin )) s"
[ $bad = 0 ]

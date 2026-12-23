#!/bin/bash
# roundtrip.sh [name...]: asks each tape of tests/ for its rank, types the printed rank with --write, and compares the tape with the canonical one.
# This tests the parts that are not proved: writing a rank as text, and reading it.
T=$(cd "$(dirname "$0")" && pwd); bad=0; n=0
[ $# = 0 ] && set -- $(cd "$T" && ls *.txt | grep -v '^cases\|^batch' | sed 's/\.txt$//')
for f in "$@"; do
  out=$("$T/../tape.sh" @"$T/$f.txt" 2>/dev/null)
  r=$(sed -n 's/^rank: //p' <<<"$out" | sed 's/   (below e_0)$//'); [ -z "$r" ] && { echo "$f: no rank printed"; continue; }
  c=$(sed -n 's/^canonical tape: //p' <<<"$out" | sed 's/ .*//'); [ "$c" = the ] && c=$(tr -d ' \n' < "$T/$f.txt")
  o=--write; grep -q '^class OrdW: yes' <<<"$out" && o=--write-wide
  w=$("$T/../tape.sh" $o "$r" 2>/dev/null); x=$(sed -n 's/^tape of the term: //p' <<<"$w" | sed 's/ .*//')
  y=$(sed -n 's/^read as: //p' <<<"$w"); z=$(sed -n 's/^rank of the term: //p' <<<"$w")
  n=$((n+1)); if [ "$c" = "$x" ] && [ "$r" = "$y" ] && [ "$r" = "$z" ]; then echo "$f: same   ($r)"; else echo "$f: DIFFERENT   ($r / $y / $z)"; bad=$((bad+1)); fi
done
echo "$n ranks, $bad different"; [ $bad = 0 ]

#!/bin/bash
# inbox.sh: compiles the unfiled .lean files of the inbox in order of import, output only to the cache; the inbox is only read
I=/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity; R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
O=/home/other/.cache/logic-unity-scratch/explore-1-B; mkdir -p $O/LogicUnity/CrossRepo
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$R/.lake/packages/$p/.lake/build/lib/lean:; done
export LEAN_PATH=$O:$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q TMPDIR=/home/other/.cache/logic-unity-scratch
D=$(cd "$(dirname "$0")" && pwd); [ -d $O/LogicUnity/TrackA ] || cp -rsn $R/.lake/build/lib/lean/LogicUnity $O/   # links to the official build
cd $I; : > $D/inbox-build.log
for m in $(cat $D/inbox-order.txt); do
  o=$(/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout 900 /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -R $I -o $O/LogicUnity/CrossRepo/$m.olean $m.lean 2>&1); c=$?; [ $c = 0 ] || echo "$o" | head -5 > $D/$m.err
  a=$(echo "$o" | tr '\n' ' ' | grep -o "axioms: \[[^]]*\]" | tr -d ' ' | sort -u | tr '\n' ' ')
  echo "$m exit $c; errors $(echo "$o" | grep -c 'error:'); sorry $(echo "$o" | grep -c "sorry"); $a" >> $D/inbox-build.log
done; echo "END $(grep -c 'exit 0' $D/inbox-build.log) of $(wc -l < $D/inbox-order.txt)" >> $D/inbox-build.log

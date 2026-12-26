#!/bin/bash
# chkt.sh: like K/scratch/chkk.sh, with peak memory and time.  chkc.sh NAMES: copies the modules to a scratch folder, with short import names for RoadCoreTwo*, and checks them in order
cd "$(dirname "$0")"; S=$(pwd); mkdir -p log
R=/home/other/storage/projects/palace2/projects/logic-unity; I=/home/other/storage/projects/palace2/projects/inverse; C=$R/lean/LogicUnity/CrossRepo
LP=$R/lean/.lake/build/lib/lean:$I/logic-lineages/lean/.lake/build/lib/lean:$I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do LP=$LP:$I/alexander-thesis-3-1-1-lean/.lake/packages/$p/.lake/build/lib/lean; done
G=~/.cache/logic-unity-scratch/C/fh; mkdir -p $G
export LEAN_PATH=$G:$LP TMPDIR=~/.cache/logic-unity-scratch
for f in "$@"; do F=$C/$f.lean; [ -f $F ] || F=$S/$f.lean; [ -f $F ] || F=$S/../certs/$f.lean
sed 's/^import LogicUnity.CrossRepo.\(RoadNamesInfo\|RoadTranslate\|RoadTranslateSame\|RoadTranslateLog\|RoadFootCert\|RoadFootOrder\|RoadFootOrderEnds\|RoadFootAutoLex\|RoadFootAutoHydra\)$/import \1/' $F > $G/$f.lean; cd $G
bash $S/../../../tools/guard.sh /home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot timeout 3000 python3 $S/peak.py /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean -j2 -o $G/$f.olean $G/$f.lean > $S/log/$f.log 2>&1; c=$?
grep -v 'linter\|^$\|^Hint: Omit' $S/log/$f.log | grep -v '^Note: \|^Hint\|^  .apply' | sed 's#^/[^ ]*/##' | cut -c1-500 | head -c ${B:-7000}; echo "$f EXIT $c"; [ $c = 0 ] || break; done

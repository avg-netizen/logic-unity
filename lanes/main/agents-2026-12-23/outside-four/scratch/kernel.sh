#!/bin/bash
# kernel.sh MODULE...: leanchecker on compiled modules of the official build, two at a time, through tools/bigrun.sh
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$R/.lake/packages/$p/.lake/build/lib/lean:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
while [ $# -gt 0 ]; do
  a=("$1"); shift; [ $# -gt 0 ] && { a+=("$1"); shift; }
  ../../tools/bigrun.sh /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/leanchecker "${a[@]}" 2>&1; echo "leanchecker ${a[*]##*.}: exit $?"
done

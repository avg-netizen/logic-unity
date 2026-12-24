#!/bin/bash
# run-script.sh TAPE [TAPE]: MixedTape.lean with the official build, in the shared Lean queue
P=/home/other/storage/projects/palace2/projects/inverse; R=/home/other/storage/projects/palace2/projects/logic-unity/lean
for p in mathlib batteries aesop Qq proofwidgets plausible importGraph LeanSearchClient Cli; do Q=$Q$R/.lake/packages/$p/.lake/build/lib/lean:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
/home/other/storage/projects/palace2/projects/gemini-mcp/bin/lean-slot /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean --run ../MixedTape.lean "$@"

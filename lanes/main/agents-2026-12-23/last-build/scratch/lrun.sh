#!/bin/bash
# lrun.sh ARGS...: lean with the search path of the project (own oleans first), through guard.sh (one run of ours at a time, 18 GB available at the start, stopped below 8 GB)
R=/home/other/storage/projects/palace2/projects/logic-unity/lean; P=/home/other/storage/projects/palace2/projects/inverse
for p in $R/.lake/packages/*/.lake/build/lib/lean; do Q=$Q$p:; done
export LEAN_PATH=$R/.lake/build/lib/lean:$P/logic-lineages/lean/.lake/build/lib/lean:$P/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean:$Q
exec "$(dirname "$0")/../../tools/guard.sh" /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean "$@"

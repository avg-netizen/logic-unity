#!/bin/bash
# box32.sh NAME CMD...: as box.sh, with Lean 4.32.0-rc1, our Mathlib and our compiled modules (all read-only, /ours); writable: /w/NAME only
O=/home/other/outside; I=/home/other/storage/projects/palace2/projects; Q=$I/inverse/alexander-thesis-3-1-1-lean/.lake/packages
n=$1; shift; mkdir -p $O/home/$n
a=(--unshare-all --unshare-user --die-with-parent --new-session --clearenv --cap-drop ALL --disable-userns
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --symlink usr/bin /sbin
 --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp
 --dir /home --bind $O/home/$n /home/box --ro-bind /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1 /tc --ro-bind $O/checks /checks
 --bind $O/work/$n /w/$n
 --ro-bind $I/logic-unity/lean/.lake/build/lib/lean /ours/unity
 --ro-bind $I/inverse/logic-lineages/lean/.lake/build/lib/lean /ours/lineages
 --ro-bind $I/inverse/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean /ours/pure)
L=/ours/unity:/ours/lineages:/ours/pure
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do
  d=$Q/$p/.lake/build/lib/lean; [ -d $d ] && { a+=(--ro-bind $d /ours/pkg/$p); L=$L:/ours/pkg/$p; }; done
a+=(--setenv HOME /home/box --setenv PATH /tc/bin:/usr/bin --setenv LANG C.UTF-8 --setenv LEAN_NUM_THREADS 2 --setenv OURS $L
 --remount-ro /dev --remount-ro / --chdir /w/$n)
exec bwrap "${a[@]}" "$@"

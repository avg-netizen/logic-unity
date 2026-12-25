#!/bin/bash
# boxf.sh CMD...: sandbox (no network, no real home); toolchain v4.32.0-rc1 and our compiled libraries read-only; writable: /w/W only
O=/home/other/outside; mkdir -p $O/home/W
R=/home/other/storage/projects/palace2/projects/logic-unity; I=/home/other/storage/projects/palace2/projects/inverse
D="$R/lean/.lake/build/lib/lean $I/logic-lineages/lean/.lake/build/lib/lean $I/logic-lineages-papers/04-pure-r1-calculator/lean/.lake/build/lib/lean"
for p in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible Cli; do D="$D $I/alexander-thesis-3-1-1-lean/.lake/packages/$p/.lake/build/lib/lean"; done
a=(--unshare-all --unshare-user --die-with-parent --new-session --clearenv --cap-drop ALL --disable-userns
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --symlink usr/bin /sbin
 --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp
 --dir /home --bind $O/home/W /home/box --ro-bind /home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1 /tc --bind $O/work/W /w/W)
LP=/w/W/f; i=0; for d in $D; do [ -d $d ] || continue; i=$((i+1)); a+=(--ro-bind $(readlink -f $d) /lp/$i); LP=$LP:/lp/$i; done
a+=(--setenv HOME /home/box --setenv PATH /tc/bin:/usr/bin --setenv LANG C.UTF-8 --setenv LEAN_NUM_THREADS ${LNT:-4} --setenv LEAN_PATH $LP
 --remount-ro /dev --remount-ro / --chdir /w/W)
exec bwrap "${a[@]}" "$@"

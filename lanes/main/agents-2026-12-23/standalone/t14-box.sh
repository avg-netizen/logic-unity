#!/bin/bash
# t14-box.sh <log> <command...>, on the T14: run in a sandbox that shows only the system, the toolchain, the compiled packages (read-only) and the copy of the project; no network
log=$1; shift; H=$HOME; T=$H/.elan/toolchains/leanprover--lean4---v4.32.0-rc1; Q=$(realpath $H/storage/projects/palace2/projects/inverse/three-summand-cyclic-carries/lean/.lake/packages)
[ "$(cat /sys/class/power_supply/AC*/online)" = 1 ] || { echo "not on mains"; exit 75; }
exec flock $H/lean-logs/lake.lock systemd-run --user --pipe --wait --collect --quiet --slice=lean.slice -p Nice=19 \
 bwrap --unshare-all --die-with-parent --clearenv --setenv HOME /w --setenv PATH /tc/bin:/usr/bin --setenv LEAN_NUM_THREADS 5 \
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib /lib64 --ro-bind /etc /etc --proc /proc --dev /dev --tmpfs /tmp \
 --ro-bind $T /tc --bind $H/standalone-test/${P:-p2} /w/p --ro-bind $Q /w/p/.lake/packages --chdir /w/p "$@" > $H/standalone-test/$log 2>&1

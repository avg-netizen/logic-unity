#!/bin/bash
# b.sh <Part>...: official build of LogicUnity.CrossRepo.RoadPatOrd<Part> through tools/build.sh (guard), errors in short
cd "$(dirname "$0")"; mkdir -p log; n=; for m in "$@"; do n="$n LogicUnity.CrossRepo.RoadPatOrd$m"; done
t=$SECONDS; bash ../../tools/build.sh "$PWD/log/b-$1.log" "${n# }" </dev/null > /dev/null 2>&1
python3 - "log/b-$1.log" <<'P'
import sys,re
ls=open(sys.argv[1],errors='replace').read().split('\n'); out=[]; on=False
for l in ls:
    if re.match(r'(error|warning|info|trace)\b|[✔✖⚠ℹ]',l): on=l.startswith('error') or (l.startswith('info') and 'RoadPatOrd' in l) or 'declaration uses' in l
    if on or 'Build completed' in l or l.startswith(('EXIT','guard')): out.append(l[:400])
print('\n'.join(out)[:6000])
P
echo "$* in $((SECONDS-t)) s"

#!/bin/bash
# show.sh Name [lines]: the failures of a run, first message of each
cd "$(dirname "$0")"; grep -c "^OK" $1.log; grep "^SKIP" $1.log | cut -c1-150; python3 - $1.log ${2:-12} <<'P'
import sys,re
t=[l for l in open(sys.argv[1]) if 'libleansh' not in l and not l.startswith('backtrace')]
out=[];cur=None
for l in t:
    if l.startswith('FAIL'): cur=[l];out.append(cur)
    elif l[:3] in('OK ','SKI') : cur=None
    elif cur is not None: cur.append(l)
for c in out:
    if 'repr' in c[0].split()[1]: continue
    h=c[0].split(' (needs')[0]; body=''.join(c[2:])
    first=re.split(r'\n\[comp',body)[0]
    print(h[:140]); print('\n'.join('   '+x[:int(200)] for x in first.split('\n')[:int(sys.argv[2])] if x.strip()))
P

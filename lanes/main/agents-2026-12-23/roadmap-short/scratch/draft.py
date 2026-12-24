#!/usr/bin/env python3
"""draft.py <old ROADMAP> <out>: puts the blocks that are kept word for word into draft.src.md"""
import sys
L=open(sys.argv[1]).read().rstrip('\n').split('\n')
d=L.index('## Decisions of the user, 23 December 2026');c=L.index('## When to change course')
ask=[x for x in L[d:c] if x.startswith('**Still to be asked:**')];assert len(ask)==1
st=[i for i,x in enumerate(L) if x.startswith('| **Standing user decisions.**')];assert len(st)==1
h=L.index('| Pruned | Why | Reopens if |')
B={'STANDING':L[h:h+2]+[L[st[0]]],'DECISIONS':[x for x in L[d:c] if x!=ask[0]],'CHANGE':L[c:],'ASK':ask}
t=open('draft.src.md').read()
for k,v in B.items():
    assert t.count(f'@@{k}@@')==1;t=t.replace(f'@@{k}@@','\n'.join(v).strip('\n'))
open(sys.argv[2],'w').write(t);print(len(t.encode()),'bytes',len(t),'characters',len(t.split()),'words')
for l in t.split('\n'):
    if l.startswith('| ') and 'Stage' not in l:
        for x in l.strip('|').replace('\\|','').split(' | '):
            if len(x.split())>65: print(len(x.split()),'words:',x[:70])

"""page.py: daggers of the Omr names off, reader entered, the worlds of the comparison on the usual numbers named"""
import re
F='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/weak-base/EXPOSITION.md'
s=open(F).read(); t=re.sub(r'(`Omr\.[A-Za-z_]+`)†',r'\1',s)
L=t.split('\n')
for i,l in enumerate(L):
    if l.startswith('|') and '`Omr.' in l:
        assert l.count('nobody yet')==1; L[i]=l.replace('nobody yet','`audit-combined-19`')
t='\n'.join(L)
a='for functions on names `Omr.keepB_emb`, `Omr.keepM_emb`].'
assert t.count(a)==1
t=t.replace(a,a+' The worlds there are ω^κ for β + ξ, with β < ω^κ, and ω^(ω + κ) for ω·ξ, for every countable ordinal κ; the definition with maps has a world for every ordinal.')
assert t.count('`Omr.')==s.count('`Omr.'); open(F,'w').write(t)

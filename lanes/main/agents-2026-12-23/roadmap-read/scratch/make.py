# builds ROADMAP-draft.md: sections marked @@..@@ are copied byte for byte from ROADMAP.md
import sys
D='/home/other/storage/projects/palace2/projects/logic-unity/'
F=D+'lanes/main/agents-2026-12-23/roadmap-read/'
src=open(D+'ROADMAP.md').read()
def sec(h,n):
    a=src.index('\n## '+h)+1; b=src.index('\n## '+n)+1; return src[a:b]
m={'RULE':('Rule for targets','Where this'),'LATER':('Later, each','Blocked for'),'BLOCKED':('Blocked for','Pruned'),
'PRUNED':('Pruned','Decisions of'),'DECISIONS':('Decisions of','When to change'),'COURSE':('When to change','Open questions')}
t=open(F+'scratch/new.md').read()
for k,(a,b) in m.items():
    assert t.count('@@'+k+'@@\n')==1; t=t.replace('@@'+k+'@@\n',sec(a,b))
assert '@@' not in t
open(F+'ROADMAP-draft.md','w').write(t)
# order of headings
h=lambda s:[l for l in s.split('\n') if l.startswith('#')]
assert h(src)==h(t),(h(src),h(t)); print('headings equal:',len(h(t)))
print('old',len(src.split()),'words',len(src.encode()),'bytes; new',len(t.split()),len(t.encode()))
cells=sorted(((len(c.split()),c.strip()[:50]) for s in (src,) for l in s.split('\n') if l.startswith('|') for c in l.split('|')),reverse=True)[:4]; print('longest cells old',cells)
cells=sorted(((len(c.split()),c.strip()[:50]) for l in t.split('\n') if l.startswith('|') for c in l.split('|')),reverse=True)[:4]; print('longest cells new',cells)
import re
# blocked phrases: every clause of ROADMAP.md with 'row(s) n' must occur in the draft
for x in dict.fromkeys(re.findall(r'[^.;|()]*\b(?:[Bb]locked )?rows? \d[^.;|()]*',src)):
    if x.strip() not in t: print('NOT VERBATIM:',x.strip()[:200])

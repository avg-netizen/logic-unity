#!/usr/bin/env python3
"""check.py <old> <draft> <details>: is anything of the old roadmap lost or changed? Independent of details.py and draft.py (no import).
1. Word stream: the words of the details without the added lines must be the words of the old file, in order; the stretches missing there must stand word for word, as whole lines, in the draft.
2. Sentences: each sentence of the old file, cut at . ? ! and at table cells, must be in the draft or in the details.
3. Pointers of the draft: folders, files, names in backticks."""
import sys,re,difflib,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
old,dr,de=[open(x).read() for x in sys.argv[1:4]]
bad=0
def words(t): return [w for w in re.sub(r'(?m)^\|[-| ]+\|$','',t).replace('|',' ').split()]
# 1. remove what was added in the details
L=de.split('\n');i=next(k for k,x in enumerate(L) if x.startswith('## '));intro=[k for k,x in enumerate(L[:i]) if x.startswith('State of 23 December')][0]
added=[x for x in L[:intro] if x.strip()]+[x for x in L if x.startswith('#### ')]
body=[x for x in L[intro:] if not x.startswith('#### ')]
cols=sorted({c.strip() for m in re.finditer(r'(?m)^\|(.+)\|\n\|[-|]+\|$',old) for c in m[1].split('|')})
b2=[]
for x in body:
    m=re.match(r'\*([^*:]+):\* ?',x)
    if m and m[1] in cols: x=x[m.end():]
    if x.startswith('### '): x=x[4:]
    b2.append(x)
norm=lambda w:w.strip('*#')
A=[x for x in map(norm,words(old)) if x];B=[x for x in map(norm,words('\n'.join(b2))) if x]
sm=difflib.SequenceMatcher(None,A,B,autojunk=False);gaps=[]
for op,a,b,c,d in sm.get_opcodes():
    if op=='equal': continue
    if op in('insert','replace') : print('CHANGED:',op,' '.join(A[a:b])[:200],'=>',' '.join(B[c:d])[:200]);bad+=1
    else: gaps.append(' '.join(A[a:b]))
D=' '.join(x for x in map(norm,words(dr)) if x)
heads=[' '.join(x for x in map(norm,words(m[0])) if x) for m in re.finditer(r'(?m)^\|.+\|$(?=\n\|[-|]+\|$)',old)]
print(len(A),'words in the old file,',len(B),'in the details,',len(gaps),'stretches only outside the details')
nl=[(' '.join(x for x in map(norm,words(l)) if x),l) for l in old.split('\n') if l.strip()]
for g in gaps:
    # a stretch must be made of whole lines of the old file; each of these lines must be a line of the draft, a table head, or the title
    ok=False
    for k in range(len(nl)):
        t='';j=k
        while j<len(nl) and len(t)<len(g): t=(t+' '+nl[j][0]).strip();j+=1
        if t==g: ok=all(n in heads or not n or l in dr.split('\n') or l=='# Roadmap to the full I-1 programme' for n,l in nl[k:j]);break
    print('  ',len(g.split()),'words:',g[:70],'…','whole lines, in the draft or table head' if ok else 'LOST');bad+=not ok
# 2. sentences
flat=lambda t:' '.join(' '.join(l.strip('| ').replace(' | ',' ') if l.startswith('|') else l for l in re.sub(r'(?m)^\*[A-Z][^*:]*:\* ?','',t).split('\n')).split()) # bars inside a sentence, as in |δ|, are kept
hay=flat(dr)+'\n'+flat(re.sub(r'(?m)^#### .*$','',de));n=lost=0
for l in old.split('\n'):
    for cell in (l.split(' | ') if l.startswith('|') else [l]):
        for s in re.split(r'(?<=[.?!])\s+',cell.strip('| ')):
            s=' '.join(s.split())
            s=re.sub(r'^#+ ','',s)
            if not s or set(s)<=set('-| '): continue
            n+=1
            if s not in hay and s.replace('**','') not in hay.replace('**',''): lost+=1;print('SENTENCE LOST:',s[:150])
print(n,'sentences,',lost,'lost');bad+=lost
# whole lines of the user's part
dl=old.split('\n');a=dl.index('## Decisions of the user, 23 December 2026')
miss=[x for x in dl[a:] if x.strip() and x not in dr.split('\n')];print('lines of decisions and rule not word for word in the draft:',len(miss));bad+=len(miss)
# 3. pointers
for x in sorted(set(re.findall(r'\bN:([a-z0-9-]+)',dr))-{'x'}):
    if not os.path.exists(R+f'lanes/main/agents-2026-12-23/{x}/NOTE.md'): print('no note:',x);bad+=1
for x in sorted(set(re.findall(r'`((?:lanes|lean)/[^`*…]+)`',dr))-{'lanes/main/agents-2026-12-23/x/NOTE.md'}):
    if not os.path.exists(R+x): print('no file:',x);bad+=1
new=sorted(set(re.findall(r'`([A-Za-z_][\w.₀]*)`',dr))-set(re.findall(r'`([^`]+)`',old)))
print('names in the draft that the old file does not have in backticks:',new)
h=set(re.findall(r'(?m)^#+ (.*)$',de));q=set(re.findall(r'Details, "([^"]+)"',dr));print('headings pointed to:',{x:any(y.startswith(x) for y in h) for x in q})
print('RESULT:','OK' if not bad else f'{bad} problems');sys.exit(bool(bad))

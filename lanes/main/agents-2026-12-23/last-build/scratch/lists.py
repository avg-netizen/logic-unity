# lists.py: own.txt = the own modules committed at HEAD: the 1824 of the last full build (unprovable-rest/scratch/own.txt) and every module Road* committed since; new.txt = the added ones.
# Checks: each own module exists at HEAD, each project import of a committed module is committed, no committed module is changed in the working tree.
import subprocess,re,os
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
BASE=os.environ.get('BASE','HEAD'); SKIP=re.compile(os.environ.get('SKIP','$^'))   # set by last-build/scratch/prep.sh: the commit that is built, and modules of running lanes that stay out
W='lanes/main/agents-2026-12-23/last-build/scratch/'; C='LogicUnity.CrossRepo.'
git=lambda *a: subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout
fs=[p for p in git('ls-tree','-r','--name-only',BASE,'lean/LogicUnity').split('\n') if p.endswith('.lean') and not SKIP.search(p)]
name=lambda p: p[5:-5].replace('/','.')
H={name(p):p for p in fs}
old=[l for l in open('lanes/main/agents-2026-12-23/unprovable-rest/scratch/own.txt').read().split('\n') if l]
LEFT={C+'RoadFiniteProofOrder'}   # does not compile, nothing may import it
own=sorted(set(old)|{m for m in H if m.startswith(C+'Road') and m not in LEFT}); new=[m for m in own if m not in set(old)]
filed=[C+l for l in open(W+'filed.txt').read().split()]; own=sorted(set(own)|set(filed)); new=[m for m in own if m not in set(old)]   # filed.txt: modules by Dot and Gemini and three old ones, filed on 24 December, evening, four on CLOSURE on E by an unknown author, and since the seventh build all of Dot and Gemini filed on 25 December and our own MatrixTape*, ParentMatrix, MatrixValue, QiControl, QiUnprovable, BoundedForm, QiForm
bad=[m for m in own if m not in H]
imp=[(m,i) for m in own if m in H for i in re.findall(r'^(?:public )?import (LogicUnity\.\S+)',open(H[m],errors='replace').read(),re.M) if i not in H]
dirty=[l for l in git('status','--porcelain','--untracked-files=no','--','lean').split('\n') if l]
other=[m for m in H if m not in set(own) and m.startswith(C+'Gemini')]
since=set(git('diff','--name-only','--diff-filter=A','4ad90e5',BASE,'--','lean/LogicUnity').split('\n'))
print('state',git('rev-parse','--short',BASE).strip(),'own',len(own),'new',len(new),'not at HEAD',bad,'imports not committed',imp,'changed files',dirty)
print('added since 4ad90e5 and not own:',[p for p in since if p.endswith('.lean') and name(p) not in own])
open(W+'own.txt','w').write('\n'.join(own)+'\n'); open(W+'new.txt','w').write('\n'.join(new)+'\n')
open(W+'own-noroot.txt','w').write('\n'.join(m for m in own if '.RoadRoot' not in m)+'\n')

# fragments of ROADMAP.md that are neither in the draft nor (nearly) in ROADMAP-DETAILS.md
import re
D='/home/other/storage/projects/palace2/projects/logic-unity/'
s=open(D+'ROADMAP.md').read(); t=open(D+'lanes/main/agents-2026-12-23/roadmap-read/ROADMAP-draft.md').read(); d=open(D+'ROADMAP-DETAILS.md').read()
w=lambda x:re.findall(r'[\w₀-₉⁰-⁹ω]+',x)
def tri(x,n=3): v=w(x); return {tuple(v[i:i+n]) for i in range(len(v)-n+1)}
T=tri(t);E=tri(d)
for i,l in enumerate(s.split('\n'),1):
    for f in re.split(r'(?<=[.;:|]) ',l):
        f=f.strip(' |'); q=tri(f)
        if len(q)<3 or f in t: continue
        a=len(q&(T|E))/len(q)
        if a<0.6: print(i,round(a,2),f[:330])

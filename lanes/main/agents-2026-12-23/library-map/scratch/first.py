from maplib import *
mod,cm,kind,name,E=load()
M,d=mains(mod,cm,kind,name);print(len(M),'doubt',d)
fam=[i for i,m in enumerate(mod) if m[0].startswith(P)]
use={}
for g,x,i in M:
    for k in {cm[j] for j in reach(E,i)}: use.setdefault(k,[]).append((g,x))
un=[mod[i][0][len(P):] for i in fam if i not in use]
print(len(fam),len(un));print(' '.join(un))

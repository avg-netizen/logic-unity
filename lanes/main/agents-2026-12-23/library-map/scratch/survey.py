"""Which modules no main result uses: reached from the collections, used by other modules, or by nothing."""
import re,sys,collections
from maplib import *
def groups():
    g=[];cur=None
    for l in open('lines.txt'):
        l=l.rstrip('\n')
        if l.startswith('# '): cur=[l[2:],'',[]];g.append(cur)
        elif l.startswith('> '): cur[1]=l[2:]
        elif l: n,_,t=l.partition('|');cur[2].append((n,t))
    return g
def own(m):
    """theorems written by hand in the module, with their names as written"""
    t=open(R+'lean/'+m.replace('.','/')+'.lean').read()
    t=re.sub(r'/-.*?-/','',t,flags=re.S)
    return [x for x in re.findall(r'^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*(?:theorem|lemma)\s+([^\s\{\(\[:]+)',t,re.M)]
def data():
    mod,cm,kind,name,E=load();M,d=mains(mod,cm,kind,name)
    for x,c in d: print('SEVERAL MODULES, choose in MEANT of maplib.py:',x,c)
    fam={i:m[0][len(P):] for i,m in enumerate(mod) if m[0].startswith(P)}
    at=collections.defaultdict(dict)
    for i,n in enumerate(name):
        if cm[i] in fam: at[cm[i]][n]=i
    hand={}
    for i in fam:
        h=[]
        ns=at[i]
        suf=collections.defaultdict(list)
        for n,j in ns.items():
            if kind[j]=='thm': suf[n.split('.')[-1]].append((n,j))
        for x in own(mod[i][0]):
            c=[j for n,j in suf[x.split('.')[-1]] if (n==x or n.endswith('.'+x))]
            if c: h.append((x,min(c,key=lambda j:len(name[j]))))
        hand[i]=h
    return mod,cm,kind,name,E,M,fam,hand

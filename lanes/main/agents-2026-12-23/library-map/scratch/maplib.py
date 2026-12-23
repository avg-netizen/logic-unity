"""Common part: constants, references, modules (from edges.txt), and the names of the main results in ROADMAP.md."""
import re,subprocess
R='/home/other/storage/projects/palace2/projects/logic-unity/';P='LogicUnity.CrossRepo.RoadCrossRoot'
def load():
    mod=[];cm=[];kind=[];name=[];E=[]
    with open('edges.txt') as f:
        for l in f:
            if l[0]=='M':
                a=[x.strip() for x in l[2:].split(' | ')]+['']; mod.append((a[0],a[1].split(),a[2].split()))
            elif l[0]=='C':
                _,i,k,n=l.rstrip('\n').split(' ',3); cm.append(len(mod)-1);kind.append(k);name.append(n);E.append(())
            else: a=l.split(); E[int(a[1])]=tuple(map(int,a[2:]))
    # a name declared in several modules (theorems with one statement): the reference goes to one copy, the first in the order of loading among those the module imports
    at={}
    for i,n in enumerate(name): at.setdefault(n,[]).append(i)
    dup={i for v in at.values() if len(v)>1 for i in v}
    ix={m[0]:i for i,m in enumerate(mod)};order={};clo={}
    def visit(i):
        if i in clo: return
        clo[i]=0;b=1<<i
        for x in mod[i][1]:
            if x in ix: visit(ix[x]);b|=clo[ix[x]]
        clo[i]=b;order[i]=len(order)
    import sys;sys.setrecursionlimit(100000)
    for i in range(len(mod)): visit(i)
    for i,e in enumerate(E):
        if any(j in dup for j in e):
            keep=[j for j in e if j not in dup];g={}
            for j in e:
                if j in dup and clo[cm[i]]>>cm[j]&1: g.setdefault(name[j],[]).append(j)
            E[i]=tuple(keep+[min(v,key=lambda j:order[cm[j]]) for v in g.values()])
    return mod,cm,kind,name,E
def roadmap():
    """(place, name) for every name in backticks in the row CROSS-ROOT and in the stage table"""
    o=[];on=False
    for l in open(R+'ROADMAP.md'):
        if l.startswith('#'): on=l.startswith('### Stages')
        if l.startswith('| CROSS-ROOT |') or on and l.startswith('|') and not l.startswith(('| Stage','|---')):
            for x in re.findall(r'`([^`]+)`',l): o.append((l.split('|')[1].strip(),x))
    return o
# names of the ROADMAP that occur in several modules: which one is meant (read in the text); None: no result of its own
MEANT={'agree':'MainMeasCalcPat','tame_compare':'BasesUnstCone','ncmp':None,'addR':None,'lift_rank':'OpsLiftMain','gap_rows':'TreeGapRows','same_iff':'MainMeasNames','below_iff':'MainMeasNames','compare':'MainCoitCompare',
 'iterate':None,'cov':None,'shorter_both':'UniqGap'}
# results that count also if ROADMAP.md does not name them
PLAIN=['mainQuestion_iff','mainResults','moreResults','arithResults','rootResults','runResults','TreeGap.gap_theorem']
def mains(mod,cm,kind,name):
    """[(group, name as cited, number of the constant)]: the main results"""
    by={}
    for i,n in enumerate(name):
        if kind[i]!='thm': continue
        p=n.split('.')
        for k in range(1,min(4,len(p))+1): by.setdefault('.'.join(p[-k:]),[]).append(i)
    o=[];seen=set();doubt=[]
    G={'mainResults':'M','moreResults':'W','arithResults':'A','rootResults':'P','runResults':'L','mainQuestion_iff':'Q'}
    for a,x in [('CROSS-ROOT',x) for x in PLAIN]+roadmap():
        if x in MEANT and MEANT[x] is None: continue
        c=[i for i in by.get(x,[]) if P in mod[cm[i]][0] or len(by[x])==1]
        if x in MEANT: c=[i for i in c if mod[cm[i]][0]==P+MEANT[x]]
        if not c: continue
        if len(c)>1: doubt.append((x,[mod[cm[i]][0] for i in c]))
        g=G.get(x) or ('T' if x.endswith('gap_theorem') else 'R' if a[0]=='C' else a.split('.')[0].replace('Track A','K'))
        for z in o:
            if z[2]==c[0]:
                if g not in z[0]: z[0].append(g)
                break
        else: o.append(([g],x,c[0]))
    return o,doubt
def reach(E,s):
    r=set();t=[s]
    while t:
        i=t.pop()
        if i in r: continue
        r.add(i);t+=[j for j in E[i] if j not in r]
    return r

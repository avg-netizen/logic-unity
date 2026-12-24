# gemuse.py: which theorems of our modules rest on a constant of a Gemini module (edges.txt: library-map/scratch/Edges.lean on all committed Road* modules)
import json,collections,re,array
O='/home/other/.cache/logic-unity-scratch/explore-1-B/'; j=json.load(open('/tmp/claude-1002/s/862958720427/scratchpad/gem.json'))
G=set(j['prod'])
name={};mod={};kind={};E={};cur=None
for l in open(O+'edges.txt'):
    if l[0]=='M': cur=l.split()[1].split('.')[-1]
    elif l[0]=='C': _,k,kd,n=l.rstrip('\n').split(' ',3); k=int(k); name[k]=n;mod[k]=cur;kind[k]=kd
    elif l[0]=='E': p=l.split(); E[int(p[1])]=[int(x) for x in p[2:]]
imp={} ; first={}
bad=collections.defaultdict(set)
# names declared in several modules: keep the reference only if one candidate, else the one inside the same module or not Gemini is unclear -> marked
rev=collections.defaultdict(list)
byn=collections.defaultdict(list)
for k,n in name.items(): byn[n].append(k)
for k,us in E.items():
    for u in us:
        if len(byn[name[u]])>1 and any(mod[x]==mod[k] for x in byn[name[u]]) and mod[u]!=mod[k]: continue
        rev[u].append(k)
src=[k for k in name if mod[k] in G]
via={k:k for k in src}; st=list(src)
while st:
    u=st.pop()
    for k in rev[u]:
        if k not in via: via[k]=u; st.append(k)
json.dump({name[k]:1 for k in via if mod[k].startswith('Road')},open(O+'rest.json','w'))
c=collections.Counter(mod[k] for k in via if mod[k].startswith('Road') and kind[k]=='thm')
def root(k):
    while mod[k] not in G: k=via[k]
    return k
print('our theorems',sum(1 for k in name if mod[k].startswith('Road') and kind[k]=='thm'),'rest on a Gemini module',sum(c.values()),'in',len(c),'modules')
direct=collections.defaultdict(set)
for k in name:
    if mod[k].startswith('Road'):
        for u in E.get(k,[]):
            if mod[u] in G and len(byn[name[u]])==1: direct[mod[k]].add(mod[u]+': '+name[u].split('.')[-1])
print('\nDIRECT USE'); [print('  ',m,sorted(v)[:8],len(v)) for m,v in sorted(direct.items())]
print('\nMODULES, with number of theorems'); print('  ',dict(c.most_common(200)))
src2=collections.Counter(mod[root(k)] for k in via if mod[k].startswith('Road') and kind[k]=='thm'); print('\nBY WHICH GEMINI MODULE (one path each)',src2.most_common(30))

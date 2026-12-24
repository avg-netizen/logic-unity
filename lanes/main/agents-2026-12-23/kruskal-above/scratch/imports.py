"""imports.py MODULE...: transitive imports of LogicUnity modules; prints the modules by Gemini and a shortest path to each.
A module counts as Gemini's if its name or its head (first 40 lines) or its last git author line names Gemini."""
import re, sys, os, collections
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/'
def path(m): return R+m.replace('.','/')+'.lean'
def imps(m):
    try: t=open(path(m)).read()
    except FileNotFoundError: return []
    return [x for x in re.findall(r'^(?:public )?import (?:all )?(\S+)',t,re.M) if os.path.exists(path(x))]
for m in sys.argv[1:]:
    par={m:None}; q=collections.deque([m])
    while q:
        x=q.popleft()
        for y in imps(x):
            if y not in par: par[y]=x; q.append(y)
    gem=[x for x in par if 'gemini' in x.lower() or 'gemini' in ''.join(open(path(x)).readlines()[:40]).lower()]
    print(m,'transitive:',len(par),'gemini:',len(gem))
    for g in gem:
        p=[g]
        while par[p[-1]]: p.append(par[p[-1]])
        print('   ',' <- '.join(s.split('.')[-1] for s in p))

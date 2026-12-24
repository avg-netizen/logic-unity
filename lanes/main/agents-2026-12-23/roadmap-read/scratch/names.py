import re,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
a=open(sys.argv[1]).read(); d=open(R+'ROADMAP-DETAILS.md').read()
def base(t): return t.split('.')[-1]
seen=[]
for i,l in enumerate(a.split('\n'),1):
    for t in re.findall(r'`([^`]+)`',l):
        if t in d or base(t) in d and '.' in t and '/' not in t: continue
        seen.append((i,t))
    for t in re.findall(r'N:([a-z0-9-]+[a-z0-9])',l)+re.findall(r'(audit-[a-z0-9-]+)',l):
        if t not in d: seen.append((i,'N:'+t))
for s in dict.fromkeys(seen): print(*s)

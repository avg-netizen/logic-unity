import json,re,collections,os
S='/tmp/claude-1002/s/862958720427/scratchpad/'; I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
o=json.load(open(S+'memos.json')); add={}; t=0
for l in open(S+'added.txt'):
    l=l.strip()
    if l.startswith('@'): t=int(l[1:])
    elif l.endswith('.lean'): add[os.path.basename(l)[:-5]]=t
c=collections.Counter(); D=collections.Counter()
for m in o:
    p=I+m['f']; s=open(p,errors='replace').read(); mt=os.path.getmtime(p)
    q=re.search(r'disposition(.{0,900})',s,re.I|re.S); m['disp']=re.sub(r'\s+',' ',q.group(1))[:500] if q else ''
    m['own']=[x for x in m['mods'] if len(x)>9 and x!='LogicUnity' and x in add and -3600<=add[x]-mt+7200<=3*86400]
    k='cited' if m['cite'] else 'disp' if m['disp'] else 'own' if m['own'] else 'rest'
    m['k']=k; c[k]+=1
    if k=='disp': D[re.sub(r'2026-12-\d\d|\d+','#',m['disp'])[:230]]+=1
json.dump(o,open(S+'memos2.json','w'))
print(c)
for k,v in D.most_common(60): print(v,k)
print('--- rest')
for m in o:
    if m['k']=='rest': print(m['date'],m['b'][11:],'|',m['title'][:110],'|',[x for x in m['mods'] if len(x)>9 and x!='LogicUnity'][:4],m['miss'][:2],m['ar'][-2:])

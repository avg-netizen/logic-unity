import pickle,re,sys
ix=pickle.load(open('/tmp/claude-1002/s/862958720427/scratchpad/ix.pkl','rb'))
d=open('/home/other/storage/projects/palace2/projects/logic-unity/ROADMAP-DETAILS.md').read().split('\n')
for i,l in enumerate(d,1):
    for t in dict.fromkeys(re.findall(r'`([^`]+)`',l)):
        if '/' in t or ' ' in t or re.search(r'\.(md|lean|py|log)$',t) or '*' in t or '{' in t: continue
        b=t.split('.')[-1]
        if b not in ix: print(i,t)
        elif all('/' in x[1] for x in ix[b]): print(i,t,'ONLY SCRATCH',ix[b][0][1])

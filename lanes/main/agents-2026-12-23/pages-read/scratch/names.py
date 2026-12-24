# names in backticks of a page, per line, with the number of declarations of that name in the library
import re,sys,pickle
ix=pickle.load(open('/tmp/claude-1002/s/862958720427/scratchpad/ix.pkl','rb'))
seen=set()
for i,l in enumerate(open(sys.argv[1]).read().split('\n'),1):
    for t in re.findall(r'`([^`]+)`',l):
        t=t.rstrip('\\*')
        if t in seen or '/' in t or ' ' in t or '(' in t or re.search(r'\.(md|lean|py|c)$',t): continue
        seen.add(t)
        b=t.split('.')[-1]; c=[x for x in ix.get(b,[]) if ('.'+x[0]).endswith('.'+t)]
        lib=[x for x in c if '/' not in x[1]]
        if len(lib)!=1: print(i,t,'LIB',len(lib),[x[0]+'@'+x[1] for x in lib][:6],'' if lib else [x[1] for x in c][:3])

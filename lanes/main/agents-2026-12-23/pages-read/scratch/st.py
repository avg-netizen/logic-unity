# st.py CHECKFILE from to [chars]: doc and statement of the names a..b of a check file (PageM.lean, Names.lean), by full name
import re,sys,pickle
ix=pickle.load(open('/tmp/claude-1002/s/862958720427/scratchpad/ix.pkl','rb'))
N=list(dict.fromkeys(re.findall(r'^#check @(\S+)',open(sys.argv[1]).read(),re.M)))
a,b=int(sys.argv[2]),int(sys.argv[3]); c=int(sys.argv[4]) if len(sys.argv)>4 else 900
print(len(N),'names')
for i,n in list(enumerate(N))[a:b]:
    h=[x for x in ix.get(n.split('.')[-1],[]) if x[0]==n or (x[0].endswith(n) or n.endswith(x[0])) and '/' not in x[1]]
    if not h: print(f'### {i} {n} NOT IN INDEX'); continue
    x=h[0]; print(f'### {i} {n} [{x[1]}:{x[2]}]\n{x[4][:c]}\n{x[5][:c]}')

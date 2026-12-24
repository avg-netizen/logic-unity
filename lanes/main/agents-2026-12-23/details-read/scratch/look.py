# look.py [-m modulepattern] name...: statements of the names from the index
import pickle,sys,re
ix=pickle.load(open('/tmp/claude-1002/s/862958720427/scratchpad/ix.pkl','rb'))
a=sys.argv[1:]; pat=''
if a[0]=='-m': pat=a[1]; a=a[2:]
for n in a:
    b=n.split('.')[-1]; c=[x for x in ix.get(b,[]) if (n==b or ('.'+x[0]).endswith('.'+n))]
    d=[x for x in c if re.search(pat,x[1])] or c
    d=[x for x in d if '/' not in x[1]] or d
    if not d: print('=== '+n+' NONE'); continue
    for x in d[:4]: print(f'=== {x[0]} [{x[1]}:{x[2]}]{" of %d"%len(d) if len(d)>4 else ""}\n{x[4][:900]}\n{x[5][:1100]}')

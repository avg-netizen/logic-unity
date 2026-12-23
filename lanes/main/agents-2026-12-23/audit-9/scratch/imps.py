import re,glob,sys,os
D='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
imp={}
for f in glob.glob(D+'RoadCrossRoot*.lean'):
    n=os.path.basename(f)[13:-5]
    imp[n]=[x for x in re.findall(r'^import LogicUnity\.CrossRepo\.RoadCrossRoot(\w*)',open(f).read(),re.M)]
def down(n,s=None):
    s=set() if s is None else s
    for m in imp.get(n,[]):
        if m not in s: s.add(m);down(m,s)
    return s
rev={n:[m for m in imp if n in down(m)] for n in sys.argv[1:]}
for n in sys.argv[1:]:
    print(n,'imports',imp.get(n),'\n   needs Main*:',[x for x in down(n) if x.startswith('Main')],'\n   used by',sorted(rev[n]) if len(rev[n])<60 else len(rev[n]))
if not sys.argv[1:]:
    d=down('Main')|{'Main'}
    print('not imported by Main:',sorted(set(imp)-d)); print('imported, Ops/Uniq/Plain/Wqo:',sorted(x for x in d if re.match('Ops|Uniq|Plain|WqoW|WqoX|WqoY|Fast',x)))

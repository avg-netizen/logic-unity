import re,collections,sys
L=open('/home/other/.cache/logic-unity-scratch/read-count/Deps.log').read()
A='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
sets={}
for s in re.split(r'ROOT ',L)[1:]:
    root=s.split('\n')[0].split('.')[-1]; sets[root]=[l.split('\t') for l in s.split('\n')[1:] if l.count('\t')==3]
def show(rows,note):
    note=open(A+note).read()
    print(len(rows), dict(collections.Counter(r[0] for r in rows)))
    bym=collections.defaultdict(list)
    for k,m,n,w in rows:
        if k in('thm','def'): bym[m].append((k,n.replace('LogicUnity.CrossRepo.RoadFree.','').replace('LogicUnity.CoreTwo.','C2.'),w))
    for m in bym:
        print('\n##',m,len(bym[m]))
        for k,n,w in bym[m]:
            if re.search(r'\._|proof_|match_|eq_\d|sizeOf|noConfusion|injEq|\.rec|casesOn|below|brecOn',n) and w=='[]': continue
            named = re.search(r'`'+re.escape(n.replace('C2.',''))+r'`',note) is not None
            print(('  ' if named else '- ')+k,n,w if w!='[]' else '')
print({k:len(v) for k,v in sets.items()})
if __name__=='__main__': show(sets[sys.argv[1]],sys.argv[2])

# gemdoc.py: (1) places in the documents that cite a note A-R or a module by Gemini; (2) our theorems named there that rest on one, by which module (full closure)
import json,re,glob,collections,os
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
O='/home/other/.cache/logic-unity-scratch/explore-1-B/'; j=json.load(open('/tmp/claude-1002/s/862958720427/scratchpad/gem.json')); G=set(j['prod'])
N={int(k[3:]):v for k,v in j['notes'].items()}
docs=['ROADMAP.md','ROADMAP-DETAILS.md','I1-PROGRAMME.md']+sorted(glob.glob('lanes/main/*/EXPOSITION.md'))+['lanes/main/cross-root/STATE.md','lanes/main/stage-3/STATE.md','lanes/main/cross-root/START-HERE.md']
dup=json.load(open(O+'dupnames.json')) if os.path.exists(O+'dupnames.json') else None
out=[]
for f in docs:
    for n,l in enumerate(open(f),1):
        hit=set()
        for m in re.finditer(r'A-R(\d+)(?:\]\([^)]*\))?(?:\s*(?:–|-|to|through)\s*(?:\[)?(?:A-R)?(\d+))?',l):
            a=int(m[1]); b=int(m[2]) if m[2] and a<int(m[2])<a+60 else a
            for k in range(a,b+1):
                if k in N: hit.add((m.start(),'A-R%d'%k))
        for m in re.finditer(r'\w+',l):
            if m[0] in G: hit.add((m.start(),m[0]))
        # one entry for each clause
        for p,h in sorted(hit):
            c=l[max(0,p-230):p+130].replace('\n',' '); 
            out.append((f,n,h,'reports' if re.search(r'(?i)report',c) else 'settled','reader' if re.search(r'second reader|N:audit|audited|A-R\d+ audit',c) else '-',c))
json.dump(out,open(O+'places.json','w'))
c=collections.Counter((x[0],x[3],x[4]) for x in out)
for k,v in sorted(c.items()): print(k,v)
print(len(out),'citations on',len({x[:2] for x in out}),'lines')
for f in docs:
    d=collections.defaultdict(list)
    for x in out:
        if x[0]==f: d[x[1]].append(x[2]+('(r)' if x[3]=='reports' else ''))
    print('\n##',f); [print('  ',n,sorted(set(v))[:14],len(set(v))) for n,v in d.items()]

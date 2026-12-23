"""Print the statement (with its comment) of every name in square brackets on the page stage-3/EXPOSITION.md."""
import re,glob
R='/home/other/storage/projects/palace2/projects/logic-unity/'
t=open(R+'lanes/main/stage-3/EXPOSITION.md').read()
names=[]
for b in re.findall(r'\[([^\]]*`[^\]]*)\]',t):
    for n in re.findall(r'`([^`]+)`',b):
        if n not in names: names.append(n)
files=sorted(glob.glob(R+'lean/LogicUnity/CrossRepo/RoadCrossRootMain*.lean'))+sorted(glob.glob(R+'lanes/main/agents-2026-12-23/audit-*/scratch/*.lean'))+sorted(glob.glob(R+'lean/LogicUnity/CrossRepo/*.lean'))
src={f:open(f).read() for f in dict.fromkeys(files)}
for n in names:
    s=n.split('.')[-1]; hits=[]
    for f,x in src.items():
        for m in re.finditer(r'(?m)^(?:/--(?:(?!-/)[\s\S])*-/\n)?(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:theorem|def|structure|abbrev|instance|lemma) (?:[\w.]*\.)?'+re.escape(s)+r'(?![\w\'.])[\s\S]*?(?=\n\n|\Z)',x):
            hits.append((f,x[:m.start()].count('\n')+1,m.group(0)))
    main=[h for h in hits if 'RoadCrossRootMain' in h[0] or 'audit-' in h[0]] or hits
    print('=====',n,len(hits))
    for f,l,b in main[:4]:
        c=b.split(':= by\n')[0] if ':= by\n' in b else b
        print('--',f.split('/')[-1],l); print(c[:1500])

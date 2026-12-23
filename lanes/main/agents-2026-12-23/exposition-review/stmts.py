import re,sys,glob
names=sys.argv[1:]
if names[0]=='-f':
    t=open(names[1]).read(); s=[]
    for b in re.findall(r'\[([^\]]+)\]',t):
        for n in re.findall(r'`([^`]+)`',b):
            if n not in s: s.append(n)
    names=s
files=glob.glob('lean/LogicUnity/CrossRepo/RoadCrossRoot*.lean')+glob.glob('lean/LogicUnity/TrackA/RawBLP.lean')+glob.glob('lean/LogicUnity/CrossRepo/Raw*.lean')+glob.glob('lean/LogicUnity/CrossRepo/Dot*.lean')
src={f:open(f).read() for f in files}
for n in names:
    print('=====',n)
    pat=re.compile(r'^(?:@\[[^\]]*\] *)?(?:noncomputable |private |protected )*(?:theorem|lemma|def|abbrev|inductive|structure|private inductive) '+re.escape(n)+r'(?![\w\'.])',re.M)
    for f,t in src.items():
        for m in pat.finditer(t):
            # doc comment before
            j=m.start(); d=''
            pre=t[:j].rstrip()
            if pre.endswith('-/'): d=pre[pre.rfind('/--'):] if pre.rfind('/--')>=0 else ''
            e=t.find(':= ',j); e2=t.find('\n\n',j)
            body=t[j:(e2 if e2>0 else j+1500)]
            print('--',f.split('/')[-1],t[:j].count('\n')+1); print(d[-600:]); print(body[:1400])

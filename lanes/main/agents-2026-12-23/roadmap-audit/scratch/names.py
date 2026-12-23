# every path, A-R number and `name` of ROADMAP.md: does it exist? run from the repo root
import re,os,sys
t=open(sys.argv[1] if len(sys.argv)>1 else 'ROADMAP.md').read().split('\n')
src={}
for d,_,fs in os.walk('lean/LogicUnity'):
    for f in fs:
        if f.endswith('.lean'): src[f[:-5]]=open(os.path.join(d,f),errors='ignore').read()
alltext='\n'.join(src.values())
decl=set()
for m in re.finditer(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque)\s+([^\s:({\[]+)',alltext,re.M):
    decl.add(m[1].split('.')[-1])
words=set(re.findall(r"[^\s()\[\]{},:;`⟨⟩]+",alltext))
inbox='/home/other/storage/projects/palace2/'
for i,l in enumerate(t,1):
    for m in re.finditer(r'\]\(([^)]+)\)',l):
        if not m[1].startswith('http') and not os.path.exists(m[1]): print(i,'LINK',m[1])
    for a,b in re.findall(r'A-R(\d+)(?:[–-]+(?:A-R)?(\d+))?',l):
        for n in (a,b):
            if n and not os.path.exists(f'tracks/A-reflection-algebra/notes/A-R{n}.md'): print(i,'NOTE A-R',n)
    for m in re.finditer(r'`([^`]+)`',l):
        x=m[1]
        if '/' in x or x.endswith('.md'):
            if '{' in x or '…' in x: continue
            if not (os.path.exists(x) or os.path.exists(inbox+x)): print(i,'PATH',x)
            continue
        for y in re.split(r'[,\s]+',x):
            y=y.strip('()')
            if not re.match(r"^[A-Za-z_][\w.'*]*$",y) or len(y)<3: continue
            last=y.rstrip('*').split('.')[-1]
            if y.endswith('*'):
                if not any(k.startswith(y[:-1]) or k.startswith('RoadCrossRoot'+y[:-1]) for k in src): print(i,'MODULES',y)
            elif last in decl or y in src or 'RoadCrossRoot'+y in src: pass
            else: print(i,'ONLY WORD' if last in words else 'NAME?',y)

"""cited.py: every theorem named in cross-root/LOG.md (from 22 December on), in cross-root/README.md, or in bold in a module docstring, with its statement; by module."""
import re,glob,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'; B=R+'lean/LogicUnity/CrossRepo/'
log=open(R+'lanes/main/cross-root/LOG.md').read(); log=log[log.find('The limit rule, state 22 December'):]
txt=log+open(R+'lanes/main/cross-root/README.md').read()+open(R+'lanes/main/cross-root/EXPOSITION.md').read()
names=set()
for s in re.findall(r'`([^`\n]+)`',txt): names|=set(re.findall(r'[A-Za-z][\w.\']*',s))
out={}; tot=0
for p in sorted(glob.glob(B+'RoadCrossRoot*.lean')):
    m=p[len(B)+13:-5]; t=open(p).read()
    if m.startswith('Main'): continue
    bold=set()
    for d in re.findall(r'/-!.*?-/',t,flags=re.S):
        for s in re.findall(r'\*\*(.*?)\*\*',d,flags=re.S): bold|=set(re.findall(r'[A-Za-z][\w.\']*',s))
    boldthm=set(re.findall(r'/-- \*\*(?:(?!-/).)*-/\s*theorem ([\w.\']+)',t,flags=re.S))
    for x in re.finditer(r'^(?:private |protected )?theorem ([\w.\']+)(.*?)(?= :=( |\n|$)|\n  \| )',t,flags=re.S|re.M):
        n=x.group(1); s=n.split('.')[-1]
        if n in names or s in names or n in bold or s in bold or n in boldthm:
            out.setdefault(m,[]).append((n,' '.join(x.group(2).split()))); tot+=1
sel=sys.argv[1:] 
for m,l in out.items():
    if sel and not any(re.fullmatch(q,m) for q in sel): continue
    print('##',m)
    v=re.findall(r'^variable .*',open(B+'RoadCrossRoot'+m+'.lean').read(),flags=re.M)
    if v: print('  var',' '.join(v)[:400])
    for n,s in l: print('-',n,s)
if not sel or sel==['count']: print(tot,'theorems in',len(out),'modules',file=sys.stderr)

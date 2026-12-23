#!/usr/bin/env python3
# cited4.py (from claims-audit-3): is every back-quoted Lean name of the audited texts declared somewhere in the CROSS-ROOT modules (committed state)?
import re,subprocess,glob,sys
sys.dont_write_bytecode=True
R='/home/other/storage/projects/palace2/projects/logic-unity/'
def show(p): return subprocess.run(['git','-C',R,'show',p],capture_output=True,text=True,check=True).stdout
A='lanes/main/agents-2026-12-23/'
O=set(show('ac07cf8:lanes/main/cross-root/LOG.md').splitlines())
T={'LOG, new and changed paragraphs':'\n'.join(l for l in show('b055398:lanes/main/cross-root/LOG.md').splitlines() if l not in O),
   'README':show('b055398:lanes/main/cross-root/README.md').split('## Names that changed')[0]}
for c,d,f in [('8121bc2','shortest-beyond','NOTE'),('c93b0c8','tape-tool','README'),('c93b0c8','tool-2','NOTE'),('bda8af1','tree-reader','NOTE'),('5fdb5db','class-ops','NOTE'),('b055398','expo-table','NOTE')]: T[d]=show(f'{c}:{A}{d}/{f}.md')
for m in ('Main','Tool','ToolMain'): T[m]=show(f'c93b0c8:lean/LogicUnity/CrossRepo/RoadCrossRoot{m}.lean')
src=subprocess.run(['git','-C',R,'grep','-hE','(def|theorem|abbrev|inductive|structure|instance|class) ','b055398','--','lean/LogicUnity/CrossRepo'],capture_output=True,text=True).stdout
src='\n'.join(m[0] for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:(?:noncomputable|private|protected|partial|local) )*(?:def|theorem|abbrev|inductive|structure|instance|class) [^ :({\[\n]+',src,re.M))
D={l.split()[-1] for l in src.splitlines()}; L={d.split('.')[-1] for d in D}
for k,t in T.items():
    t=re.sub(r'```.*?```','',t,flags=re.S)
    q=[x.split()[0] for x in re.findall(r'`([^`\n]+)`',t) if x.strip()]
    n=sorted({x for x in q if re.fullmatch(r"[A-Za-z][\w'.]*[\w']",x) and '_' in x or re.fullmatch(r"[a-z]+[A-Z]\w*",x)})
    print(k,len(n),'names; not declared:',[x for x in n if x not in D and x.split('.')[-1] not in L])

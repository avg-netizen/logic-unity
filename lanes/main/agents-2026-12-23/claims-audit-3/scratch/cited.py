#!/usr/bin/env python3
# cited.py: is every back-quoted Lean name of the audited texts declared somewhere in the CROSS-ROOT modules (committed state)?
import re,subprocess,glob,sys
sys.dont_write_bytecode=True
R='/home/other/storage/projects/palace2/projects/logic-unity/'
def show(p): return subprocess.run(['git','-C',R,'show',p],capture_output=True,text=True,check=True).stdout
A='lanes/main/agents-2026-12-23/'
T={'LOG':show('ac07cf8:lanes/main/cross-root/LOG.md').split('## Later paragraphs')[1],'README':show('ac07cf8:lanes/main/cross-root/README.md').split('## Names that changed')[0]}
for c,d,f in [('e94f350','tape-normal','NOTE'),('8445da0','shortest-tape','NOTE'),('f7229bb','long-literals','NOTE'),('d5bdfe7','fast-reader','NOTE'),('ac07cf8','marker-choice','NOTE'),('61623da','tape-tool','README')]: T[d]=show(f'{c}:{A}{d}/{f}.md')
src=subprocess.run(['git','-C',R,'grep','-hE','(def|theorem|abbrev|inductive|structure|instance|class) ','ac07cf8','--','lean/LogicUnity/CrossRepo'],capture_output=True,text=True).stdout
src='\n'.join(m[0] for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:(?:noncomputable|private|protected|partial|local) )*(?:def|theorem|abbrev|inductive|structure|instance|class) [^ :({\[\n]+',src,re.M))
D={l.split()[-1] for l in src.splitlines()}; L={d.split('.')[-1] for d in D}
for k,t in T.items():
    t=re.sub(r'```.*?```','',t,flags=re.S)
    q=[x.split()[0] for x in re.findall(r'`([^`\n]+)`',t) if x.strip()]
    n=sorted({x for x in q if re.fullmatch(r"[A-Za-z][\w'.]*[\w']",x) and '_' in x or re.fullmatch(r"[a-z]+[A-Z]\w*",x)})
    print(k,len(n),'names; not declared:',[x for x in n if x not in D and x.split('.')[-1] not in L])

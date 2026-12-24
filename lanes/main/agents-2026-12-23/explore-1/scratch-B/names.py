# names.py FILE...: every name in backquotes of the pages: is it a module, a declared name (last part), a file, or nothing? Reads Lean as text.
import re,os,sys,glob,pickle
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
C='/home/other/.cache/logic-unity-scratch/explore-1-B/names.pkl'
if not os.path.exists(C):
    decl={};mods=set()
    pat=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+([^\s:({\[]+)',re.M)
    fld=re.compile(r'^\s+\(?([A-Za-z_][\w\'₀-₉]*)\)?\s*(?::|\{|\(|\[)',re.M); ctor=re.compile(r'\|\s*([A-Za-z_][\w\']*)')
    tok=set()
    for d,_,fs in os.walk('lean/LogicUnity'):
        for f in fs:
            if f.endswith('.lean'):
                p=os.path.join(d,f); mods.add(f[:-5]); t=open(p,errors='replace').read()
                for n in pat.findall(t): decl.setdefault(n.split('.')[-1],set()).add(f[:-5])
                for n in fld.findall(t)+ctor.findall(t): tok.add(n)
    pickle.dump((decl,mods,tok),open(C,'wb'))
decl,mods,tok=pickle.load(open(C,'rb'))
import subprocess
files=set(subprocess.run(['git','ls-files'],capture_output=True,text=True).stdout.split('\n')); base={os.path.basename(f) for f in files}
for p in sys.argv[1:]:
    t=open(p).read(); bad={};n=0
    for ln,l in enumerate(t.split('\n'),1):
        for q in re.findall(r'`([^`]+)`',l):
            if re.fullmatch(r"[A-Za-z_][\w.'₀-₉⁰-⁹∞]*",q) is None: 
                if '/' in q and ' ' not in q and '*' not in q and '{' not in q and '…' not in q and '<' not in q:
                    n+=1
                    c=q.rstrip('/')
                    if not any(os.path.exists(os.path.join(b,c)) for b in('.',os.path.dirname(p),'lean/LogicUnity/CrossRepo','lean','lanes/main','lanes/main/agents-2026-12-23','../..','lean/LogicUnity')): bad.setdefault('PATH '+q,[]).append(ln)
                continue
            n+=1; last=q.split('.')[-1]
            if q in mods or last in decl or last in mods or last in tok or q in base or os.path.exists(q): continue
            if q.endswith(('.lean','.md','.py','.sh','.log','.txt','.tsv')) and (os.path.basename(q) in base): continue
            bad.setdefault(q,[]).append(ln)
        for x in re.findall(r'\bN:([\w-]+)',l):
            if not (os.path.exists(f'lanes/main/agents-2026-12-23/{x}/NOTE.md') or x=='x'): bad.setdefault('N:'+x,[]).append(ln)
    print(f'== {p}: {n} names, {len(bad)} not found'); 
    for k,v in sorted(bad.items(),key=lambda z:z[1][0]): print('  ',k,v[:6])

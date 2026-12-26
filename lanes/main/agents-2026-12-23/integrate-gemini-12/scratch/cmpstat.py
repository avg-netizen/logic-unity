"""cmpstat.py INBOX: every theorem/def statement quoted in a Gemini memo is looked for (white space removed) in the Lean file of that memo."""
import re,sys,os,glob
I=sys.argv[1]
def nz(s): return re.sub(r'\s+','',s)
for f in sorted(glob.glob(I+'/2026-12-25-*gemini*.md')):
    if not any(k in f for k in ('1656-','1731-','1725-','1722-gemini-recover-app','1719-','1736-','1625-')): continue
    t=open(f).read(); mods=[m for m in dict.fromkeys(re.findall(r'(Gemini\w+)\.lean',t)) if os.path.exists(f'{I}/{m}.lean')]
    if not mods: print('NO MODULE',os.path.basename(f)); continue
    L={m:nz(open(f'{I}/{m}.lean').read()) for m in mods}
    n=0; miss=[]
    for b in re.findall(r'```lean\n(.*?)```',t,flags=re.S):
        b=re.sub(r'--.*','',b); b=re.sub(r'/-.*?-/','',b,flags=re.S)
        for s in re.split(r'\n(?=(?:theorem|lemma|def|abbrev|noncomputable def|structure)\b)','\n'+b):
            s=re.sub(r'\n(namespace|end|open)\b.*','',s).strip()
            if not re.match(r'(theorem|lemma|def|abbrev|noncomputable def)',s): continue
            n+=1; x=nz(s)
            if not any(x in v or x.replace('LogicUnity.CrossRepo.'+m+'.','') in v for m,v in L.items()): miss.append(s.split('\n')[0][:110])
    print(n,'quoted,',len(miss),'not literal',os.path.basename(f)[11:],mods[0]); [print('     ',m) for m in miss]

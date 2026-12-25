"""cmpstat2.py INBOX: for the statements that cmpstat.py does not find literally: name in the file, and each binder and the conclusion of the memo looked up in the file's version (theorem head or variable lines)."""
import re,sys,os,glob
I=sys.argv[1]
nz=lambda s:re.sub(r'\s+','',s)
def split(s):
    s=re.sub(r'^\S+\s+\S+','',s.strip(),count=1); out=[];d=0;cur=''
    for i,c in enumerate(s):
        if c in '([{⟨': d+=1
        if d==0 and c==':' : return out,s[i+1:]
        cur+=c
        if c in ')]}⟩':
            d-=1
            if d==0: out.append(cur.strip()); cur=''
    return out,''
for f in sorted(glob.glob(I+'/2026-12-25-*gemini*.md')):
    if 'recover' in f: continue
    t=open(f).read(); mods=[m for m in dict.fromkeys(re.findall(r'(Gemini\w+)\.lean',t)) if os.path.exists(f'{I}/{m}.lean')]
    raw={m:open(f'{I}/{m}.lean').read() for m in mods}
    for b in re.findall(r'```lean\n(.*?)```',t,flags=re.S):
        b=re.sub(r'--.*','',b)
        for s in re.split(r'\n(?=(?:theorem|lemma)\b)','\n'+b):
            s=re.sub(r'\n(namespace|end|open|abbrev|noncomputable)\b.*','',s,flags=re.S).strip()
            if not re.match(r'(theorem|lemma)',s) or any(nz(s) in nz(v) for v in raw.values()): continue
            nm=s.split()[1].split('.')[-1].rstrip(':'); hit=None
            for m,v in raw.items():
                h=re.search(r'^(?:@\[.*?\] )?(?:theorem|lemma) (?:\S*\.)?'+re.escape(nm)+r'\b(?!\')(.*?):=',v,re.S|re.M)
                if h: hit=(m,h[1],nz('\n'.join(re.findall(r'^variable.*(?:\n[ \t].*)*',v,re.M)))); break
            if not hit: print('NOT FOUND',nm); continue
            B,c=split(s); H=nz(hit[1]); miss=[x for x in B if nz(x) not in H and nz(x) not in hit[2]]
            print(nm,'conclusion','same' if nz(c) in H else 'DIFFERS','; binders elsewhere:',miss)
            if nz(c) not in H: print('   memo',nz(c)[:420]); print('   file',H[-420:])

"""memo_vs_lean.py: every theorem statement in the ```lean blocks of the memos against the statement in the module (whitespace and namespace prefixes removed)."""
import re,glob,os
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
def norm(s):
    s=re.sub(r'/-.*?-/','',s,flags=re.S); s=re.sub(r'--.*','',s)
    s=re.sub(r'\b(RealizeAbstractTables|RealizeQiSource|LaverTable|Order|Ordinal(?=\.lt)|GeminiRecover\w+|DotRecover\w+)\.','',s)
    return re.sub(r'\s+','',s)
def stm(t):
    d={}
    t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--.*','',t)
    ms=list(re.finditer(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected )?theorem\s+(\S+)',t,re.M))
    for i,m in enumerate(ms):
        b=t[m.end():ms[i+1].start() if i+1<len(ms) else len(t)]
        b=b.split(':=')[0]; b=re.split(r'\n\s*(?:def|inductive|abbrev|noncomputable|end|section)\b|\n\n(?=\S)',b)[0] if ':=' not in b else b
        d.setdefault(m[1],norm(b))
    return d
for memo in sorted(glob.glob(I+'2026-12-25-*-gemini-recover-*.md')):
    t=open(memo).read(); ln=re.search(r'(GeminiRecover\w+)\.lean',t)
    if not ln: print(os.path.basename(memo),'NO FILE'); continue
    c=[x for x in re.findall(r'(GeminiRecover\w+)\.lean',t)]; key=''.join(w.capitalize() for w in memo[:-3].split('gemini-recover-')[1].split('-'))
    f=[x for x in c if x[13:].lower()==key.lower()] or [ln[1]]
    L=stm(open(I+f[0]+'.lean').read()); B='\n'.join(re.findall(r'```lean\n(.*?)```',t,re.S)); M=stm(B)
    eq=[n for n in M if n in L and L[n]==M[n]]; df=[n for n in M if n in L and L[n]!=M[n]]; no=[n for n in M if n not in L]
    print(f'{f[0][13:]}: {len(M)} in memo, same {len(eq)}, differ {df}, not in file {no}')
    for n in df: print('   M',n,M[n][:700]); print('   L',n,L[n][:700])

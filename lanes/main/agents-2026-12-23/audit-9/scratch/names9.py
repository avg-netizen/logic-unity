"""names.py: every name in backticks in the audited texts that is not declared in RoadCrossRoot*.lean (or CrossRepo), nor a constructor or field"""
import re,glob,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
A=R+'lanes/main/agents-2026-12-23/'
C='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/'
lanes=['new-saving','fast-compare']
mods=[re.search(r'RoadCrossRoot(\w+)',p).group(1) for p in glob.glob(R+'lean/LogicUnity/CrossRepo/RoadCrossRoot*.lean')]
decl=set(mods); src={}
for p in glob.glob(R+'lean/LogicUnity/CrossRepo/*.lean'):
    t=open(p).read()
    if 'RoadCrossRoot' in p: src[re.search(r'RoadCrossRoot(\w*)',p).group(1)]=t
    for m in re.finditer(r'(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial )*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|axiom)\s+([^\s:({\[]+)',t):
        n=m.group(1); decl.add(n); decl.add(n.split('.')[-1])
    for m in re.finditer(r'(?m)^\s*\|\s*(\w+)',t): decl.add(m.group(1))
    if 'RoadCrossRoot' in p:
        for m in re.finditer(r'(?m)^\s+(\w+)\s*(?:\([^)]*\)\s*)*:',t): decl.add(m.group(1))
log=open(R+'lanes/main/cross-root/LOG.md').read().split('\n')
texts={'LOG:%d'%(i+1):l for i,l in enumerate(log) if i+1 in (90,94)}
for l in lanes:
    texts['note '+l]=open(A+l+'/NOTE.md').read()
    texts['claim '+l]=open(sorted(glob.glob(C+'*-claude-opus56-'+l+'.md'))[-1]).read()
texts['EXPOSITION']=open(R+'lanes/main/cross-root/EXPOSITION.md').read()
texts['README']=open(R+'lanes/main/cross-root/README.md').read()
aud='UniqMove UniqTall UniqRange OpsNote OpsNoteFast OpsNoteLaw OpsNoteRun OpsCall OpsBlockCall OpsLate Main MainClass MainMore'.split()
for m in aud: texts['module '+m]='\n'.join(re.findall(r'/-.*?-/',src[m],flags=re.S))
for k,t in texts.items():
    bad=[]
    for q in re.findall(r'`([^`\n]+)`',t):
        if re.fullmatch(r"[A-Za-z_][\w.'₀-₉]*",q):
            if q in decl or q.split('.')[-1] in decl or len(q)<3: continue
            bad.append(q)
    print(k,'|',sorted(set(bad)))

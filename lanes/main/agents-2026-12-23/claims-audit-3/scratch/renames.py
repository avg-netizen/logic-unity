#!/usr/bin/env python3
# renames.py: does eede9dd change names only? Apply the word-wise renamings to the old text and compare tokens.
import re,subprocess
R='/home/other/storage/projects/palace2/projects/logic-unity'
C='eede9dd'
def sh(*a): return subprocess.run(['git','-C',R,*a],capture_output=True,text=True,check=True).stdout
M=dict([('Ends','EndTape'),('St','OpenRow'),('Single','OneOpen'),('node_mem','node_has'),('inc_san','inc_san_all'),('Same','SameAll'),('Kept','CoreOr'),('Ext','AnsExt'),('lowT','lowTm'),('Tri','Ans3')])
W=r"[A-Za-z_][\w'!?]*"
tok=lambda s: re.findall(W+r'|\d+|\S',s)
fs=[l.split('\t') for l in sh('diff','--name-status',C+'^',C).splitlines()]
for st,f in [x[:2] for x in fs]:
    if not f.endswith('.lean'): print(st,f); continue
    if st!='M': print(st,f); continue
    a,b=tok(sh('show',f'{C}^:{f}')),tok(sh('show',f'{C}:{f}'))
    if len(a)!=len(b): print('LENGTH DIFFERS',f,len(a),len(b)); continue
    d={}; bad=[]
    for x,y in zip(a,b):
        if x!=y:
            d[(x,y)]=d.get((x,y),0)+1
            if M.get(x)!=y: bad.append((x,y))
    left=sorted({x for x,y in zip(a,b) if x==y and x in M})
    print('OK ' if not bad else 'BAD',f.split('RoadCrossRoot')[-1],d,'bad',bad[:5],'unrenamed',left)
# exact text, white space included
for f in [x[1] for x in fs if x[0]=='M' and x[1].endswith('.lean')]:
    a,b=sh('show',f'{C}^:{f}'),sh('show',f'{C}:{f}')
    a2=re.sub(r"(?<![\w'!?.])("+'|'.join(M)+r")(?![\w'!?])",lambda m: 'Ends' if m[1]=='Ends' and 'LeafAsk' in f else M[m[1]],a)
    print('exact' if a2==b else 'exact text differs',f.split('RoadCrossRoot')[-1])
    if a2!=b:
        import difflib
        for l in list(difflib.unified_diff(a2.splitlines(),b.splitlines(),lineterm='',n=0))[:8]: print('   ',l[:200])

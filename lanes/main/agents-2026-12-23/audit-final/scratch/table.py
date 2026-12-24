# table.py: from Walk.log the reading list: one line per declaration, generated ones dropped, for theorems only the lines of the statement
import re,collections,sys
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/'
def rows(tag):
    out={}
    for l in open('Walk.log'):
        p=l.rstrip('\n').split('\t')
        if p[0]!=tag: continue
        _,k,isp,m,a,b,n=p; a=int(a);b=int(b)
        if a==0 or k in('ctor','rec'): continue
        s=n.split('.')[-1]
        if s in('below','brecOn','casesOn','noConfusion','noConfusionType','recOn','ctorIdx','toCtorIdx','ofNat','ndrec','elim'): continue
        out[(m,a,b)]=(k,n)
    return out
def text(m):
    p=L+m.replace('.','/')+'.lean' if m!='RoadWeakBaseMain' else 'RoadWeakBaseMain.lean'
    return open(p).read().split('\n')
def stmt(m,a,b):
    t=text(m)
    for i in range(a-1,b):
        if re.search(r':=( by)?\s*$|:= by\b|:= mapx_ex|:=\s*$|:= map_ex|:= \w',t[i]): return i+1
    return b
def table(tag):
    r=rows(tag); byf=collections.defaultdict(list)
    for (m,a,b),(k,n) in r.items():
        # a field or part inside a larger declaration is not counted again
        if any(m2==m and a2<=a and b<=b2 and (a2,b2)!=(a,b) for (m2,a2,b2) in r): continue
        e=stmt(m,a,b) if k=='thm' else b
        byf[m].append((a,e,k,n))
    return byf
order=['SynDef','DrvDef','Model','Induct','ClosSeq','FinRec','FinTree','FinCmp','FinNota','FinScript','FinSource','FinCanon','FinBound','TapRow','TapParse','TapLegal']
if __name__=='__main__':
    for tag in 'MN':
        T=table(tag); tot=0; cnt=0
        ks=sorted(T,key=lambda m:(next((i for i,o in enumerate(order) if m.endswith('RoadWeakBase'+o)),99),m))
        for m in ks:
            v=sorted(T[m]); n=sum(e-a+1 for a,e,_,_ in v); tot+=n; cnt+=len(v)
            print(f"{tag} {m.replace('LogicUnity.CrossRepo.','')}: {len(v)} declarations, {n} lines")
            print('    '+', '.join(f"{x.replace('LogicUnity.CrossRepo.','').replace('WeakBase.','').replace('PointerCover.Stack.','')}:{a}"+(f'({e-a+1})' if e>a else '') for a,e,k,x in v))
        print(tag,'TOTAL',cnt,'declarations',tot,'lines\n')

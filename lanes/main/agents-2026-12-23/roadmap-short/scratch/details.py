#!/usr/bin/env python3
"""details.py <old ROADMAP> <out>: writes the details file. Every sentence of the old text is kept unchanged and in order, except the blocks that stand word for word in
the draft (KEEP). Only the layout changes: long table cells become paragraphs under the row's name; lines added here start with "#### " or stand in the head."""
import re,sys
old=open(sys.argv[1]).read().split('\n')
HEAD='''# Details to the roadmap

Everything that `ROADMAP.md` said at commit BASE and that is not in the short version, sentence by sentence and unchanged, under the same headings. Two parts stand only in the short version, word for word: "Decisions of the user, 23 December 2026" and "When to change course". Added here: this paragraph, the small headings (####) and the names of the table columns in front of long cells. Paths are relative to the root of the repository. "This file" in the text means the old roadmap; "near the end" refers to its order.
'''.replace('BASE',sys.argv[3])
KEEP={'## Decisions of the user, 23 December 2026','## When to change course'}
# topic headings: the sentence that begins with the first string opens a new topic
TOP=[('One normal measure; nothing on several.','Names of measures'),('**Comparison** (θ regular','Comparison of iterates and levels'),
('There are V that are not the trace','Small levels'),('**Two small levels with the same κ','Disagreement below κ⁺, and the bound κ⁺ of L[U]'),
('The main theorems can be read in one file','Plain definitions, J-levels, index orders'),('For δ < κ⁺ uniqueness fails for some ample δ','Levels from games and ideals'),
('**Calculus** (θ regular','Calculi for the points of an iterate'),('**All patterns in that finite language**','All patterns in the finite language'),
('**All finite closed sets** (`clos`','Closed sets with sums (`clos`)'),('**Shifts and existential formulas**','Shifts and existential formulas'),
('**Strength of the level of closed sets**','Strength of the level of closed sets'),('**A use that is not needed**','Systems of equations in ordinals'),
('With finitely many relations the test','Finite languages and products'),('**All finite closed sets for this structure**','Closed sets with products (`pcl`, `frl`, `sds`)'),
('Several coherent measures; two-sided strength.','Comparison and names'),('Calculus: a level for order, addition and multiplication;','Calculus'),
('Addition inside the iterates (','Addition, limits and points inside the iterates'),('Membership: with three fixed','Membership and moving maps'),
('Approved by the user on 23 December (decision 6).','(a) Comparison of levels'),('(b) A finite calculus for the iterates with addition;','(b) Finite calculus'),
('**The part that can be stated is one definition','The test as one definition'),
('**The paper proof over RCA₀ is complete','The paper proof'),('**Toward a proof in Lean**','Toward a proof in Lean, calibration, limits')]
used=set()
ABB=re.compile(r'(?:\b(?:Thms?|Cor|Prop|ch|cf|e\.g|i\.e|resp|vs|No|Vol|pp?|arXiv)\.|\b[A-Z]\.)$')
def sentences(t):
    """cut points: after . ? ! (with closing brackets, stars or quotes), before a blank and a capital, bracket, star, backtick or Greek letter; also before ' **'"""
    out=[];s=0
    for m in re.finditer(r'(?:[.?!:][)\]*"”`]*|[\])])\s+(?=[A-Z(\[*`"“ΔΣκδμθωα-ω|])',t):
        a=t[s:m.end()]
        core=t[m.start()] in '.?!'
        if not core and not t.startswith('**',m.end()): continue
        if ABB.search(t[:m.start()+1]): continue
        if a.count('(')>a.count(')') or a.count('[')>a.count(']'): continue
        out.append(a);s=m.end()
    out.append(t[s:]);return [x for x in out if x.strip()]
def topic(x):
    for i,(k,h) in enumerate(TOP):
        if i not in used and x.lstrip().startswith(k): used.add(i);return h
def paras(t,limit=850):
    res=[];cur=''
    for x in sentences(t):
        h=topic(x)
        if h or (cur and (x.lstrip().startswith('**') or len(cur)+len(x)>limit)):
            if cur: res.append(cur.strip());cur=''
        if h: res.append('#### '+h)
        cur+=x
    if cur: res.append(cur.strip())
    return res
out=[HEAD];i=0;keep=False
while i<len(old):
    l=old[i]
    if l.startswith('## '): keep=l in KEEP
    if keep or l.startswith('# '): i+=1;continue
    if l.startswith('|'):
        j=i
        while j<len(old) and old[j].startswith('|'): j+=1
        rows=[[c.strip() for c in r.strip().strip('|').split(' | ')] for r in old[i:j]]
        head=[c.strip() for c in old[i].strip('|').split('|')]
        body=rows[2:]
        if any(len(r)!=len(head) for r in body): sys.exit('cells: '+str([(len(r),r[0][:40]) for r in body if len(r)!=len(head)]))
        if max(len(c) for r in body for c in r)<=700: out+=old[i:j]
        else:
            for r in body:
                out+=['### '+r[0].strip('*') if len(r[0])<90 else '### '+r[0],'']
                for h,c in zip(head[1:],r[1:]):
                    p=paras(c)
                    if p[0].startswith('#### '): out+=[f'*{h}:*','']+sum(([x,''] for x in p),[])
                    else: out+=sum(([x,''] for x in [f'*{h}:* '+p[0]]+p[1:]),[])
        i=j;continue
    if len(l)>1000 and not l.startswith('- '):
        out+=sum(([x,''] for x in paras(l)),[])
    else: out.append(l)
    i+=1
t='\n'.join(out);t=re.sub(r'\n{3,}','\n\n',t).rstrip()+'\n'
miss=[TOP[k][1] for k in range(len(TOP)) if k not in used]
if miss: print('topics not found:',miss)
open(sys.argv[2],'w').write(t);print(len(t.encode()),'bytes',t.count('\n'),'lines; longest line',max(map(len,t.split('\n'))))

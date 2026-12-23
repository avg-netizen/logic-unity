# census table after holds_out: a tape is settled as outside if one of its beginnings is one of the four, or a five-row beginning for which the test says true
import re,sys
from collections import Counter
A='../../'
def rows(l): return l.split(' ')
def load(f):
    for l in open(f):
        w=l.split()
        if '->' not in w: continue
        i=w.index('->')
        r=[x for x in w[:i] if re.fullmatch(r'[\d,]+/\d+',x)]
        a=w[0]
        yield ('in' if '1' in a else 'open' if '?' in a else 'out'),r
B=['0,1,2/1','0,1,2,3/1']
good=set()
for l in open(sys.argv[1]):
    h,f,g=l.split(' | ')
    if ' holds=true ' in h: good.add(tuple(B+f.split()))
four=[]
for st,r in load(A+'census/scratch/k4.txt'):
    if st=='out': four.append(tuple(r))
print('five-row beginnings that pass:',len(good),'; four-row outside:',len(four))
four=set(four)
for f in ['k4.txt','k5.all','k6.all']:
    c=Counter(); bad=0; by=Counter(); D={}
    for st,r in load(A+'census/scratch/'+f):   # a tape may be listed twice: keep the line with an answer
        r=' '.join(r)
        if D.get(r,'open')=='open': D[r]=st
        elif st!='open' and st!=D[r]: print('conflict',r)
    for r,st in D.items():
        r=r.split(' ')
        hit='four' if tuple(r[:4]) in four else 'five' if tuple(r[:5]) in good else ''
        if hit and st=='in': bad+=1
        if hit and st=='open': by[hit]+=1
        c['out' if hit and st!='in' else st]+=1
    print(f,dict(c),'newly settled',dict(by),'contradictions',bad)

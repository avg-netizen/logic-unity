"""dump.py: the canonical tapes of rows-cover/scratch/names.txt as text for Test.lean: one tape per line, rows separated by ';', entries by ',' and the last number after ':'; and what skel.py reads: depth,label."""
import sys,os
S=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(S,'../../rows-cover/scratch'))
import skel
M={'N':'n','AN':'a','ANk':'k','AB':'g','B':'b','C':'c','NB':'nb','NC':'nc'}
f=open(S+'/tapes.txt','w');g=open(S+'/skel.txt','w')
for l in open(os.path.join(S,'../../rows-cover/scratch/names.txt')):
    q=eval(l.split(' ',1)[1],{'s':'s'});U=skel.rows(0,q);keep,par,lab,dr=skel.forest(U);d=[]
    for p in par: d.append(0 if p<0 else d[p]+1)
    f.write(';'.join(','.join(map(str,r))+':'+str(m) for r,m in U)+'\n');g.write(' '.join(f'{a},{M[x]}' for a,x in zip(d,lab))+'\n')

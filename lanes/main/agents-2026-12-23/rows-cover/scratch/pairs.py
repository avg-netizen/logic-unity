"""pairs.py: the pairs of PROOF.md, section 6: values, order, and whether the rows cover (incl3 on two tapes)."""
import subprocess,os,sys,skel
from skel import comp,ecmp,canon,rows
S='s';M=lambda a,b,K=(),w=():('m',a,b,K,w);R=lambda t:('r',t)
one=M(S,S)
P=[('no clause "direct"',R(one),M(S,S,(one,),(0,)),'direct'),
   ('no clause on kid pieces',M(S,one,(S,),(0,)),M(S,S,(M(S,one),one),(0,2,1)),'kid'),
   ('not canonical',R(M(S,S,(S,),(0,1,0,2))),R(M(S,S,(S,),(0,1,0,1))),''),
   ('repeated rows kept: the term embeds, no map',M(S,one,(S,S),(0,1)),M(S,one,(M(S,S,(S,S),(0,1)),),(0,)),'drop')]
for n,p,q,off in P:
    c=ecmp(comp(p,0),comp(q,0));r=[]
    for o in (off,'') if off else ('',):
        skel.OFF=o;skel.OUT='tmp/pair.';skel.write([p,q],[0,1] if c<0 else [0,0] if c==0 else [1,0])
        out=subprocess.run(['./incl3'],env={'OUT':'tmp/pair.'},capture_output=True,text=True,cwd=os.path.dirname(os.path.abspath(__file__))).stdout
        r.append((o or 'all clauses',out.split('\n')[0]))
    print(n,'\n  U',p,'canonical' if canon(p)==p else 'NOT canonical',len(rows(0,p)),'rows\n  V',q,'canonical' if canon(q)==q else 'NOT canonical',len(rows(0,q)),'rows\n  values',comp(p,0),comp(q,0),'U',{-1:'<',0:'=',1:'>'}[c],'V');[print('   ',*x) for x in r]

from ex import *
import subprocess
t='../../tape-tool/tests/'
for f,n in (('epsT','epsT'),('innT','innT'),('C','C'),('rowOne','S1')): print(f,parse(open(t+f+'.txt').read())==tex[n])
cb=E[3:]
def below(P,n,h):
    U=list(cb)
    for _ in range(n+1): U=U+J(1,len(U)+4)[:-1]
    for _ in range(h):
        j=len(U)+4; k=j+2; U=U+eps(j)+six(j,k)[:4]; U=U+place(k+2,k+4,P); m=len(U)+4; U=U+[((3,4,j,k,m,m+1),3)]
    return U
U=below(cb,0,0); U=U+jump(0,cb,cb,len(U)+4); print('computed C C',len(S+U),valid(S+U))
def t2(*a):
    r=subprocess.run(['../../tape-tool/tape.sh',*a],capture_output=True,text=True); return r.stdout
print(t2(show(S+U))[-900:])
for a,b in (('mix','rowOne'),('mix','let')):
    print(a,b); print('\n'.join(l[:120] for l in t2('--cover','@'+t+a+'.txt','@'+t+b+'.txt').split('\n') if not l.startswith('tape')))

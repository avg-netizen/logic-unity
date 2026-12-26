# The bounds of NOTE.md, section 9, as written there, tested on small terms and on arbitrary ordinals as arguments.
# First run: the rows f<F and f<L had z+1 for f, which fails for two points (f of the first point is the second); now z+2.
import sys
from ordinal import *
import ordtest
n1=nat(1); n2=nat(2)
def s(*a):
    r=Z
    for x in a: r=add(r,x)
    return r
M=lambda a: om(om(a))
q=lambda x,y: s(mul(y,y),x,n1)                 # y^2+x+1
Fl=lambda x,y: mul(M(x),add(y,n1))             # w^(w^x)(y+1)
ph1=lambda a,b: ph(add(n1,a),b)
F=[0,0,0,1,0]; L=[0,1,0,0,0]; f=[0,0,0]
up=lambda k: [k[0]+1]+k[1:]
def mid(k,i,v): k=list(k); k[i]=v; return k
rows=[
 ("F<F",[2,2],{0:F,1:up(F)},[Fl,lambda x,y:ph1(x,add(y,n1))],"phi(1,0,0)"),
 ("L<F",[2,2],{0:L,1:up(F)},[q,lambda x,y:ph1(x,add(y,n1))],"phi(1,0,0)"),
 ("F<L",[2,2],{0:F,1:up(L)},[Fl,lambda x,y:ph(n1,q(x,y))],"phi(2,0)"),
 ("L<L",[2,2],{0:L,1:up(L)},[q,lambda x,y:M(q(x,y))],"e0"),
 ("F,F: x,c,y",[2,2],{0:F,1:mid(F,2,1)},[lambda x,y:mul(M(mul(n2,x)),add(y,n1)),lambda x,y:mul(M(add(mul(n2,x),n1)),add(y,n1))],"e0"),
 ("F,F: x,y,c",[2,2],{0:F,1:mid(F,4,1)},[lambda x,y:mul(M(x),add(mul(n2,y),n1)),lambda x,y:mul(M(x),add(mul(n2,y),n2))],"e0"),
 ("F,L: 2x,2y+1",[2,2],{0:F,1:mid(L,2,1)},[lambda x,y:mul(M(mul(n2,x)),add(y,n1)),lambda x,y:mul(M(add(mul(n2,y),n1)),add(x,n1))],"e0"),
 ("F,L: 2x+1,2y",[2,2],{0:mid(F,2,1),1:L},[lambda x,y:mul(M(add(mul(n2,x),n1)),add(y,n1)),lambda x,y:mul(M(mul(n2,y)),add(x,n1))],"e0"),
 ("F<f",[2,1],{0:F,1:up(f)},[Fl,lambda z:ph(n1,add(z,n1))],"phi(2,0)"),
 ("f<F",[2,1],{0:up(F),1:f},[Fl,lambda z:add(z,n2)],"e0"),
 ("F,f: 2x,2z+1",[2,1],{0:F,1:mid(f,2,1)},[lambda x,y:mul(M(mul(n2,x)),add(y,n1)),lambda z:M(add(mul(n2,z),n1))],"e0"),
 ("F,f: 2x+1,2z",[2,1],{0:mid(F,2,1),1:f},[lambda x,y:mul(M(add(mul(n2,x),n1)),add(y,n1)),lambda z:M(mul(n2,z))],"e0"),
 ("L<f",[2,1],{0:L,1:up(f)},[q,lambda z:M(add(z,n1))],"e0"),
 ("f<L",[2,1],{0:up(L),1:f},[lambda x,y:mul(om(n1),q(x,y)),lambda z:add(z,n2)],"w^(w)"),
]
class Hand(Sys):
    def value(self,c,v): return self.fn[c](*v)
for name,ars,d,fn,o in rows:
    h=Hand(d,ars,2); h.fn=fn
    n,b1,b2=Col(h,300).check(); u,b=ordtest.test(h,ars,6000)
    print("%-14s"%name,"program:",show(h.ordinal()),"table:",o,"| terms",n,"failures",len(b1)+len(b2),"| pairs",u,"failures",len(b), (b1[:1],b[:1]) if b1 or b else "")

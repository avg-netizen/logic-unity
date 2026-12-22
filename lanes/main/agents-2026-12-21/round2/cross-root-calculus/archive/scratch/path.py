from tapes import *
T=epsStep
fR=factorRows
def lay(pivot,U,V): return stem+U+relabel(pivot,len(U),V)
root=family(T,0)
U1=bRows(T,0)
j=slot(U1)
S=stem+U1+inscribe(atBlock(fR),fR,T)(j)
# (a)
N2=rawStep(root,0)
assert N2==stem+U1+movePosition(T)(j), 'a'
# (b)
Q2=rawStep(N2,0); assert case(N2)=='M'
B=U1+attach(atBlock([]),T)(j)
k=j+len(T(j))
pivot=slot(U1+attach(pairAt,T)(j))-3
assert Q2==lay(pivot,B,U1), 'b'
assert Q2==stem+U1+attach(atBlock(U1),T)(j)
# (c)
Wr=wRows(T,0)
assert rawStep(stem+U1,0)==stem+Wr and case(stem+U1)=='M'
Q3=rawStep(Q2,0); assert Q3==lay(pivot,B,Wr), 'c'
# (d) prefix
V0=fR+T(slot(fR))
Q4=lay(pivot,B,V0); assert is_prefix(Q4,Q3)
# (e1)
assert case(stem+V0)=='limit' and case(Q4)=='limit'
X1=rawStep(stem+V0,0)[3:]
print('X1'); show(stem+X1,8)
assert rawStep(Q4,0)==lay(pivot,B,X1)
V1=fR+[stub(9)]; assert is_prefix(V1,X1)
# (e2)
assert case(stem+V1)=='M'
X2=rawStep(stem+V1,0)[3:]
print('X2'); show(stem+X2,8)
assert rawStep(lay(pivot,B,V1),0)==lay(pivot,B,X2)
# (e3)
assert case(stem+X2)=='limit'
X3=rawStep(stem+X2,0)[3:]
print('X3'); show(stem+X3,8)
assert rawStep(lay(pivot,B,X2),0)==lay(pivot,B,X3)
V3=fR+[nodeRow(4,9)]; print(is_prefix(V3,X3))
# (e4)
X4=rawStep(stem+V3,0)[3:]
assert rawStep(lay(pivot,B,V3),0)==lay(pivot,B,X4)
V4=fR+[nodeRow(3,9)]; assert is_prefix(V4,X4)
Q5=lay(pivot,B,V4)
assert Q5==stem+U1+attach(atBlock(V4),T)(j)
# (f)
Q6=rawStep(Q5,0); print(case(Q5))
assert Q6==stem+U1+attach(extendBy(fR,extendBy(fR,pairAt)),T)(j), 'f'
# (g)
a=k+len(atBlock(fR)(j,k))
R1=stem+U1+T(j)+atBlock(fR)(j,k)+[readAt(j,k,a)]
assert is_prefix(R1,Q6), 'g'
# (h)
assert case(R1)=='M'
Q7=rawStep(R1,0)
assert Q7==stem+U1+inscribe(atBlock(fR),U1,T)(j), 'h'
assert is_prefix(S,Q7) and len(S)<len(Q7)
print('all ok', len(S), len(Q7))

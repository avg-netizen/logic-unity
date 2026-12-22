from tapes import *
T=epsStep; fR=factorRows
def lay(pivot,U,V): return stem+U+relabel(pivot,len(U),V)
U1=bRows(T,0); j=slot(U1); A=atBlock(fR)
L=lambda jj: inscribe(A,fR,T)(jj)
S=stem+U1+L(j)
Srows=S[3:]
k=j+len(T(j))
# coefficient layer: pivot, base
Bc=U1+attach(A,T)(j); pvc=slot(U1+T(j))-3
assert S==lay(pvc,Bc,fR)
# (a) coefficient initial node -> doubled inscription
X=lay(pvc,Bc,fR+[nodeRow(3,slot(fR))])
print('a case',case(X), X[-1])
Y=rawStep(X,0)
L2=lambda jj: inscribe(A,fR,L)(jj)
print('a ok', Y==stem+U1+L2(j))
kp=j+len(L(j))
Z=S+[back(j,kp)]
print('prefix back', is_prefix(Z,Y), case(Z))
# (c) back row
Zc=rawStep(Z,0)
print('c: rows after S'); show(Zc,len(S))
print('c layer?', [pv for pv in range(0,40) if Zc==lay(pv,Srows+[back(j,kp)],U1)], Zc[:len(Z)]==Z)
# (d) prefix S ++ [nodeRow j (slot S)] ?
cl=S+[nodeRow(j,slot(Srows))]
print('d prefix', [is_prefix(cl,Zc)], Zc[len(S):len(S)+2])
print('c lay', Zc==lay(j-3,Srows,U1))
# (e) closing row over L
ch=rawStep(cl,0); print('e case',case(cl))
jS=slot(Srows)
print('e ok', ch==S+L(jS), is_prefix(S+[stub(jS)],ch))
# (g) stub
St=S+[stub(jS)]; print('g case',case(St))
g=rawStep(St,0); print('g ok', g==lay(1,Srows,Srows))
n4=S+[nodeRow(4,jS)]; print('pre', is_prefix(n4,g), case(n4))
h=rawStep(n4,0)
print('h ok', is_prefix(S+[nodeRow(3,jS)],h), h==S+[mapRow(lambda x: sh(4,len(Srows),x),r) for r in Srows])
# whole thing under the position layer of base U_2
U2=U1+movePosition(T)(j); j2=slot(U2)
BP=U2+attach(atBlock([]),T)(j2); pvP=slot(U2+attach(pairAt,T)(j2))-3
tgt=lay(pvP,BP,Srows+[nodeRow(3,jS)])
print('init layer == atBlock form', tgt==stem+U2+attach(atBlock(Srows+[nodeRow(3,jS)]),T)(j2))
fr=rawStep(tgt,0)
k2=j2+len(T(j2)); As=atBlock(Srows)
R=stem+U2+T(j2)+As(j2,k2)+[readAt(j2,k2,k2+len(As(j2,k2)))]
print('reader prefix', is_prefix(R,fr), case(R))
co=rawStep(R,0)
final=stem+U2+inscribe(As,fR,T)(j2)
print('final proper prefix', is_prefix(final,co), len(final), len(co))

import sys; sys.path.insert(0,'.')
from small import *
D=lambda i: mulp(mulp(Om(i),Om(i)),W)
print('== A-R1177 / A-R1203: the four points')
K=((1,add(D(2),ONE)),); La=((1,add(D(2),((1,((2,add(D(3),ONE)),)),))),)
c=th(La); y=thr(c,K); u=thr(c,add(D(1),y)); w=exp(mulp(u,W))
N.update({c:'c',y:'y',u:'u',w:'w'})
print('c<y<u<w',lt(c,y),lt(y,u),lt(u,w),'| BHO<c',lt(BHO,c),'| u=theta^y(D1)',u==thr(y,D(1)))
print('iota_c(La)=u',iota(c,La)==u)
for a in (c,y,u): print(' mu(%s)='%sh(a),sh(mu(a)),'; y<=',le(y,mu(a)),' u<=',le(u,mu(a)),' w<=',le(w,mu(a)))
print('loc_c(w)',[sh(x) for x in loc(c,w)],'loc_y(w)',[sh(x) for x in loc(y,w)],'loc_u(w)',[sh(x) for x in loc(u,w)])
print('mts_c(w)',[sh(x) for x in mts(c,w)],' all coverings',[[sh(x) for x in s] for s in covers(c,w)],' lex max',[sh(x) for x in lexcov(c,w)])
for s in ((c,u,w),(y,u,w)):
    print([sh(x) for x in s],'printed o =',sh(o(s,mts)),'\n     repaired o =',sh(o(s,lexcov)),'\n     ts(printed)',[sh(x) for x in ts(ONE,o(s,mts))],' ts(repaired)',[sh(x) for x in ts(ONE,o(s,lexcov))])
print('printed equal:',o((c,u,w),mts)==o((y,u,w),mts),' repaired increasing:',lt(o((c,u,w),lexcov),o((y,u,w),lexcov)))
print('h printed   ',[sh(x) for x in h(w,(c,),u,mts)],[sh(x) for x in h(w,(),c,mts)],[sh(x) for x in h(w,(c,),y,mts)])
print('== A-R1395: chain ((e0,1)), value e0*2')
a=e0
t=ONE  # tau=1, tau'=e0, m_n=2
print('mu(e0)=',sh(mu(a)),'rho^e0_1=',sh(rho(a,ONE)),'chi^e0(1)=',chi(a,ONE))
d=S(kap((a,),rho(a,ONE)),dp((a,),rho(a,ONE)),a if chi(a,ONE)==0 else Z)
print('dp(((e0,1)))=',sh(d),' value nu_1=',sh(nu((a,),ONE)),' nu_2=',sh(nu((a,),nat(2))),' value+dp=nu_2:',S(nu((a,),ONE),d)==nu((a,),nat(2)))

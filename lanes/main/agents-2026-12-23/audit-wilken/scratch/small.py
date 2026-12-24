from w21 import *
O1=Om(1)
e0=th(O1); e1=th(add(O1,ONE)); ew=th(add(O1,W)); ew1=th(S(O1,W,ONE)); ew2=th(add(O1,exp(nat(2))))
f20=th(mul(O1,nat(2))); fw0=th(mul(O1,W)); fe=th(mul(O1,e0)); G0=th(mul(O1,O1)); BHO=th(((1,Om(2)),))
N={e0:'e0',e1:'e1',ew:'e_w',ew1:'e_(w+1)',ew2:'e_(w^2)',f20:'phi20',fw0:'phi_w0',fe:'phi_e0_0',G0:'G0',BHO:'BHO'}
sh=lambda x:show(x,N)
if __name__=='__main__':
    for x in [Z,ONE,nat(2),W,add(W,ONE),exp(W),e0,add(e0,ONE),mul(e0,nat(2)),mulp(e0,W),e1,ew,ew1,ew2,f20,fw0,fe,G0,BHO]:
        print(sh(x),'| kappa',sh(kap((),x)),'| wall',sh(wall(x)),end=' ')
        if iseps(x): print('| mu',sh(mu(x)),'| lambda',sh(lam(x)),'| nu_1',sh(nu((x,),ONE)),'| nu_mu',sh(nu((x,),mu(x))),end='')
        print()
    # examples of the paper: localization after Def. 2.32, bar after Def. 2.34
    b=th(S(((1,add(O1,ZERO)) if False else mul(O1,O1)[0],),BHO)); g=th(S(O1,b)); N[b]='G_(BHO+1)'; N[g]='e_(b+1)'
    print('loc 1',[sh(y) for y in loc(ONE,g)],'loc BHO',[sh(y) for y in loc(BHO,g)],'loc b',[sh(y) for y in loc(b,g)])
    eg=th(S(O1,G0,ONE)); 
    print('bar',sh(bar(ONE,mulp(e0,W))),sh(bar(ONE,th(S(O1,W,W)))),sh(bar(ONE,ew2)),sh(bar(ONE,th(S(O1,G0)))),sh(bar(ONE,th(S(O1,G0,W)))),bar(ONE,eg)==th(S(O1,G0)))

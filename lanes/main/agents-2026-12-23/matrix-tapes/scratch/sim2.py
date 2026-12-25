import random,collections; from sim import *
rng=random.Random(11)
for name,s,cap in(('D',DD,130),('p_start',B.P_START,130),('C8',C8,130)):
    st=collections.Counter(); ex={}
    for _ in range(25): run(s,rng,400,cap,st,ex)
    print(name,dict(st),{k:min(v)[:2] for k,v in ex.items()},flush=True)
t=B.P_INIT;X=rd(t)
for k in range(5):
    t2=call(t);Y=answer(t,X,1)
    if nm(rd(t2))!=nm(Y):
        i=[a[:2]==b[:2] for a,b in zip(rd(t2),Y)].index(False); print('p_init, call',k+1,'control',shX(X[-1:]),'first row that differs',i+1,'Qi',shX(rd(t2)[i:i+1]),'outside',shX(Y[i:i+1]))
        C=X[-1];p=piv(C);print(' p',p,'source rows',shX(X[p-1:p+2])); print(' bare copy',shX(copy1(X)[len(X)-1:len(X)+2])); break
    t,X=t2,Y
# lower rows of the outside keys: are the tapes met below D ordered by the same keys?

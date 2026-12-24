# states (i,p,q) at time t; notation b_t = w^2*a_i + w*p + q, size <= 3h(i)+2p+q; budget K+t
def h(k,i): return 2**(k**(i+1))
def run(k,blocks,maxt):
    K=6*h(k,0); i=0; p=h(k,0); q=0; t=0; prev=None; worst=None
    while t<maxt and i<blocks:
        assert 3*h(k,i)+2*p+q<=K+t,('size',i,p,q,t)
        if p<40: assert 2**p*(K+t+q+6-3*h(k,i)-2*p)>=6*h(k,i+1)+6,('inv',i,p,q,t)
        cur=(-i,p,q); assert prev is None or cur<prev; prev=cur
        if q>0:
            # jump over the countdown: q steps, the size falls and the budget grows
            t+=q; q=0
        elif p>0: p-=1; q=K+t+1-3*h(k,i)-2*p; t+=1
        else: i+=1; p=h(k,i); q=0; t+=1; print('k',k,'block',i,'starts at t with',t.bit_length(),'bits; 6h(i) has',(6*h(k,i)).bit_length(),'bits')
    return i,t.bit_length()
for k in (4,5,6,8,10): print(k,run(k,1,10**(10**4)))

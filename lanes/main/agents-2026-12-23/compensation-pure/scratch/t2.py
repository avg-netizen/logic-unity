import r1add as R
o=R.close
def close(w,d):
    X=('X',d); n=0; w0=w; tr=[]
    while True:
        for i,s in enumerate(w):
            if s[0]=='N' and R.cp(s,X,d+1)>0 and not (i and R.cp(w[i-1],s,d+1)==0):
                r=R.rw(s,d+1); t=w[i+1:]
                full=R.add((s,),r,d+1); cur=R.add((s,),t,d+1)
                if R.co(cur,full,d+1)<0:
                    tr.append((i,R.sh(w,d+1))); w=w[:i]+full; n+=1; break
        else: return w
        if n>6: print('LOOP depth',d); [print('  ',i,x) for i,x in tr]; raise SystemExit
R.close=close
for c in range(1,6):
    for d in range(0,4):
        if c+d<=6: R.ords(c,d)
print('no loop')

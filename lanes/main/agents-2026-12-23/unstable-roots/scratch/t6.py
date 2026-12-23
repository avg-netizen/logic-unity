from t4 import *
# five-row roots, deeper
for h in tapes(4):
    if stable(h): continue
    for a in (3,4):
        R=h+(((0,1,2,a,5,6),3),)
        nm,bad=test(R,60,400)
        print(show(R),len(nm),'names',len(bad),'wrong')
        if bad:
            x,y,s=min(bad,key=lambda b:len(b[0][0])+len(b[1][0])); print('    ',x[0],show(x[1]),so(x[2]),'|',y[0],show(y[1]),so(y[2]),'scan',s,flush=True)

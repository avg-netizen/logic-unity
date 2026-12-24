import sys,gen
q=eval(gen.ARGV[1]);U=gen.u.rows(0,q);par,lab=gen.anchors(U);dep=[]
for i,(r,m) in enumerate(U):
    d=0 if par[i]<0 else dep[par[i]]+1;dep.append(d);print(f"{i:3d} {'  '*d}{r};{m}")

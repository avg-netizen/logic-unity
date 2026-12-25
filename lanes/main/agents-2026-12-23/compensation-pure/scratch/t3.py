from r1add import *
def bad(t,d):
    if t[0]=='X': return t[1]>=d
    return any(bad(a,d+1) for a in t[1]) or any(bad(a,d) for a in t[2])
n=0
for d in range(0,3):
    for c in range(1,6-d):
        for x in ords(c,d):
            n+=1
            assert not any(bad(a,d) for a in x),(d,x)
print('names all bound',n)

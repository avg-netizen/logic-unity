from rep import *; from maps import member
a=lambda t:tuple(tuple(map(int,c)) for c in t.split())
print('C8 =',sh(C8))
for s in ("00 11 22","00 11 21 31","00 11 21 21 31","00 11 21 30 41","00 11 21"):
    f=build(a(s)); print(ms(a(s)),sh(f),'| C8 reached:',member(C8,f,2),'| reached from C8:',member(f,C8,3))

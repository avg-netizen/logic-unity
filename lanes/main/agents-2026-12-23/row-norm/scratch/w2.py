from cone import *
def mk(s):
    g=[None]
    for w in s.split():
        if w in 'BRV':g.append((w,))
        else:g.append((w[0],)+tuple(map(int,w[1:].split(','))))
    return tuple(row(g,i) for i in range(1,len(g)))
if __name__=='__main__':
  for s in ["B B R N3 K4 F5 K6 F5 K8 F5 K10 F5 K12","B B R N3 K4 F5 K6 N6 N4 K9 F10 K11 F10 K13 F10 K15 F10 K17","B B R N3 K4 F5 K6 F5 S5,8 K9 F10 K11"]:
    P=mk(s);print(len(P),kind(P))
    while case(P) in('M','del'):
        P=step(P,0);print(len(P),case(P),kind(P))

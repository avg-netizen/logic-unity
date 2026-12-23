import random
from cone import *
from w2 import mk
def txt(P): return ''.join('('+','.join(map(str,r))+')/'+str(l) for r,l in P)
if __name__=='__main__':
  rng=random.Random(3);seen=set()
  for tr in range(6000):
      P=fam(0)[:rng.randint(3,9)]
      for it in range(rng.randint(0,14)):
          if len(P)<4 or len(P)>40:break
          P=step(P,rng.choice([0,0,1]))
          if rng.random()<.35:P=P[:rng.randint(3,len(P))]
      if 4<=len(P)<=9 and case(P)=='limit':seen.add(P)
  L=sorted(seen,key=lambda P:(len(P),P))
  print(len(L))
  with open('batch.txt','w') as f, open('batch.key','w') as k:
      for P in L:
          for Q,n in((P,-1),(step(P,0),0),(step(P,1),1)):
              f.write(txt(Q)+'\n');k.write(kind(P)+' ; %d\n'%n)
  
import sys,re
k=[l.strip() for l in open(sys.argv[1]+'.key')]; b=[l.split() for l in open(sys.argv[1])]
o=open(sys.argv[1].replace('.txt','.out')).read()
c=[l for l in o.split('\n') if l.startswith('comparison')]
import collections; print(len(k),'pairs',len(c),'answers',collections.Counter(c))
for x,l in zip(k,c):
    if 'less' not in l: print(x,'|',l)

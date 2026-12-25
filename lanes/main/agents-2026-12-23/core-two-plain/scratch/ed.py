import sys
p=sys.argv[1]; s=open(p).read(); L=open(sys.argv[2]).read().split('\n=====\n')
for x in L:
    if not x.strip(): continue
    a,b=x.split('\n-->\n'); a=a.strip('\n'); b=b.strip('\n')
    if s.count(a)!=1: print('COUNT',s.count(a),a[:120]); continue
    s=s.replace(a,b)
open(p,'w').write(s)

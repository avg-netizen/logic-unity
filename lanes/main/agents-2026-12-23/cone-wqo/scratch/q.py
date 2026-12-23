from mem import *
import sys
def up(s,k): return s+' '+k
for s in sys.argv[1:]:
    print(s,'|',len(s.split()),kids(mk(s)))

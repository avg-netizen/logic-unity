# scratch module FinX -> library module RoadWeakBaseFinX
import re,sys
S=sys.path[0]; X=S+'/../../../../../lean/LogicUnity/CrossRepo/'
for n in sys.argv[1:]:
    s=open(f'{S}/{n}.lean').read()
    s=re.sub(r'^import Fin(\w+)',r'import LogicUnity.CrossRepo.RoadWeakBaseFin\1',s,flags=re.M)
    s=re.sub(r'\n+#print axioms.*',r'',s).rstrip()+'\n'
    open(f'{X}RoadWeakBase{n}.lean','w').write(s)

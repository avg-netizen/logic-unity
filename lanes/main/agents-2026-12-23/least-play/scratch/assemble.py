def doc(name,imp,d,*parts):
    hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
    ops="open Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen CNam\n"
    open(name+'.lean','w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp)+'\n/-!\n'+d.strip()+'\n-/\n\n'+hdr+ops+'\n'+'\n'.join(open(p).read() for p in parts).strip()+'\n\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')
import re
for n,imp,parts in (('BasesLeast',['BasesPlay'],['pn.lean','val.lean']),('BasesCutB',['BasesPlay'],['cutb.lean']),('BasesHydra',['BasesLeast'],['hydra.lean'])):
    d=re.search(r'/-!\n(.*?)\n-/',open(n+'.lean').read(),re.S).group(1).replace('least_sum','least_total')
    doc(n,imp,d,*parts)

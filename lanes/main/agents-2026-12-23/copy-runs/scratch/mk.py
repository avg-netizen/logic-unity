import sys
hdr=open('../../coefficients/scratch/hdr.txt').read().rstrip()+'\n'
ops="open Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply')\nopen CNam\n"
out,imp,*parts=sys.argv[1:]
open(out,'w').write(''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp.split(','))+'\n'+hdr+ops+'\n'+'\n'.join(open(p).read() for p in parts)+'\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')

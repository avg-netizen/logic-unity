import sys
hdr=open('../../coefficients/scratch/hdr.txt').read()
out,imp,*parts=sys.argv[1:]
s=''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%i for i in imp.split(','))+'\n'+hdr+''.join(open(p).read() for p in parts)+'\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n'
open(out,'w').write(s)

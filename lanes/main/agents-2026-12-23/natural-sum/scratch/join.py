hdr=open('../../coefficients/scratch/hdr.txt').read()
s=open('S3.lean').read()
i=s.index('variable {x y z'); 
body=s[i:].rsplit('end LogicUnity',1)[0]
imp=''.join('import LogicUnity.CrossRepo.RoadCrossRoot%s\n'%x for x in ['OpsNormLt','OpsNsum','OpsLongest','OpsRunName','OpsHardy'])
op='open Order (IsSuccLimit)\nopen Function (iterate_succ_apply iterate_succ_apply\')\nopen RawFrozenSuffixCopy RawIsolatedProduct\n'
import sys
open('R2.lean','w').write(imp+'\n'+hdr+op+'\nsection\nvariable {P Q : Pat} {i j : ℕ}\n'+body+'\nend\nsection\n'+open('run.lean').read()+open('play.lean').read()+''.join(open(p).read() for p in sys.argv[1:])+'\nend\nend LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen\n')

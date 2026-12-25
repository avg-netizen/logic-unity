"""Names of NxE that RoadWeakBaseCovOrdNot defines again in NxE.Cvo: `open NxE` must hide them."""
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
def names(f): return re.findall(r'^(?:@\[[^\]]*\] )?(?:noncomputable )?(?:theorem|def|abbrev|lemma) ([\w\'₀-₉]+)',open(L+f).read(),re.M)
new=set(names('RoadWeakBaseCovOrdNot.lean')); old=set(names('RoadWeakBaseNextEpsNot.lean'))
hide=sorted(new&old)
if __name__=='__main__': print(' '.join(hide)); print('ONLY NEW',sorted(new-old))

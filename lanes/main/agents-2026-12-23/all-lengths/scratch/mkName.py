from mk import *
s=rd('CldName')
i=s.index("/-! ### Elements that are definable from one finite set -/"); j=s.index("end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld")
m=s[i:j]
m=rep(m,"variable (he : Order.IsSuccLimit e) (hd","variable (hd")
m=rep(m,"include he hd hY","include hd hY")
m=rep(m,"od_lev he hd hY","od_lev hd hY")
doc='''import AleImg

/-!
# Every element of L_d[V] is definable over L_e[V] from finitely many ordinals below d and the set of the levels

The results of `CoitCldName`, where e was a limit. Here e is any ordinal above d such that Y = {L_β[V] : β < d} is in L_e[V]. The proofs are the same.
-/

'''
H=HEAD.replace("open Rel Cert","open Rel\nopen PlainMeas.Jh (IsY S)\nopen Cld (Fos ozm fos_fin)")
open('AleName.lean','w').write(doc+H+m.rstrip()+'\n'+TAIL)

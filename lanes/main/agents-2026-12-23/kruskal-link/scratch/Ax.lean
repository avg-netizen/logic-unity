import LogicUnity.CrossRepo.RoadWeakBaseKruStd
import LogicUnity.CrossRepo.RoadWeakBaseRstCov
open LogicUnity.CrossRepo.WeakBase
#print axioms Kru.kt_cons
#print axioms Kru.fo_iff
#print axioms Kru.fe_index
#print axioms Kru.kem_printed
#print axioms Kru.kem_remark
#print axioms Kru.kem_mono
#print axioms Kru.kem_one
#print axioms Kru.kem_refl
#print axioms Kru.kem_trans
#print axioms Kru.pigeon
#print axioms Kru.fin_wqo
#print axioms Kru.kem_code
#print axioms Kru.kt_of_fin
#print axioms Kru.kt_of_ktl
#print axioms Kru.emb_enc
#print axioms Kru.one_of_kt
#print axioms Kru.wo_of_fin
#print axioms Kru.wo_of_ktl
#print axioms Kru.ktl_nat
#print axioms cov_good
#print axioms break_src
#print axioms break_can
#print axioms cod_prt
#check @Kru.kem_printed
#check @Kru.kt_of_ktl
#check @Kru.one_of_kt
#check @Kru.wo_of_ktl
#check @Kru.wo_of_fin
#check @Kru.ktl_nat
-- both principles together give the end of the chain on ℕ, a check that hypotheses and conclusion fit
example : WO {U : standard.N | Cod U} (relSet fun U V : standard.N => cLt U V) := Kru.wo_of_ktl (Kru.ktl_nat 0 Kru.three)

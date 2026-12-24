import LogicUnity.CrossRepo.RoadWeakBaseLinSrc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Syn
example : Prv RCA (ktSent ⟹ srcSent) := kt_src_prv
example (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 srcSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, cE (cp 0 (f.val (n + 1))) (cp 0 (f.val n)) = .lt := tru_srcSent 𝔐
#print axioms kt_src_prv
#print axioms revSent_not
#print axioms srcSent_nat

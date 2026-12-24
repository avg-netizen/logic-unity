import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
import LogicUnity.CrossRepo.RoadWeakBaseRcoRev
/-! audit-combined-9, controls for `Rco` and `RstMore` -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Aud9
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]
set_option autoImplicit false
/-- Covering of printed tapes, with sources only: no parser. -/
theorem cov_print {p q : 𝔐.N} (hp : Leg p) (hq : Leg q) : Cov (prt p) (prt q) ↔ Emb (Rco.ts (can p)) (Rco.ts (can q)) := by
  have a := Urd.cod_print hp
  have b := Urd.cod_print hq
  have lsP {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by
    unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  exact Rco.cov_rows (Urd.leg_can hp) (Urd.leg_can hq) (Urd.prs_rows (Urd.leg_can hp)).2.symm (Urd.prs_rows (Urd.leg_can hq)).2.symm (lsP hp) (lsP hq) (rcg_of_cod a) (rcg_of_cod b)
#print axioms cov_print
#check @rcg_of_cod
#check @Urd.can_print
#print axioms Rco.tcov_good
#print axioms Rco.tcov_clash
#print axioms Rco.tree_rows
#print axioms Uni.rcdSent_not
#print axioms no_descent_of_good
end LogicUnity.CrossRepo.WeakBase.Aud9

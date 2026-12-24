import RoadWeakBaseLinTree
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
set_option autoImplicit false
noncomputable section
open Classical in
def dapp : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => WeakBase.app (v 0) (v 1) :=
  .rec2 (fun 𝔐 _ G l k => if l = 0 then k else cons (hd l) (G (tl l) k)) (by dff) (fun _ _ l _ => l) (fun _ _ => .var 0) (fun _ _ => fn_app)
    (fun _ _ l k => app_ex.choose_spec.2 l k) fun 𝔐 _ G G' l k h => by
      split_ifs with e
      · rfl
      · rw [h _ _ (tl_lt e)]
def dcO : DfO (n := 2) (k := 0) fun 𝔐 _ v _ => cO (v 0) (v 1) := by unfold cO; dff
example : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => WeakBase.app (cons (v 0) (v 2)) (mkS (v 1) fun i => WeakBase.app i (v 0) + v 2) := by dff [dapp.app2]
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.dapp
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.dKT
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.prv_imp

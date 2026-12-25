import LogicUnity.CrossRepo.RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef

/-!
# WEAK BASE, transfinite induction along the system M_ℓ, part 1: membership in M_ℓ is given by formulas ∃x θ, θ bounded

* `pMl`: "u is in M_ℓ" (`Cml.Ml`) in the class `Pf` of `RoadWeakBasePitArr`: one formula ∃x θ, θ bounded, for all models of RCA₀, and one for the negation. Made from `MSep.pMo`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepK
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase.Sep (dcE dST)
open LogicUnity.CrossRepo.WeakBase.Cml

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
open Classical in
/-- `Ml` and `Mls` together, as one function with values 0, 1. -/
def dMls : PfF (n := 1) (k := 0) fun _ _ v _ => pair (if Ml (v 0) then 1 else 0) (if Mls (v 0) then 1 else 0) :=
  .rec1 (F := fun 𝔐 _ u => pair (if Ml u then 1 else 0) (if Mls u then 1 else 0))
    (fun _ _ G u => pair (if u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ (hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ ¬ cE (t2 u) ell = .gt)) ∧ fst (G (t1 u)) = 1 ∧ fst (G (t2 u)) = 1 ∧ snd (G (t3 u)) = 1 then 1 else 0)
      (if u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ fst (G (ato u)) = 1 ∧ snd (G (tl u)) = 1 then 1 else 0))
    (by simp only [ell]; pfr [PfO.app2 dST, PfO.app2 dcE]) (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) (fun 𝔐 _ => .pair (.ite sig_ml (.const _) (.const _)) (.ite sig_mls (.const _) (.const _)))
    (fun 𝔐 _ u => by
      have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
      simp only [fst_pair, snd_pair, key]
      exact congrArg₂ pair (if_congr ml_iff rfl rfl) (if_congr mls_iff rfl rfl))
    fun _ _ G G' u h => by
      by_cases e : u = 0
      · simp [e]
      · simp only [h _ (t1_lt e) (t1_lt e), h _ (t2_lt e) (t2_lt e), h _ (t3_lt e) (t3_lt e), h _ (ato_lt e) (ato_lt e), h _ (tl_lt e) (tl_lt e)]
/-- **"u is in M_ℓ."** -/
def pMl : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Ml (v 0 : 𝔐.N) :=
  (Pf.eqF dMls.fst .one).cast fun 𝔐 _ v _ => by classical rw [fst_pair]; split_ifs with h <;> simp [h, one_ne.symm]
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepK
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepK.pMl

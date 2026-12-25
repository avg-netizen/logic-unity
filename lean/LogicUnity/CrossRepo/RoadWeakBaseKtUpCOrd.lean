import LogicUnity.CrossRepo.RoadWeakBaseSepOrd
import LogicUnity.CrossRepo.RoadWeakBaseKtUpCTop

/-!
# WEAK BASE, transfinite induction along the system K, part 1: membership in K is given by formulas ∃x θ, θ bounded

* `pKk`: "u is in K" (`Kto.Kk`) in the class `Pf` of `RoadWeakBasePitArr`: one formula ∃x θ, θ bounded, for all models of RCA₀, and one for the negation. Made from `SepK.pMl`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.OrdC
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase.Sep (dcE dST)
open LogicUnity.CrossRepo.WeakBase.Kto

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
open Classical in
/-- `Kk` and `Kks` together, as one function with values 0, 1. -/
def dKks : PfF (n := 1) (k := 0) fun _ _ v _ => pair (if Kk (v 0) then 1 else 0) (if Kks (v 0) then 1 else 0) :=
  .rec1 (F := fun 𝔐 _ u => pair (if Kk u then 1 else 0) (if Kks u then 1 else 0))
    (fun _ _ G u => pair (if u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ hd u < 1 + 1 + 1 + 1 ∧ fst (G (t1 u)) = 1 ∧ fst (G (t2 u)) = 1 ∧ snd (G (t3 u)) = 1 then 1 else 0)
      (if u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ fst (G (ato u)) = 1 ∧ snd (G (tl u)) = 1 then 1 else 0))
    (by pfr [PfO.app2 dST, PfO.app2 dcE]) (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) (fun 𝔐 _ => .pair (.ite sig_kk (.const _) (.const _)) (.ite sig_kks (.const _) (.const _)))
    (fun 𝔐 _ u => by
      have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
      simp only [fst_pair, snd_pair, key]
      exact congrArg₂ pair (if_congr kk_iff rfl rfl) (if_congr kks_iff rfl rfl))
    fun _ _ G G' u h => by
      by_cases e : u = 0
      · simp [e]
      · simp only [h _ (t1_lt e) (t1_lt e), h _ (t2_lt e) (t2_lt e), h _ (t3_lt e) (t3_lt e), h _ (ato_lt e) (ato_lt e), h _ (tl_lt e) (tl_lt e)]
/-- **"u is in K."** -/
def pKk : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Kk (v 0 : 𝔐.N) :=
  (Pf.eqF dKks.fst .one).cast fun 𝔐 _ v _ => by classical rw [fst_pair]; split_ifs with h <;> simp [h, one_ne.symm]
end
end LogicUnity.CrossRepo.WeakBase.Gts.OrdC

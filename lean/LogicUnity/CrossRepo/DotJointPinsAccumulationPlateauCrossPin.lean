import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauCrossPin

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlainFrame
open DotJointPinsAccumulationPlateauSinglePin

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k : Ω}
include hreg

/-- A row above the short roof cannot cross the unique pinned point by
holding the plateau fixed. It must exhibit a genuine pin in a branch
between the plateau and its pinned reach child. -/
theorem crossing_unique_pin_supplies_inner_branch (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ)
    (aw : a < w) (Pin : DirectPin a w k)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (si : i < n) (ky : k < y n)
    (wi : w ≤ y i) (X : x i < w)
    (M : Marked (Response n x y E E) (y n) a a) :
    ∃ b v j, a < b ∧ b < v ∧ v < w ∧
      DirectPin b v j ∧ ¬Reach b w := by
  classical
  have wk : w < k := Pin.shape.right 0 1 (by decide) (by decide)
  obtain ⟨S,SL,ST⟩ := M
  let T : Finset Ω := {a,w,k,y i} ∪ S
  obtain ⟨f,Q⟩ := e.respond T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [aw.trans (wk.trans ky),wk.trans ky,ky,e.shape.right _ _ si le_rfl,SL _ m])
  have aT := (show a ∈ T by simp [T])
  have wT := (show w ∈ T by simp [T])
  have kT := (show k ∈ T by simp [T])
  have iT := (show y i ∈ T by simp [T])
  have Af := ST _ _ Q Finset.subset_union_right
  have Pc : PosCopy (x n) (x 0) T f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have Pm := Pin.map Pc aT wT kT
  have Ab := Q.mono _ aT _ wT aw
  have Fw : f w ≤ x i := (wi.eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (Q.mono _ wT _ iT E).le)).trans_eq (Q.pin _ si.le iT)
  have W := Fw.trans_lt X
  have P : PinnedFrom d a w := ⟨da,aw,k,Pin⟩
  have A' := Af.lt_of_ne fun E => by
    have P' : PinnedFrom d a (f w) := ⟨da,E.symm ▸ Ab,_,E.symm ▸ Pm⟩
    exact W.ne (plateau_pin_unique hreg U da at' Pr P' P)
  have K := plateau_pin_parent hreg U da at' Pr P
  exact ⟨_,_,_,A',Ab,W,Pm,fun H => K.gap _ A' (Ab.trans W) H⟩

#print axioms crossing_unique_pin_supplies_inner_branch

end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauCrossPin

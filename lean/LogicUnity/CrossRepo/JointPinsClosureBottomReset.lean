import LogicUnity.CrossRepo.JointPinsClosureFirstHigh

/-!
# Positive copies may always be taken to fix the bottom element

A supported occurrence of the bottom point is either a leading
fixed pair or the sole pair in a reflexive row.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω} {f : Ω → Ω}

theorem bottom_reset (H : PosCopy a q F f) :
    PosCopy a q F (Function.update f (o) (o)) := by
  classical
  let g := Function.update f (o) (o)
  have Z : g (o) = (o) := Function.update_self ..
  have W (z) (k : o < z) : g z = f z := Function.update_of_ne k.ne' _ _
  have B (z) : g z ≤ f z := by
    rcases (botElem_le hreg z).eq_or_lt with rfl|k
    · exact Z.le.trans (botElem_le hreg _)
    exact (W _ k).le
  have V : OrderOn F g := fun z m t l h =>
    ((B _).trans_lt (H.mono _ m _ l h)).trans_eq
      (W _ ((botElem_le hreg z).trans_lt h)).symm
  refine ⟨V,?_,fun _ m => (B _).trans_lt (H.bound _ m),?_⟩
  · intro z m l
    rcases (botElem_le hreg z).eq_or_lt with rfl|k
    · exact Z
    exact (W _ k).trans (H.fix _ m l)
  intro n x y e M
  have A := H.keep _ _ _ e M
  have L (i) (h : i ≤ n) (k : 0 < i) :=
    (botElem_le hreg (x 0)).trans_lt (e.shape.left _ _ k h)
  rcases (botElem_le hreg (x 0)).eq_or_lt with r|r
  · have Y := from_bottom hreg e r.symm
    cases n with
    | zero =>
      exact (E.refl (image_shape e.shape V M).left).congr (fun _ _ => rfl)
        (by intro i j; interval_cases i; exact congrArg g (r.symm.trans Y.symm))
    | succ n =>
      have U := JointPinsSuccInsertInduction.E_lower_first_fixed A
        (congrArg f (r.symm.trans Y.symm)) (botElem_le hreg _)
      refine U.congr ?_ ?_
      · intro i h
        rcases Nat.eq_zero_or_pos i with rfl|k
        · exact (Function.update_self ..).trans ((congrArg g r.symm).trans Z).symm
        rw [Function.update_of_ne k.ne']
        exact (W _ (L _ h k)).symm
      intro i h
      rcases Nat.eq_zero_or_pos i with rfl|k
      · exact (Function.update_self ..).trans ((congrArg g Y).trans Z).symm
      rw [Function.update_of_ne k.ne']
      exact (W _ ((L _ h k).trans_le (e.shape.le _ h))).symm
  have J (i) (h : i ≤ n) : o < x i :=
    (Nat.eq_zero_or_pos i).elim (fun a => a.symm ▸ r) (L _ h)
  exact A.congr (fun _ h => (W _ (J _ h)).symm)
    (fun _ h => (W _ ((J _ h).trans_le (e.shape.le _ h))).symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.bottom_reset

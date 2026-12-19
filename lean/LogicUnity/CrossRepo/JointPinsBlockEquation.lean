import LogicUnity.CrossRepo.JointPinsBlockSupports

/-!
# Agreement with every forced value of the application equation

A point in the new domain may be k(z) even when z is outside it.
Postcompose by skipping slot three. The two sides then reduce to
ordinary shifts whose agreement is decided on the support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}

theorem post_equation :
    skipAt 3 ∘ skipSecond ∘ (fun i => i+1) = skipSecond ∘ (fun i => i+1) ∘ skipSecond := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [skipAt,skipSecond]

theorem skip_three (M : NormalMeasure Ω) (x : IterUlt M) :
    shift M _ (skipAt_mono 3) (kShift M (up M x)) = kShift M (up M (kShift M x)) := by
  simp only [kShift,up,←shift_comp]
  exact Blocks.word_shift x _ _ (congrArg (Blocks.word x) post_equation)

namespace Blocks
variable (h : Blocks p) (w : Spacing p)
include h w

theorem skip_low {i n : ℕ} (b : i < p n) : lift p (skipAt n) i = i := by
  have t := h.mono.lt_iff_lt.mp ((h.interval i).1.trans_lt b)
  rw [lift,skipAt,if_pos t]
  exact h.offset_eq i

theorem skip_high {i n : ℕ} (b : p n ≤ i) :
    lift p (skipAt n) i = RealizePair.first p i := by
  have t := h.mono.lt_iff_lt.mp (b.trans_lt (h.interval i).2)
  rw [←h.lift_first w,lift,lift,skipAt,if_neg (show ¬ floor p i < n by omega)]

theorem post_slot (i : ℕ) (e : floor p i ≠ 1) :
    (lift p (skipAt 3) ∘ third p) i = (RealizePair.second p ∘ RealizePair.first p) i := by
  have a := w.canonical
  simp only [Function.comp_apply]
  rcases lt_or_ge i (p 1) with l|l
  · have r := a.rk i
    rw [a.fixK i l] at r
    have z := a.strictR l
    have t := a.gap.2
    exact (h.skip_low w (z.trans t)).trans r
  have t : p 2 ≤ i := le_of_not_gt (fun z => e (h.floor_eq l z))
  rw [w.high t,a.kj]
  exact h.skip_high w ((a.next 2).symm.trans_le (a.strictJ.monotone t))

end Blocks

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
include v w

theorem post_on_range (x : H) (i : f x ∈ Set.range (kShift M)) :
    shift M _ (skipAt_mono 3) (f (v.toSeedHull.act (third_mono p) x)) =
      kShift M (up M (f x)) := by
  rw [←v.lift_eq w,←v.first w,←v.second w]
  rw [←v.toSeedHull.act_comp (v.blocks.lift_strict w (skipAt_mono 3)) (third_mono p),
    ←v.toSeedHull.act_comp (second_mono p) (first_mono p)]
  exact (v.agree _ _ x).mpr (fun j m => v.blocks.post_slot w j (v.avoids_first w x i j m))

theorem forced (x : H) (z : I) (i : kShift M z = f x) :
    f (v.toSeedHull.act (third_mono p) x) = kShift M (up M z) := by
  apply (shift_strictMono M _ (skipAt_mono 3)).injective
  rw [v.post_on_range w x ⟨z,i⟩,skip_three,i]

theorem total_equation :
    ∃ r : I → I, (∀ x, r (kShift M x) = kShift M (up M x)) ∧
      ∀ x : H, r (f x) = f (v.toSeedHull.act (third_mono p) x) := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  haveI : Nonempty I := ⟨s 0⟩
  let g := Function.invFun f
  let a := Function.invFun (kShift M)
  have j : Function.LeftInverse g f := Function.leftInverse_invFun v.elementary.mono.injective
  have k : Function.LeftInverse a (kShift M) :=
    Function.leftInverse_invFun (skip_mover M).mono.injective
  let r (x : I) := if x ∈ Set.range f then f (v.toSeedHull.act (third_mono p) (g x))
    else kShift M (up M (a x))
  have act (x : H) : r (f x) = f (v.toSeedHull.act (third_mono p) x) := by
    simp only [r,if_pos (show f x ∈ Set.range f from ⟨_,rfl⟩),j x]
  refine ⟨r,fun x => ?_,act⟩
  by_cases m : kShift M x ∈ Set.range f
  · obtain ⟨z,e⟩ := m
    exact (congrArg r e.symm).trans ((act z).trans (v.forced w z x e.symm))
  simp only [r,if_neg m,k x]

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.skip_three
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.post_slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.post_on_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.total_equation

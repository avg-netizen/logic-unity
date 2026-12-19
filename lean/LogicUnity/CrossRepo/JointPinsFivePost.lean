import LogicUnity.CrossRepo.JointPinsFiveMaps
import LogicUnity.CrossRepo.JointPinsApplicationDomain

/-!
# The postcomposition test at the fourth slot

Omitting slot four converts the prescribed value of U on the image
of T into k² on that image. Use the missing block to test the new
action, including at points with preimages outside the copy.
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
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M

open Five
def omitSlot (M : NormalMeasure Ω) (n : ℕ) := shift M _ (skipAt_mono n)
local notation "T" => omitSlot M 2

theorem omit_up (x : I) : T (j x) = j (k x) := by
  simp only [omitSlot,up,kShift,←shift_comp,slot_agree,Function.comp_apply]
  rintro (_|i) _ <;> simp [skipAt,skipSecond]

theorem omit_k (x : I) : T (k x) = k (k x) := by
  simp only [omitSlot,kShift,←shift_comp,slot_agree,Function.comp_apply]
  rintro (_|i) _ <;> simp [skipAt,skipSecond]

theorem post_four (x : I) : omitSlot M 4 (T (k x)) = k (k (T x)) := by
  simp only [omitSlot,kShift,←shift_comp,slot_agree,Function.comp_apply]
  rintro (_|_|i) _ <;> simp [skipAt,skipSecond]

namespace Blocks
variable (h : Blocks p) (w : Wide p)
include h w

theorem lift_fourth : lift p (skipAt 2) = fourth p := by
  funext i
  unfold fourth
  split
  · exact h.skip_low w.toSpacing ‹_›
  · exact h.skip_high w.toSpacing (le_of_not_gt ‹_›)

theorem post_fifth (i : ℕ) (e : floor p i ≠ 2) :
    (lift p (skipAt 4) ∘ fifth p) i = (RealizePair.second p ∘ RealizePair.second p) i := by
  simp only [Function.comp_apply]
  rcases lt_or_ge i (p 2) with l|l
  · have a := w.ut i
    rw [fourth,if_pos l,w.tk] at a
    have b := w.system.mu (l.trans (w.mono (show 2 < 3 by decide)))
    rw [w.system.u_three] at b
    exact (h.skip_low w.toSpacing b).trans a
  have t : p 3 ≤ i := le_of_not_gt (fun b => e (h.floor_eq l b))
  have d := (RealizePair.first_mono p).monotone t
  rw [w.next] at d
  have g := (w.mono.monotone (by decide : 1 ≤ 3)).trans t
  have m := (w.mono.monotone (by decide : 1 ≤ 4)).trans d
  rw [w.high5 t,h.skip_high w.toSpacing d]
  simp only [RealizePair.second,if_neg g.not_gt,if_neg m.not_gt]

end Blocks

namespace Inside
variable (v : Inside p H f) (w : Wide p)
include v w

theorem fourth_eq (x : H) : f (v.toSeedHull.act (fourth_mono p) x) = T (f x) := by
  exact (congrArg f (congrFun (v.toSeedHull.act_congr _ _
    (v.blocks.lift_fourth w).symm) x)).trans (v.lift_eq w.toSpacing (skipAt_mono 2) x)

theorem forced_fifth (x : H) (z : I) (h : T z = f x) :
    f (v.toSeedHull.act (fifth_mono p) x) = T (k z) := by
  apply (shift_strictMono M _ (skipAt_mono 4)).injective
  change omitSlot M 4 _ = omitSlot M 4 _
  rw [post_four,h,←v.second w.toSpacing,←v.second w.toSpacing]
  unfold omitSlot
  rw [←v.lift_eq w.toSpacing,
    ←v.toSeedHull.act_comp (v.blocks.lift_strict w.toSpacing (skipAt_mono 4)) (fifth_mono p),
    ←v.toSeedHull.act_comp (second_mono p) (second_mono p)]
  apply (v.agree _ _ x).mpr
  intro i m
  apply v.blocks.post_fifth w i
  obtain ⟨n,b⟩ := (v.in_range w.toSpacing (skipAt_mono 2) x).mp ⟨z,h⟩ i m
  rw [←b]
  unfold skipAt
  split <;> omega

end Inside

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.omit_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.omit_k
#print axioms LogicUnity.CrossRepo.JointPinsRoom.post_four
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.post_fifth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.fourth_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.forced_fifth

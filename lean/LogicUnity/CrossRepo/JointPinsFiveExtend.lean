import LogicUnity.CrossRepo.JointPinsFivePost

/-!
# A simultaneous extension to the whole old iterate

First construct the last map U. It preserves the range of up, so
pulling it back along up defines R on every old point. The prescribed
equation on the range of T then forces the equation on the range of k.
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
local notation "T" => omitSlot M 2
variable {U : IterUlt M → IterUlt M}

theorem in_up (x : I) : x ∈ Set.range j ↔ 0 ∉ slots x := by
  rw [up,range_iff]
  constructor
  · intro h m
    obtain ⟨i,e⟩ := h _ m
    exact Nat.succ_ne_zero i e
  · rintro h (_|i) m
    · exact (h m).elim
    · exact ⟨i,rfl⟩

theorem fixed_zero (a : StrictMono q) (b : q 0 = 0) (x : I) :
    shift M q a x ∈ Set.range j ↔ x ∈ Set.range j := by
  rw [in_up,in_up,slots_shift]
  apply not_congr
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨i,m,e⟩; exact a.injective (e.trans b.symm) ▸ m, fun m => ⟨0,m,b⟩⟩

namespace Inside
variable (v : Inside p H f) (w : Wide p)
include v w

theorem range_fifth (x : H) (a : f x ∈ Set.range j) :
    f (v.toSeedHull.act (fifth_mono p) x) ∈ Set.range j := by
  rw [in_up,v.supports w.toSpacing] at a ⊢
  change 0 ∉ (slots (shift M _ (fifth_mono p) x.val)).image _
  rw [slots_shift,Finset.image_image]
  intro d
  obtain ⟨i,m,g⟩ := Finset.mem_image.mp d
  have z : Blocks.floor p i ≠ 0 :=
    fun e => a (Finset.mem_image.mpr ⟨i,m,e⟩)
  have l := w.mono.monotone (by omega : 1 ≤ Blocks.floor p i)
  have b := (l.trans (v.blocks.interval i).1).trans (fifth_mono p).le_apply
  have h := (v.blocks.interval (fifth p i)).2
  rw [Function.comp_apply] at g
  rw [g] at h
  exact b.not_gt h

theorem extend_fifth : ∃ U : I → I, (∀ z, U (T z) = T (k z)) ∧
    (∀ x, U (f x) = f (v.toSeedHull.act (fifth_mono p) x)) ∧
    Set.MapsTo U (Set.range j) (Set.range j) := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  haveI : Nonempty I := ⟨s 0⟩
  let g := Function.invFun f
  let a := Function.invFun T
  have c : Function.LeftInverse g f := Function.leftInverse_invFun v.elementary.mono.injective
  have d : Function.LeftInverse a T :=
    Function.leftInverse_invFun (shift_strictMono M _ (skipAt_mono 2)).injective
  let U (x : I) := if x ∈ Set.range f then f (v.toSeedHull.act (fifth_mono p) (g x))
    else if x ∈ Set.range T then T (k (a x)) else x
  have act (x : H) : U (f x) = f (v.toSeedHull.act (fifth_mono p) x) := by
    simp only [U,if_pos (show f x ∈ Set.range f from ⟨_,rfl⟩),c x]
  have law (z : I) : U (T z) = T (k z) := by
    by_cases m : T z ∈ Set.range f
    · obtain ⟨x,e⟩ := m
      exact (congrArg U e.symm).trans ((act x).trans (v.forced_fifth w x z e.symm))
    simp only [U,if_neg m,if_pos (show T z ∈ Set.range T from ⟨_,rfl⟩),d z]
  refine ⟨U,law,act,fun x hx => ?_⟩
  by_cases m : x ∈ Set.range f
  · obtain ⟨x,rfl⟩ := m
    rw [act]
    exact v.range_fifth w _ hx
  by_cases e : x ∈ Set.range T
  · obtain ⟨z,rfl⟩ := e
    rw [law]
    exact (fixed_zero (skipAt_mono 2) rfl _).mpr
      ((fixed_zero skipSecond_strict rfl _).mpr ((fixed_zero (skipAt_mono 2) rfl _).mp hx))
  simpa only [U,if_neg m,if_neg e] using hx

theorem extend_both : ∃ R U : I → I, (∀ z, R (k z) = k (j z)) ∧
    (∀ z, U (j z) = j (R z)) ∧ (∀ z, U (T z) = T (k z)) ∧
    (∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x)) ∧
    (∀ x, U (f x) = f (v.toSeedHull.act (fifth_mono p) x)) := by
  obtain ⟨U,l,a,b⟩ := v.extend_fifth w
  have h (z : I) : ∃ y, U (j z) = j y := by
    obtain ⟨y,e⟩ := b (Set.mem_range_self z)
    exact ⟨y,e.symm⟩
  choose R e using h
  refine ⟨R,U,?_,e,l,?_,a⟩
  · intro z
    apply (up_mover M).mono.injective
    rw [←e,←omit_up,l,k_up_first_square,omit_up,k_up_first_square]
  intro x
  apply (up_mover M).mono.injective
  rw [←e,←v.first w.toSpacing,a,←v.first w.toSpacing,
    ←v.toSeedHull.act_comp (fifth_mono p) (first_mono p),
    ←v.toSeedHull.act_comp (first_mono p) (third_mono p)]
  exact (v.agree _ _ x).mpr fun i _ => w.uj i

end Inside

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.in_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.fixed_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.range_fifth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.extend_fifth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.extend_both

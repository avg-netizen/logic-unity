import LogicUnity.CrossRepo.JointPinsShiftOrder

/-!
# The critical split forces three coordinates

Use the two inequalities R(d) < k(d) < j(d). The first rules out
membership in the range of k even if its preimage is external.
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

theorem k_le_up (x : I) : k x ≤ j x := by
  apply ShiftOrder.all skipSecond_strict succ_strict
  intro n
  cases n <;> simp [skipSecond]

theorem k_lt_up (x : I) : k x < j x ↔ 0 ∈ slots x := by
  rw [(k_le_up x).lt_iff_ne,ne_eq,kShift,up,slot_agree]
  constructor
  · intro h
    by_contra d
    apply h
    rintro (_|i) m
    · exact (d m).elim
    · rfl
  · exact fun m e => (by decide : ¬ skipSecond 0 = 0 + 1) (e 0 m)

theorem rk_strict {x : I} (e : ∀ z, R (k z) = k (j z)) (h : R x < k x) :
    1 ∈ slots x := by
  by_contra d
  have u := (range_k x).mpr d
  rw [old_k_eq] at u
  obtain ⟨z,rfl⟩ := u
  rw [e] at h
  exact h.not_ge ((skip_mover M).mono.monotone (k_le_up z))

theorem three_slots {x : I} (l : s 2 < x) (u : x < s 3)
    (a : 0 ∈ slots x) (b : 1 ∈ slots x) : slots x = {0,1,2} := by
  have w := (slots_below x 3).mp u
  have c : 2 ∈ slots x := by
    by_contra h
    apply l.asymm
    apply (slots_below x 2).mpr
    intro i m
    have e : i ≠ 2 := fun g => h (g ▸ m)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (w i m)) e
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro m
    have := w i m
    omega
  rintro (rfl|rfl|rfl) <;> assumption

theorem gap_support (d : ClosedApplication A R)
    (h : R (R (s 1)) < k (R (s 1))) (b : k (R (s 1)) < j (R (s 1))) :
    slots (R (s 1)) = {0,1,2} :=
  three_slots d.gap.1 d.gap.2 ((k_lt_up _).mp b) (rk_strict d.eq h)

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
    (a : ∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x))
include v w a

theorem single_gap : slots (R (s 1)) = {2} := by
  have b : Blocks.floor p (third p (p 1)) = 2 :=
    v.blocks.floor_eq w.canonical.gap.1.le w.canonical.gap.2
  rw [←v.at_seed 1,a,v.toSeedHull.act_point,v.supports w]
  change (slots (s _)).image _ = _
  rw [slots_seed,Finset.image_singleton,b]

theorem equal_gap : k (R (s 1)) = j (R (s 1)) := by
  refine le_antisymm (k_le_up _) (le_of_not_gt fun h => ?_)
  have m := (k_lt_up _).mp h
  rw [v.single_gap w a] at m
  simp at m

end Inside

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.k_le_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.k_lt_up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.rk_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.single_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.equal_gap

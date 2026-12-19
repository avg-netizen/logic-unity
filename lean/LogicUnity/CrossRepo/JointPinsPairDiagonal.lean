import LogicUnity.CrossRepo.JointPinsPairTower

/-!
# The diagonal product of a translated map

Left distributivity forces Rₙ·Rₙ = Jₙ₊₂. The corresponding square
holds on every point, including the complement of the signed domain.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M


theorem skip_after {m : ℕ} (l : n+2 ≤ m) :
    skipAt (n+2) m = m+1 := if_neg l.not_gt

theorem along_right (e : level i = n+1) : R n (R n i) = J (n+2) (R n i) := by
  obtain ⟨h,l⟩ := right_pair e
  rw [right e,node n h l,if_neg (by omega : n+2 ≠ n+1),
    if_pos (show Special n (P n) i from ⟨rfl,l⟩),J_tag _ h l,
    J_fix l,J_fix (inc (show n < n+2 by omega)),late_dest le_rfl,skip_after le_rfl]

theorem not_root (n i : ℕ) : R n i ≠ P n := by
  rcases lt_or_ge i (P n) with l|l
  · exact (early l).trans_lt l |>.ne
  exact ((rise n).trans_le ((strict n).monotone l)).ne'

theorem diagonal (n i : ℕ) : R n (R n i) = J (n+2) (R n i) := by
  induction i using PairSlots.induction with
  | base m =>
    by_cases w : m = n+1
    · exact along_right ((level_base m).trans w)
    rw [base,if_neg w]
    rcases lt_or_ge m n with l|l
    · rw [dest,if_pos l,early (inc l),J_fix (inc (show m < n+2 by omega))]
    have u : n+2 ≤ dest n m := by unfold dest; split_ifs <;> omega
    rw [late u,J_base,skip_after u]
  | node m a b h l x y =>
    rcases lt_or_ge m n with u|u
    · have e := (before h l n).mpr u
      rw [early e,early e,J_fix (e.trans (inc (show n < n+2 by omega)))]
    by_cases w : m = n+1
    · exact along_right ((tag_level m a b).trans w)
    have t : n+2 ≤ dest n m := by unfold dest;split_ifs <;> omega
    rw [node n h l,if_neg w]
    by_cases d : Special n a b
    · have g := l.trans_le (inc.monotone (dest_ge n m))
      rw [if_pos d,late_tag t h g,J_tag _ h g,skip_after t,
        J_fix d.2,J_fix (h.lt.trans d.2)]
      simp only [link,if_pos d]
    have p := shift_pair n h d
    have q := high n w l
    have z : ¬Special n (R n a) (R n b) := fun v => not_root n a v.1
    rw [if_neg d,late_tag t p q,J_tag _ p q,skip_after t]
    simp only [link,if_neg z,x,y]

theorem outer_self (n : ℕ) (x : I) : outer n (outer n x) = K (n+2) (outer n x) := by
  rcases outer_cases (x:=x) n with ⟨y,rfl⟩|e
  · rw [outer_forced,←omits n n le_rfl,outer_forced,omits (n+1) (n+1) le_rfl,
      omits n n le_rfl,omits n n le_rfl]
  have u := (omit_slot x (n+2) (n+1)).mpr e
  rw [skipAt,if_pos (Nat.lt_succ_self _)] at u
  rw [outer_free e,outer_free u]

theorem Copy.self (v : Copy H f) (n : ℕ) (x : I) :
    v.action n (v.action n x) = K (n+2) (v.action n x) := by
  by_cases l : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := l
    rw [v.carry,v.carry,v.carryJ]
    exact congrArg f (v.act_law (diagonal n) z)
  rw [v.off _ l,v.off _ (mt (v.outer_iff n x).mp l),outer_self]


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_self
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.self

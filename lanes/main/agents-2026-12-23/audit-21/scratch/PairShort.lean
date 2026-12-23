import VacLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigNext
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigShort

/-! audit-21: structures `Short` with the rule `pairRule`, from normal measures on all subsets (`every_rule` of audit-20), and two closed levels. -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
universe u

/-- Over a normal measure on all subsets of Ω every well-ordered A that begins with Ω carries a `Short` with the rule `pairRule`. -/
theorem pair_short {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω) {A : Type u} [LinearOrder A] [WellFoundedLT A] (inc : Ω → A)
    (hi : StrictMono inc) (ini : ∀ a x, a < inc x → ∃ y, a = inc y) : ∃ L : Short (full U) A, Obeys L.C L.P pairRule := by
  obtain ⟨L, o⟩ := every_rule U inc hi ini pairRule
  exact ⟨L.short, o⟩

/-- The hypotheses of `next_level` can be met. -/
theorem two_closed : Closed (ℵ_ 1).ord ∧ Closed (ℵ_ 2).ord ∧ (ℵ_ 1).ord < ((ℵ_ 2).ord : Ordinal.{u}) :=
  ⟨closed_card (by rw [← aleph_zero]; exact aleph_lt_aleph.mpr zero_lt_one),
    closed_card (by rw [← aleph_zero]; exact aleph_lt_aleph.mpr two_pos), ord_lt_ord.mpr (aleph_lt_aleph.mpr one_lt_two)⟩

/-- ω is not closed. -/
theorem omega_not_closed : ¬ Closed (ω : Ordinal.{u}) := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp, l, -⟩ := h 0 omega0_pos 0 omega0_pos
  obtain ⟨n0, d⟩ := (lim_iff p).mp l
  exact absurd (le_of_dvd n0 d) (not_le.mpr hp)
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.pair_short
#print axioms LogicUnity.CrossRepo.MainCoitPart.two_closed
#print axioms LogicUnity.CrossRepo.MainCoitPart.omega_not_closed

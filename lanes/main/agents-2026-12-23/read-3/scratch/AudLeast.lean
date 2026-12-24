import LogicUnity.CrossRepo.RoadCrossRootLeastFour
import LogicUnity.CrossRepo.RoadCrossRootPlainRank
/-! Second reading of `RoadCrossRootLeastFour`: from `RoadCrossRootPlain` (tapes and ranks as worded on the page, mathlib only) and the ordinals of mathlib. -/
set_option autoImplicit false
namespace AudLeast
open Ordinal LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Plain
open scoped Ordinal

/-- The least ordinal e with ω^e = e. -/
def Eps (e : Ordinal.{0}) : Prop := IsLeast {x | ω ^ x = x} e
theorem eps_iff (e : Ordinal.{0}) : Eps e ↔ e = ε₀ := by
  have h : Eps ε₀ := ⟨omega0_opow_epsilon 0, fun x (hx : ω ^ x = x) => epsilon_zero_le_of_omega0_opow_le hx.le⟩
  exact ⟨fun k => k.unique h, fun k => k ▸ h⟩

/-- **Every valid tape with at most four rows** has exactly one rank, and it is one of six. -/
theorem small (P : Tape) (v : Valid P) (l : P.length ≤ 4) : ∃ x, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = ω ∨ x = ω ^ (ω : Ordinal.{0})) ∧ ∀ y, PlainRank P y ↔ y = x := by
  obtain ⟨x, m, r⟩ := LeastFour.four_ranks (valid_iff.mp v) l
  exact ⟨x, m, fun y => ⟨fun h => LogicUnity.TrackA.Raw.hasRankRaw_unique ((plainRank_iff v).mp h) r, fun h => (plainRank_iff v).mpr (h ▸ r)⟩⟩
/-- **5 is the least number of rows of a valid tape of rank ε₀**: all valid tapes, no class, no hypothesis. -/
theorem least (e : Ordinal.{0}) (h : Eps e) : IsLeast {m | ∃ P : Tape, Valid P ∧ P.length = m ∧ PlainRank P e} 5 := by
  obtain rfl := (eps_iff e).mp h
  constructor
  · obtain ⟨P, v, r, l⟩ := LeastFour.leastEps0.1
    exact ⟨P, valid_iff.mpr v, l, (plainRank_iff (valid_iff.mpr v)).mpr r⟩
  · rintro m ⟨P, v, rfl, r⟩
    by_contra c
    obtain ⟨x, m, u⟩ := small P v (by omega)
    obtain rfl := (u _).mp r
    exact lt_irrefl _ (LeastFour.ranks4_lt (α := ε₀) m)
/-- Each of the six occurs with four rows. -/
theorem occur (x : Ordinal.{0}) (h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = ω ∨ x = ω ^ (ω : Ordinal.{0})) : ∃ P, Valid P ∧ P.length = 4 ∧ PlainRank P x := by
  obtain ⟨P, v, l, r⟩ := LeastFour.four_attained x h
  exact ⟨P, valid_iff.mpr v, l, (plainRank_iff (valid_iff.mpr v)).mpr r⟩
#print axioms small
#print axioms least
#print axioms occur
-- the tape with five rows that has the rank
#check @Calc.Gen.seed_shorter
#print axioms LeastFour.split4
#print axioms LeastFour.rank_245
#print axioms LeastFour.rank_2345
end AudLeast

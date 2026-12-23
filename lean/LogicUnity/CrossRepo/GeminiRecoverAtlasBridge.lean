import LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2

/-!
# Full recovery after stage five

Compare Gemini's two finite classifications in Dot's single atlas. If recovery
fails, the same source point witnesses failure at every stage from the first
one onward. At the preceding stage every source signature still transfers.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

open LogicUnity.TrackA ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullAtlasTruncation
open DotRecoverFullOrbitAgeIff

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
variable (z : Self ho) (z' : Self ho')

/-- Both classifications use exactly the observations in the graph age criterion. -/
theorem atlas_eq_through_five {n : ℕ} (hn : n ≤ 5) : Atlas z n = Atlas z' n := by
  by_cases h : n ≤ 4
  · exact GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four z z' h
  · have : n = 5 := by omega
    subst n
    exact GeminiRecoverUnrelatedMovers2.atlas_five_eq z z'

theorem recover_iff_from_six :
    (∀ (I : Type) [Finite I] (W : Set Code), W.Finite → ∀ P : Pattern I,
      Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P) ↔
    ∀ n, 6 ≤ n → Atlas z n ⊆ Atlas z' n := by
  rw [recover_iff, ← actual_orbit_iff, atlas_iff]
  constructor
  · exact fun h n _ => h n
  · intro h n
    by_cases hn : n ≤ 5
    · exact (atlas_eq_through_five z z' hn).subset
    · exact h n (by omega)

/-- Exact truncation preserves the identity of a separating source point. -/
theorem missing_persists {m n : ℕ} (h : m ≤ n) {x : Set.Iio o}
    (hx : sig z m x ∉ Atlas z' m) : sig z n x ∉ Atlas z' n := by
  rintro ⟨y, hy⟩
  apply hx
  refine ⟨y, ?_⟩
  rw [← sig_truncate z' h, ← sig_truncate z h, hy]

/-- A failure occurs at a first extension of a previously realized type. -/
theorem failure_iff_first_missing :
    ¬ GraphAgeTransfer (actualCore z).act (actualCore z').act ↔
    ∃ (k : ℕ) (x : Set.Iio o), 5 ≤ k ∧
      (∀ m, m ≤ k → Atlas z m ⊆ Atlas z' m) ∧
      (∀ n, k < n → sig z n x ∉ Atlas z' n) := by
  classical
  rw [atlas_iff]
  constructor
  · intro h
    have e : ∃ n, ¬ Atlas z n ⊆ Atlas z' n := not_forall.mp h
    have bad := Nat.find_spec e
    have lower : 5 < Nat.find e := by
      by_contra! hl
      exact bad (atlas_eq_through_five z z' hl).subset
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp bad
    refine ⟨Nat.find e - 1, x, by omega, ?_, ?_⟩
    · intro m hm
      exact not_not.mp (Nat.find_min e (by omega : m < Nat.find e))
    · intro n hn
      exact missing_persists z z' (by omega : Nat.find e ≤ n) hx
  · rintro ⟨k, x, _, _, hx⟩ h
    exact hx (k + 1) (Nat.lt_succ_self k) (h (k + 1) (Set.mem_range_self x))

/-- It suffices to transfer on arbitrarily high stages, even with gaps. -/
theorem recover_iff_arbitrarily_high :
    (∀ (I : Type) [Finite I] (W : Set Code), W.Finite → ∀ P : Pattern I,
      Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P) ↔
    ∀ m, ∃ n, m ≤ n ∧ Atlas z n ⊆ Atlas z' n := by
  rw [recover_iff, ← actual_orbit_iff]
  constructor
  · exact fun h m => ⟨m, le_rfl, (atlas_iff z z').mp h m⟩
  · intro h
    by_contra bad
    obtain ⟨k, x, _, _, missing⟩ := (failure_iff_first_missing z z').mp bad
    obtain ⟨n, hn, sub⟩ := h (k + 1)
    exact missing n hn (sub (Set.mem_range_self x))

#print axioms recover_iff_arbitrarily_high
#print axioms atlas_eq_through_five
#print axioms recover_iff_from_six
#print axioms missing_persists
#print axioms failure_iff_first_missing

end LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

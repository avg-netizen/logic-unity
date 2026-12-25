import LogicUnity.CrossRepo.RoadMatrixTapeTypes
import LogicUnity.CrossRepo.RoadPatMatAddCore

/-! # The tapes `rankWitness K` lie below the cores of the patterns of resemblance with addition

The rank of `rankWitness (n + 1)`, `n ≥ 1`, is smaller than the type of the core of the patterns of order `n` with addition.
From `RoadMatrixTapeTypes.rankWitness_type` and `PatMat.Add.type_std_le_core`. An upper bound for each tape; nothing is said on the
size of the cores from below, beyond the matrices. -/
namespace LogicUnity.CrossRepo.MatrixTape

open Ordinal OriginalProblems.Patterns Proofs.N27
open Proofs.N61 hiding push

/-- **The rank of the tape with `4 * n + 10` rows is below the core of order `n` with addition.** -/
theorem rankWitness_lt_core {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : Ordinal.{0}, TrackA.Raw.HasRankRaw (rankWitness (n + 1)) a ∧ a < canonicalCoreType n true := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, h1, h2, _⟩ := RoadMatrixTapeTypes.rankWitness_type
  exact ⟨r N, h1 N, (h2 N).2.trans_le (PatMat.Add.type_std_le_core (N + 1) hn)⟩

/-- The supremum of the ranks of the family, the type of all standard matrices, is at most the supremum of these cores. -/
theorem type_all_le_cores : type PatMat.HunAll ≤ ⨆ n : ℕ, canonicalCoreType (n + 1) true := by
  obtain ⟨r, _, h2, h3⟩ := RoadMatrixTapeTypes.rankWitness_type
  rw [← h3]
  exact Ordinal.iSup_le fun N => ((h2 N).2.le.trans (PatMat.Add.type_std_le_core (N + 1) (by omega))).trans
    (Ordinal.le_iSup (fun n : ℕ => canonicalCoreType (n + 1) true) N)

#print axioms rankWitness_lt_core
#print axioms type_all_le_cores
end LogicUnity.CrossRepo.MatrixTape

import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
/-!
# CROSS-ROOT: two tapes of one rank whose runs differ

**`run_two_seqs`**: two tapes of `OrdK` of rank `ω` whose runs with only rule 3 counted end at different numbers, for every start.
So "the Hardy function of the rank" has a meaning only along the sequences of a cone, as in `cone_system`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- **Two tapes of `OrdK` of rank ω whose runs with only rule 3 counted end at different numbers**, for every start. So "the Hardy function of the rank" has a
meaning only along the sequences of a cone. -/
theorem run_two_seqs : HasRankRaw tapW ω ∧ HasRankRaw shiftT ω ∧ OrdK tapW ∧ OrdK shiftT ∧
    (∀ r k, runK 0 0 tapW r k = k+2^(k+1)) ∧ ∀ r k, runK 0 0 shiftT r k = k+2^(k+1)+1 := by
  have b := leaf_body
  have eC : stem ++ chainN 1 = omegaPointer Above.leaf := by decide
  have eD : base++(Above.leaf++[nodeRow 3 4]) = omegaPointer Above.leaf := by decide
  have h := chain_root 1
  rw [eC] at h
  have vD : Valid (base++(Above.leaf++[nodeRow 3 4])) := eD ▸ h.valid
  have rD : Ranked (base++(Above.leaf++[nodeRow 3 4])) := eD ▸ h.ranked
  refine ⟨small_ranks.2.2.1,two_seqs.2.1.2.2.1,two_seqs.1.1,two_seqs.2.1.1,fun r k => by rw [run_tapW]; omega,fun r k => ?_⟩
  have s := run_sum (t:=0) (d:=0) (U:=stem) (D:=Above.leaf++[nodeRow 3 4]) b.valid b.stable ⟨_,small_ranks.1⟩ vD (chain_iso 1) rD r k
  have q : runK 0 0 (base++(Above.leaf++[nodeRow 3 4])) rD k = k+2^(k+1) := by
    have g : ∀ P, P = tapW → ∀ r : Ranked P, runK 0 0 P r k = k+2^(k+1) := by
      rintro _ rfl r; rw [run_tapW]; omega
    exact g _ eD rD
  refine s.trans ?_
  rw [q,run_stem]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

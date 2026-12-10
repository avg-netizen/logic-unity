import LogicUnity.TrackC.ProofsTrim
import LogicUnity.Lanes.AstraC2.NoStrict

/-!
# LogicUnity.TrackC.ProofsDim3General

General real dimension 3 (LU-C-Q5′), in the repository's own terms (C-R16).

The proof is the lane's `LogicUnity.Lanes.AstraC2.dim3_no_strict` (reviewed: every file
re-elaborated from source).  This file restates it as `NoStrict 3` and as a target in the
style of `SystemT.lean`, and draws the consequence for dimension 4 with an isolated
intermediate state through the restriction theorem of C-R13.
-/

namespace LogicUnity.TrackC

/-- **Target `LU-C-Dim3General`:** no real matrix interpretation of dimension 3 with first
diagonal entries at least 1 orients all rules of `𝒯` weakly and any rule strictly. -/
def Target_Dim3General : Prop :=
  ∀ (I : MatrixInterp 3),
    (∀ σ, 1 ≤ I.mat σ 0 0) → I.WeaklyOrients → ∀ r : Rule, ¬ I.StrictlyOrients r

/-- Dimension 3 is settled. -/
theorem noStrict_three : NoStrict 3 :=
  fun J h00 hw r => LogicUnity.Lanes.AstraC2.dim3_no_strict J h00 hw r

theorem target_dim3General : Target_Dim3General :=
  fun I h00 hw r => noStrict_three I h00 hw r

/-- Dimension 4 with an intermediate state that receives nothing. -/
theorem dim4_no_isolated_col (I : MatrixInterp 4) (m : Fin 5) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 4) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hcol : ∀ σ i, i ≠ m → I.mat σ i m = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_isolated_col noStrict_three I m hm0 hml h00 hw hcol

/-- Dimension 4 with an intermediate state that sends nothing. -/
theorem dim4_no_isolated_row (I : MatrixInterp 4) (m : Fin 5) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 4) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hrow : ∀ σ j, j ≠ m → I.mat σ m j = 0) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_isolated_row noStrict_three I m hm0 hml h00 hw hrow

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.target_dim3General
#print axioms LogicUnity.TrackC.dim4_no_isolated_col
#print axioms LogicUnity.TrackC.dim4_no_isolated_row

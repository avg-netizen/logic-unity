import LogicUnity.CrossRepo.GeminiCrossRootOmegaNonIsolatedGeneral
import LogicUnity.CrossRepo.BOGainMultiplication
import LogicUnity.CrossRepo.BOReactivatedBridge
import LogicUnity.CrossRepo.ParamChildBlock

/-!
# Exact rank of `omegaPointer D₃` (Row 7 counterexample)

Settles the open question in Row 7 of `lanes/main/BLOCKED-OPUS56.md` regarding the rank
of the ω-pointer in the non-isolated counterexample `D₃` from
`GeminiCrossRootOmegaNonIsolatedGeneral`:

* `omegaPointer_D₃_eq_floor_F`: `omegaPointer D₃ = Floor.F` definitionally (`rfl`).
* `copies_D₃_eq_named_pairs` / `copies_D₃_eq_floor_bare`: for every `n : ℕ`,
  `base ++ copies 3 D₃ n = Floor.bare n`.
* `omegaPointer_D₃_exact_rank`: unconditionally in ZFC (standard axioms only),
  `HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν`, where
  `ν = ⨆ n, BOCutSeries.gain (n + 1)` is the exact rank of `Named.bo` and
  `BOGainLimit.gainLimit`.
* `omegaPointer_D₃_rank_iff_bo` and `omegaPointer_D₃_rank_iff_gainLimit`:
  `HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α ↔ HasRankRaw gainLimit α`.
* `copies_D₃_exact_rank`: for every `n : ℕ`,
  `HasRankRaw (base ++ copies 3 D₃ n) (BOCutSeries.partialSum BOCutSeries.gain n)`.
* `copies_D₃_two_exact_rank`: `HasRankRaw (base ++ copies 3 D₃ 2) smallVeblenOrdinal`.
* Unconditional ZFC lower bounds and closure properties on the exact rank `ν` of
  `omegaPointer D₃`, including `smallVeblenOrdinal * smallVeblenOrdinal < ν` and closure
  under right multiplication by `ω`, `ω ^ ω`, and `(ω ^ ω) ^ ω`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo
open RawBLPWellFormed RawTransientClosure RawIsolatedProduct RawOrderedCopy RawMacroLeaves
open GeminiCrossRootOmegaNonIsolatedGeneral
open BOCutSeries BOGainLimit BOGainSeriesValue BOGainMultiplication
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Syntactic identification with `Floor.F` and `Floor.bare` -/

/-- The Row 7 counterexample `omegaPointer D₃` is definitionally equal to `Floor.F`. -/
theorem omegaPointer_D₃_eq_floor_F : omegaPointer D₃ = Floor.F := rfl

/-- The `n`-fold copy body `RawTransientClosure.copies 3 D₃ n` coincides with `Named.pairs 3 n`. -/
theorem copies_D₃_eq_named_pairs (n : ℕ) :
    RawTransientClosure.copies 3 D₃ n = Named.pairs 3 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RawTransientClosure.copies, Named.pairs, ih]
    congr 1
    simp only [D₃, Named.pair, nodeRow, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, mapRow, sh]
    simp only [show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (2 : ℕ) < 3 by decide, show ¬ (3 : ℕ) < 3 by decide,
      show ¬ (4 : ℕ) < 3 by decide, show ¬ (5 : ℕ) < 3 by decide,
      ↓reduceIte, zero_add]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;>
      refine Prod.ext ?_ rfl <;>
      simp only [List.cons.injEq, and_true, true_and] <;>
      omega

/-- For every `n : ℕ`, `base ++ RawTransientClosure.copies 3 D₃ n` coincides with `Floor.bare n`. -/
theorem copies_D₃_eq_floor_bare (n : ℕ) :
    base ++ RawTransientClosure.copies 3 D₃ n = Floor.bare n := by
  rw [copies_D₃_eq_named_pairs, Floor.bare]

/-! ## 2. Exact ranks of `omegaPointer D₃` and its finite copy iterates -/

/-- For every `α`, `omegaPointer D₃` has raw rank `α` iff `Named.bo` has raw rank `α`. -/
theorem omegaPointer_D₃_rank_iff_bo (α : O) :
    HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α := by
  rw [omegaPointer_D₃_eq_floor_F]
  exact Floor.floor_bo α

/-- For every `α`, `omegaPointer D₃` has raw rank `α` iff `BOGainLimit.gainLimit` has raw rank `α`. -/
theorem omegaPointer_D₃_rank_iff_gainLimit (α : O) :
    HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw gainLimit α :=
  (omegaPointer_D₃_rank_iff_bo α).trans (bo_rank_iff_same_as_gain_limit α)

/-- Unconditional ZFC exact rank of `omegaPointer D₃`: it equals `BOGainSeriesValue.ν`
(`= ⨆ n, BOCutSeries.gain (n + 1)`), the exact rank of `Named.bo` and `gainLimit`. -/
theorem omegaPointer_D₃_exact_rank :
    HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν :=
  (omegaPointer_D₃_rank_iff_bo BOGainSeriesValue.ν).mpr bo_has_compact_rank

/-- `omegaPointer D₃` is unconditionally ranked in ZFC. -/
theorem omegaPointer_D₃_ranked : Ranked (omegaPointer D₃) :=
  ⟨BOGainSeriesValue.ν, omegaPointer_D₃_exact_rank⟩

/-- Exact series expression for the rank of `omegaPointer D₃`. -/
theorem omegaPointer_D₃_exact_series :
    HasRankRaw (omegaPointer D₃) (⨆ n, partialSum gain n) :=
  (omegaPointer_D₃_rank_iff_bo _).mpr bo_exact_series

/-- Exact rank of every finite copy iterate `base ++ RawTransientClosure.copies 3 D₃ n`. -/
theorem copies_D₃_exact_rank (n : ℕ) :
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ n) (partialSum gain n) := by
  rw [copies_D₃_eq_floor_bare]
  exact stage_rank n

/-- Exact rank of the second copy iterate `base ++ RawTransientClosure.copies 3 D₃ 2`: it is `smallVeblenOrdinal`. -/
theorem copies_D₃_two_exact_rank :
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ 2) smallVeblenOrdinal := by
  have h := copies_D₃_exact_rank 2
  have hsum : partialSum gain 2 = smallVeblenOrdinal := by
    simp only [partialSum, zero_add, gain_zero, gain_one]
    have small : LogicUnity.Lanes.AstraA3.Domination.Small (ω ^ ω : O) := by
      simpa using LogicUnity.Lanes.AstraA3.Domination.sm_one.pow.pow
    have hlt : ω ^ ω < smallVeblenOrdinal := by
      rw [← candidate_eq_smallVeblenOrdinal]
      exact (LogicUnity.Lanes.AstraA3.Domination.small_iff _).1 small
    have hpr : Ordinal.IsPrincipal (· + ·) smallVeblenOrdinal := by
      rw [← candidate_eq_smallVeblenOrdinal]
      simpa only [LogicUnity.Lanes.AstraA3.candidate_epsilon] using
        isPrincipal_add_omega0_opow LogicUnity.Lanes.AstraA2.Operators.candidate
    exact hpr.add_eq_right hlt
  rwa [hsum] at h

/-! ## 3. Quantitative bounds and closure properties of the exact rank `ν` -/

/-- `smallVeblenOrdinal < ν` (the exact rank of `omegaPointer D₃`). -/
theorem svo_lt_omegaPointer_D₃_rank :
    smallVeblenOrdinal < BOGainSeriesValue.ν := by
  rw [← gain_one]
  exact gain_strict_below_compact_limit 1

/-- `smallVeblenOrdinal * smallVeblenOrdinal < ν`. -/
theorem svo_sq_lt_omegaPointer_D₃_rank :
    smallVeblenOrdinal * smallVeblenOrdinal < BOGainSeriesValue.ν :=
  ParamChildBlock.gain_two_square.trans_lt (gain_strict_below_compact_limit 2)

/-- The exact rank `ν` of `omegaPointer D₃` is closed under right multiplication by `ω`,
`ω ^ ω`, and `(ω ^ ω) ^ ω`. -/
theorem omegaPointer_D₃_rank_closure {x : O} (hx : x < BOGainSeriesValue.ν) :
    x * ω < BOGainSeriesValue.ν ∧
    x * ω ^ ω < BOGainSeriesValue.ν ∧
    x * (ω ^ ω) ^ ω < BOGainSeriesValue.ν :=
  ⟨compact_limit_closed_mul_omega hx,
   BOReactivatedPointer.compact_limit_closed_mul_omega_pow_omega hx,
   BOReactivatedBridge.compact_limit_closed_bridge_factor hx⟩

/-- Combined summary theorem for the Row 7 counterexample `D₃`. -/
theorem row7_D₃_exact_rank_summary :
    omegaPointer D₃ = Floor.F ∧
    HasRankRaw (base ++ D₃) (ω ^ ω) ∧
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ 2) smallVeblenOrdinal ∧
    HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν ∧
    (∀ α, HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α) ∧
    smallVeblenOrdinal * smallVeblenOrdinal < BOGainSeriesValue.ν :=
  ⟨omegaPointer_D₃_eq_floor_F,
   D₃_rank,
   copies_D₃_two_exact_rank,
   omegaPointer_D₃_exact_rank,
   omegaPointer_D₃_rank_iff_bo,
   svo_sq_lt_omegaPointer_D₃_rank⟩

end LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank

#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_eq_floor_F
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_eq_floor_bare
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_rank_iff_bo
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_rank_iff_gainLimit
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_exact_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_exact_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_two_exact_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.svo_sq_lt_omegaPointer_D₃_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.row7_D₃_exact_rank_summary

# Exact rank of `omegaPointer D₃` (Row 7 counterexample)

**File**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootD3ExactRank.lean`  
**Module**: `LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank`  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0402-gemini-cross-root-d3-exact-rank.md`  
**Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootD3ExactRank.lean` — compiles with zero errors, zero warnings, zero `sorry`, zero `native_decide`.

## Main Lean statements (all hypotheses shown; none beyond standard ZFC)

```lean
theorem omegaPointer_D₃_eq_floor_F : omegaPointer D₃ = Floor.F

theorem copies_D₃_eq_floor_bare (n : ℕ) :
    base ++ RawTransientClosure.copies 3 D₃ n = Floor.bare n

theorem omegaPointer_D₃_exact_rank :
    HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν

theorem omegaPointer_D₃_rank_iff_bo (α : Ordinal.{0}) :
    HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α

theorem copies_D₃_exact_rank (n : ℕ) :
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ n)
      (BOCutSeries.partialSum BOCutSeries.gain n)

theorem copies_D₃_two_exact_rank :
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ 2) smallVeblenOrdinal

theorem row7_D₃_exact_rank_summary :
    omegaPointer D₃ = Floor.F ∧
    HasRankRaw (base ++ D₃) (ω ^ ω) ∧
    HasRankRaw (base ++ RawTransientClosure.copies 3 D₃ 2) smallVeblenOrdinal ∧
    HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν ∧
    (∀ α, HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α) ∧
    smallVeblenOrdinal * smallVeblenOrdinal < BOGainSeriesValue.ν
```

## Scope verdict

This settles **part of** Row 7 of `lanes/main/BLOCKED-OPUS56.md` — specifically, it completely settles the second open sub-question ("the rank of the pointer in the counterexample") by proving unconditionally in ZFC that `omegaPointer D₃` is definitionally `Floor.F`, has exact rank `BOGainSeriesValue.ν` (the exact rank of `Named.bo` and `BOGainLimit.gainLimit`), and has finite copy iterates `base ++ copies 3 D₃ n` of exact rank `partialSum gain n` (in particular `smallVeblenOrdinal` at `n = 2`) [Lean].

## What is still open

1. **Characterization of bodies (first half of Row 7)**: Determining the exact class of valid, stable, non-isolated bodies `D` for which `HasRankRaw (omegaPointer D) (a * ω)` holds (beyond `GeminiCrossRootOmegaNonIsolated`'s crossing-word monoid) remains open [source].
2. **Closed-form ordinal calibration of `BOGainSeriesValue.ν`**: `BOGainSeriesValue.ν = ⨆ n, BOCutSeries.gain (n + 1)` is the exact ZFC rank of `Named.bo`, `Floor.F`, and `BOGainLimit.gainLimit` [source]; pinning `ν` to a standard Bachmann-Howard notation is the separate BO-calibration problem in `BOCalibrationEndpoint` / `ParamChildBlock` / `DeepRequestsLimit` [source].

## Key results and proof summary

- **Definitional identity**: `omegaPointer D₃ = base ++ D₃ ++ [nodeRow 3 5]` is definitionally equal (`rfl`) to `LogicUnity.Lanes.AstraA7.Floor.F = startTape 1 ++ [nodeRow 3 5]` [Lean].
- **Copy-iterate identity**: By induction on `n`, `RawTransientClosure.copies 3 D₃ n = Named.pairs 3 n`, hence `base ++ RawTransientClosure.copies 3 D₃ n = Floor.bare n` for all `n : ℕ` [Lean].
- **Unconditional ZFC rank**: Combining `omegaPointer_D₃_eq_floor_F` with `Floor.floor_bo` and `BOGainMultiplication.bo_has_compact_rank` gives `HasRankRaw (omegaPointer D₃) BOGainSeriesValue.ν` (removing the rank-existence hypothesis of `omegaPointer_D₃_strict_of_ranked` in `GeminiCrossRootOmegaNonIsolatedGeneral`) and `HasRankRaw (omegaPointer D₃) α ↔ HasRankRaw Named.bo α ↔ HasRankRaw gainLimit α` [Lean].
- **Finite iterates & lower bounds**: `copies_D₃_exact_rank` gives exact rank `partialSum gain n` for every `n`, specializing to `ω ^ ω` at `n = 1` and `smallVeblenOrdinal` at `n = 2` (`copies_D₃_two_exact_rank`) [Lean]. For `ν` itself, `smallVeblenOrdinal * smallVeblenOrdinal < ν` (`svo_sq_lt_omegaPointer_D₃_rank`) and `ν` is closed under right multiplication by `ω`, `ω ^ ω`, and `(ω ^ ω) ^ ω` (`omegaPointer_D₃_rank_closure`) [Lean].

## Verbatim `#print axioms` output

```text
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_eq_floor_F' does not depend on any axioms
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_eq_floor_bare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_rank_iff_bo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_rank_iff_gainLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.omegaPointer_D₃_exact_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_exact_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.copies_D₃_two_exact_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.svo_sq_lt_omegaPointer_D₃_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootD3ExactRank.row7_D₃_exact_rank_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

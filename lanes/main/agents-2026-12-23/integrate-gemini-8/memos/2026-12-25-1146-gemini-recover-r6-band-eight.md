# PARTIAL: Stage-8 `[sigma z, γ 3)` (`R6`) Atlas Rigidity (Row 12 / `RECOVER`)

**Status: PARTIAL** — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR6BandEight.lean` (2,053 lines) does **not** yet compile as a whole. Lines 1–880 compile cleanly with `EXIT=0` in 33.3s (`/srv/vault/projects/gemini-mcp/bin/lean -j2`), while lines 881–2053 hit a deterministic `whnf` timeout starting at line 890 (`crit_num_48`). No `sorry`, no `native_decide`, and no import of `RoadFiniteProofOrder` appear anywhere in the draft.

## Target Main Theorem (Drafted, Not Yet Compiled)

```lean
theorem r6BandAtlas_eight_eq_canonical
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    R6BandAtlas z 8 = ({sigOfRank 8 rk8_R6} : Finset (StageSig 8))

theorem r6BandAtlas_eight_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'} (z' : Self ho') :
    R6BandAtlas z 8 = R6BandAtlas z' 8
```

## Already-Compiled Subtheorem (Lines 1–880, `EXIT=0` in 33.3s) [Lean]

```lean
theorem act_z_gamma_three
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    (universeAlgebra ho).act z (RealizeAbstractTables.gamma (universeAlgebra ho) z 3) =
      RealizeAbstractTables.gamma (universeAlgebra ho) z 8
```

Also compiled in lines 1–880: `a8_table_ok`, `a9_low_ok` (verified `BTree` realizations of $A_8$ and the lower half of $A_9$), `agree_mul_seven`, `act_app_eq_of_a8_lt_gamma_eight`, `act_crit_ge_gamma_eight_of_a8_top`, `act_mul16_of_lt_gamma_four`, `act_mul8_of_lt_gamma_three`, `act_mul64_of_lt_gamma_six`, `act_mul32_of_lt_gamma_five`, `crit_num_240`, `crit_num_224`, and `crit_num_192` [Lean].

## Scope Assessment

This work settles **part of** Row 12 (`RECOVER`) once completed—specifically, it would unconditionally eliminate the entire `[sigma z, γ_z(3))` (`R6`) band at stage 8 without any `A_8`/threshold hypotheses—while leaving the other bands (`[0, γ 0)`, `[γ 0, γ 1)`, `[γ 1, γ 2)`, `[γ 2, sigma z)`, `[γ 3, γ 4)`, `[γ 4, γ 8)`) and the general stage-$n$ separation question open [hand].

## What Is Still Open & Exact Compilation Errors

1. **Exact blocker in `GeminiRecoverR6BandEight.lean` (lines 881–966)** [Lean]:
   When checking lines 1–970 with `set_option maxHeartbeats 40000` from line 880 onward, Lean reports deterministic `whnf` timeouts specifically on the `hag.crit` calls inside:
   - Line 890 (`crit_num_48`): `(deterministic) timeout at whnf` on `exact (hag.crit (.inl hle)).symm`
   - Line 903 (`crit_num_12`): `(deterministic) timeout at whnf` on `exact (hag.crit (.inl hle)).symm`
   - Line 924 (`act_z_gamma_two`): `(deterministic) timeout at whnf` on `exact hag.crit (.inr hle)`
   - By contrast, `bounded_z_below_gamma_four`, `tau`, `tau_lt_gamma_four`, `act_z_le_tau`, `lt_tau_exists`, and `act_z_lt_tau` (lines 926–964) elaborated cleanly in the same run [Lean].
   - **Likely cause / fix for handover** [hand]: Check the exact statement of `RealizeAbstractRestriction.Agree.crit` (whether it expects `<` vs `≤` or whether unifying `num Alg z 48` / `gamma Alg z 4` inside `hag.crit` triggers recursive unfolding of `num` in `whnf`). Avoiding definitional reduction of `num Alg z k` (e.g., via `crit_eq_of_fix_and_move` or explicit `rw` before `hag.crit`) should eliminate the timeout in `crit_num_48`, `crit_num_12`, `act_z_gamma_two`, and analogous calls in Sections 3–7.
2. **Uncompiled remainder** [hand]: Lines 965–2053 (remaining Section 3 threshold laws, Section 4 `R6` live/dead classification of all 256 numerals into 17 strictly ordered live classes of 89 numerals + 167 dead numerals, and Sections 5–7 `rk8_R6` verification and main theorems) have been drafted in full in `GeminiRecoverR6BandEight.lean` and verified combinatorially by Python [computation], but have not yet been typechecked by Lean because of the line-890 `whnf` bottleneck.
3. **`#print axioms` output**: Not yet available for the full module because full compilation did not finish. The draft contains zero `sorry`, zero `native_decide`, and imports only `LogicUnity.CrossRepo.GeminiRecoverAtlasBridge` and `LogicUnity.CrossRepo.GeminiRecoverTwoPoints` (never `RoadFiniteProofOrder`).
4. **Remaining Row 12 mathematics** [hand][source]: Even after `GeminiRecoverR6BandEight.lean` compiles, stage-8 rigidity on the remaining bands outside `[sigma z, γ 3)` and finding a genuine stage-$n$ separating point (or proving general rigidity across bands/stages) remain open.

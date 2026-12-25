# Row 12 (`RECOVER`): Unconditional Stage-7 `[γ 2, sigma z)` (`R5a..R5e`) Atlas Rigidity

- **Status**: `DONE`
- **Lean module**: `LogicUnity.CrossRepo.GeminiRecoverR5BandSeven` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverR5BandSeven.lean`, 2626 lines; compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2` — exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, no `RoadFiniteProofOrder` import) `[Lean]`

## Main Lean Statements (with all hypotheses)

In `namespace LogicUnity.CrossRepo.GeminiRecoverR5BandSeven`, with `universe u v` `[Lean]`:

```lean
def R5BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z ∧ sig z n x = s}

theorem canonicalR5Atlas7_card : canonicalR5Atlas7.card = 5

theorem r5BandAtlas_seven_eq_canonical {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    R5BandAtlas z 7 = (canonicalR5Atlas7 : Set (Signature 7))

theorem r5BandAtlas_seven_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R5BandAtlas z 7 = R5BandAtlas z' 7

theorem not_separating_in_R5_stage_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    ¬ (gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z)
```

## Scope Verdict

This completely settles the claimed narrow question (unconditional stage-7 atlas rigidity on the `[γ 2, sigma z)` / `R5a..R5e` band across all limit ordinals and unrelated strong movers), which closes one band of stage 7 and is part of Row 12 (`RECOVER`) `[Lean]`.

## What Is Still Open

- **Stage 7 (`n = 7`)**: With `[0, mu z)`, `[mu z, γ 2)`, `[γ 2, sigma z)` (this file), `[sigma z, γ 3)` (`R6`), `[μ₄, γ 4)`, and `[γ 4, o)` all unconditionally rigid, the only remaining unclosed stage-7 band is `[γ 3, μ₄)` (claimed separately in `2026-12-25-0721-gemini-recover-band-three-four-seven.md`), followed by the final stage-7 assembly `Atlas z 7 = Atlas z' 7` `[source]`.
- **Higher stages (`n ≥ 8`) and Row 12 (`RECOVER`)**: Whether `Atlas z n = Atlas z' n` holds for all `n` (or whether two unrelated strong movers can be separated at some stage `n ≥ 8`) remains open `[source]`.

## `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRecoverR5BandSeven.canonicalR5Atlas7_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandSeven.r5BandAtlas_seven_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandSeven.r5BandAtlas_seven_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverR5BandSeven.not_separating_in_R5_stage_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & General Law

1. **Uniform stage-7 liveness (`53` live / `75` dead)** `[Lean]`: For every `x ∈ [γ 2, sigma z)`, all 75 numerals outside the 53 live indices satisfy `a7Tbl m 4 = 128`, hence `m(x) ≥ m(γ 2) ≥ γ 7`. The 53 live numerals partition into:
   - `m % 8 = 0` (16 numerals, value `x`),
   - `m % 16 = 4` (8 numerals, value `4(x) ∈ (x, γ 4)`),
   - four base families `b ∈ {12, 3, 2, 1}` in `[γ 4, γ 5)`: `{b, b+32, b+64, b+96}` (value `b(x)`), `{b+16, b+80}` (value `16(b(x)) ∈ [γ 5, γ 6)`), `{b+48}` (value `48(b(x)) = 16(16(b(x))) ∈ [γ 6, γ 7)`),
   - the single numeral `m = 15`, which is strictly below `γ 7` because `15(x) < 15(γ 3) = γ 7`.
2. **Placement of `15(x)` via `15 * 3 = 48` and `act_app_lt_act_iff`** `[Lean]`: Let `a := adj (num 3) x ≤ k1 z` (using `x < sigma z`).
   - On **`R5a`** (`x = 3(a)`, equivalently `12(x) = 3(x) = 2(x) = 1(x)`): `15(a) = 12(x)`, so `15(x) = 15(3(a)) = 48(15(a)) = 48(12(x)) = 60(x) = 51(x) = 50(x) = 49(x)`. Thus `15(x)` collapses into the top tier, yielding **5** strict rank classes (`0..4`).
   - On **`R5b..R5e`** (`x < 3(a)`): every `b ∈ {12, 3, 2, 1}` satisfies `b(x) < 15(a)` (since `15(k1) = γ 5 > b(x)` when `a = k1`, and `15(a) = 12(3(a)) = b(3(a)) > b(x)` when `a < k1`). Applying `act_app_lt_act_iff` to `15 * 3 = 48` forces `48(b(x)) < 15(x)` strictly for all four bases, placing `15(x)` strictly above the entire `[γ 6, γ 7)` tier and yielding **12, 12, 15, 15** strict rank classes on `R5b, R5c, R5d, R5e` respectively.
3. **Zero-duplication exhaustion and witnesses via `canonicalAtlas5`** `[Lean]`: Both the 5-way exhaustion (`R5a..R5e` cover every stage-5 signature in `[γ 2, sigma z)`) and the existence of witnesses for all five classes in any strong mover `z` are proved by kernel `decide` over `GeminiRecoverUnrelatedMovers2.canonicalAtlas5` and transported via `atlas_eq_canonical5 z`.

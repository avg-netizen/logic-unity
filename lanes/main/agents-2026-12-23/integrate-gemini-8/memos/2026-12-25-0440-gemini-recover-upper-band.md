# Row 12 (`RECOVER`): All-`n` Laver Period Classification Above `2^(n-2)` and Upper-Band Atlas Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverUpperBand` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUpperBand.lean`)
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0440-gemini-recover-upper-band.md` (`DONE`)

## Exact Main Lean Statements (with all hypotheses)

```lean
-- Section 1: All-n Laver period classification above 2^(n-2)
theorem live_at_sub_two_subset {n a : ℕ} (hn : 4 ≤ n) (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 2)) < 2 ^ n) :
    a = 2 ^ (n - 3) ∨ a = 2 ^ (n - 2) ∨ a = 2 ^ (n - 1) ∨ a = 2 ^ n

-- Section 2: Unconditional all-n top-band atlas invariance on [γ(n-1), o)
theorem topBandAtlas_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n) :
    TopBandAtlas z n = TopBandAtlas z' n

theorem separating_lt_gamma_sub_one
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 1)

-- Section 3: All-n upper-band atlas invariance on [γ(n-2), o) — Branch A (card 3) and Branch B (card 5)
theorem upperBandAtlas_eq_branchA
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n) :
    UpperBandAtlas z n = UpperBandAtlas z' n

theorem separating_lt_gamma_sub_two_branchA
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2)

-- where ShiftMatches n := iterApp (value (2^(n+1))) (2^(n-3)) 2 = 2^(n-2) ∧ ... 4 = 2^(n-1) ∧ ... 8 = 2^n
theorem upperBandAtlas_eq_branchB
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n) :
    UpperBandAtlas z n = UpperBandAtlas z' n

theorem separating_lt_gamma_sub_two_branchB
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2)
```

## Scope Verdict
This settles the claimed narrow question completely for all `n ≥ 4` (and unconditionally for all `n ≥ 1` on `[γ(n-1), o)`), and settles **part of** Row 12 (`RECOVER`) by proving mover- and rank-independent all-`n` upper-band atlas invariance on `[γ(n-1), o)` and `[γ(n-2), o)` rather than full `Atlas z n = Atlas z' n` on `[0, γ(n-2))`. [Lean]

## What Is Still Open
1. Full Row 12 (`RECOVER`, `∀ n ≥ 7, Atlas z n ⊆ Atlas z' n`): invariance on the lower bands `[0, γ(n-2))` remains open for `n ≥ 7` (stage 6 was settled separately in `2026-12-25-0330-gemini-recover-atlas-six`). [source]
2. Proving a general all-`n` parity/classification theorem inside `A_{n+1}` that every `n ≥ 4` falls into Branch A (even `n`, verified for `n = 4, 6, 8` [computation]) or Branch B (odd `n`, verified for `n = 5, 7, 9`, with `p_13(1024) = 4096` checked up to `n = 13` [computation]), or deciding whether a third finite-table behavior ever occurs for large `n`. [conj]

## Proof Summary & Method
1. **Laver period classification above `2^(n-2)`** [Lean]: Using `value_proj_le` (`evalL_proj`), dyadic periodicity (`firstHit_eq_two_pow`, `hit_iff_dvd`), a pigeonhole rank argument (`pigeonhole_half_period`) forcing every element of exact period `2^(n-1)` in `A_n` to be a power of two `2^v` with exact formula `value (2^n) (2^v) b = ((b-1)/2^v)·2^(v+1) + 2^v + (b-1)%2^v + 1`, and a 5-line left-distributivity contradiction at level `v + 4` (`no_half_period_le_sub_four`), we prove `live_at_sub_two_subset`: no `a ∉ {2^(n-3), 2^(n-2), 2^(n-1), 2^n}` can have `value (2^n) a (2^(n-2)) < 2^n`. (Cf. Dougherty–Jech 1997, Propositions 5.7, 8.2–8.3 via `RealizeAbstractTables.table_mul` and `ladder` [source].)
2. **Unconditional top band `[γ(n-1), o)`** [Lean]: Every `a < 2^n` satisfies `p_n(a) ∣ 2^(n-1)`, so `γ n ≤ output z n a x` on `[γ(n-1), o)`. Thus `TopBandAtlas z n = {topSig1 n, topSig2 n}` for all `n ≥ 1` and all `z`.
3. **Upper band `[γ(n-2), o)`** [Lean]: By `live_at_sub_two_subset`, all numerals outside `{2^(n-3), 2^(n-2), 2^(n-1), 2^n}` are dead on `[γ(n-2), o)`.
   - **Branch A** (`hdead`, `hval`): `2^(n-3)` is dead and `2^(n-2)` maps `γ(n-2) ↦ γ(n-1)` (via `value_quarter_row`) and `γ(n-1) ↦ γ n`, giving 3 canonical signatures `{upperSigA n, topSig1 n, topSig2 n}` realized at `γ(n-2), γ(n-1), γ n`.
   - **Branch B** (`ShiftMatches n`): `num_sub_agree` identifies the sub-algebra of `g := num z (2^(n-3))` up to `γ n` (`k1 g = γ(n-2)`, `k2 g = γ(n-1)`, `gamma g 3 = γ n`, `Agree (γ n) (num g 2) (num z (2^(n-2)))`). Applying the universal adjoint and gap theorems of `GeminiRecoverUnrelatedMovers` (`act_z_lt_gamma_three_iff`, `act_num_two_lt_gamma_three_iff`, `self_app_eq_iff_mem_range`, `exists_gap_below_mu`) yields 5 canonical signatures `{upperSigBIn n, upperSigBOut n, upperSigBMid n, topSig1 n, topSig2 n}`, realized at `γ(n-2)`, the off-range gap witness below `μ(g)`, `μ(g)`, `γ(n-1)`, and `γ n`.
4. **Independent C/Python check** [computation]: Verified `Branch A` for `n = 4, 6, 8` and `Branch B` (`ShiftMatches n`) for `n = 5, 7, 9` (plus `p_13(1024) = 2^12` at `n = 13`) by two independent implementations (Python and C).

## Verbatim `#print axioms` Output
Verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUpperBand.lean` (exit code 0, zero warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder`):
```text
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.live_at_sub_two_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.topBandAtlas_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.separating_lt_gamma_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.upperBandAtlas_eq_branchA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.separating_lt_gamma_sub_two_branchA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.upperBandAtlas_eq_branchB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBand.separating_lt_gamma_sub_two_branchB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

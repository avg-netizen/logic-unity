# Memo: Two-Point RECOVER (`Fin 2`) — Unconditional Cases, Separation from Critical Names, and Exact `EqBandAtlas` Reduction

- **Date**: 2026-12-24 14:45 CST
- **Target**: Row 24 (`recover-two`) of `lanes/main/BLOCKED-OPUS56.md`, advancing Queue target **RECOVER** (Row 12) of `ROADMAP.md`.
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1435-gemini-recover-two-points.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverTwoPoints.lean` (module `LogicUnity.CrossRepo.GeminiRecoverTwoPoints`)
- **Repository edits**: None (inbox delivery only).

---

## 1. Executive Summary (Plain Statement of Scope and Limitations)

**Question (Row 24)**: For any two strong movers `z : Self ho` (at limit rank `o`) and `z' : Self ho'` (at limit rank `o'`), do `z` and `z'` show the same finite unlabelled patterns on two arbitrary points (`Fin 2`)?

**Honest status**: Full two-point recovery across all finite code sets `W` and all stages `n` is **not** closed unconditionally here. It remains **open from stage `n = 6` onward**. What is proved in Lean (zero `sorry`, zero `native_decide`, standard axioms only) is:

1. **Unconditional invariance** for:
   - all degenerate equal-point patterns (`¬ P.lt 0 1 ∧ ¬ P.lt 1 0`), even for infinite `W`;
   - all no-edge two-point patterns (`∀ w ∈ W, ¬ P.move w 0 1 ∧ ¬ P.move w 1 0`) on any finite `W`;
   - all single-code sets `W = {w}` of arbitrary depth (no stage bound);
   - all two-point patterns witnessed below `γ 5` with codes of critical index `≤ 5` (via `GeminiRecoverAtlasBridge.atlas_eq_through_five`).
2. **Strict separation from critical names (`ObservesNamed`)**: unlike the 1-point case (`RoadRecoverOne.one_named`, where every non-trivial 1-point pattern is realized on critical names `γ n`), there is an explicit 3-code set `W3 = {num 1, num 2, num 4}` and a 2-point pattern `P3` such that **every** strong mover `z` satisfies `Observes z W3 P3 ∧ ¬ ObservesNamed z W3 P3`. The witness is a gap point `x₀ ∈ (κ₁, μ) \ range(z)` paired with `x₁ = z(x₀)`. Thus the 1-point proof strategy cannot extend to `Fin 2`.
3. **Exact finite-atlas characterization (`EqBandAtlas`) and reduction to `n ≥ 6`**: full two-point pattern transfer between `z` and `z'` (all finite `W`, all `P : Pattern (Fin 2)`) is **equivalent** (`↔`) to `∀ n, EqBandAtlas z n ⊆ EqBandAtlas z' n`, and unconditionally `EqBandAtlas z n = EqBandAtlas z' n` for all `n ≤ 5`, reducing two-point RECOVER exactly to:
   $$\forall n \ge 6,\quad \mathrm{EqBandAtlas}(z, n) \subseteq \mathrm{EqBandAtlas}(z', n).$$
   Note that `EqBandAtlas` is strictly coarser in form than the full order-comparison `Atlas` of `DotRecoverFullOrbitAtlas` (it records only the band profiles of `x` and `y = output a₀ x` below `γ 0, ..., γ n` and the single equality fiber `{a | output a x = y}`, rather than the full pairwise `<` matrix on all `2^n` outputs). Whether `EqBandAtlas` inclusion at `n ≥ 6` is genuinely easier to settle than full `Atlas` inclusion at `n ≥ 6` — or whether a mover-dependent collision fiber can appear at `n = 6` — remains open.

---

## 2. Graded Claim Table

| # | Claim | Grade | Theorem / Location |
|---|-------|-------|--------------------|
| 1 | Equal-point `Fin 2` patterns (`¬ P.lt 0 1 ∧ ¬ P.lt 1 0`) reduce to 1-point patterns and are invariant across all movers and limit ranks (for any `W`, even infinite). | **Lean-checked** | `two_invariant_of_eq` |
| 2 | Ordered no-edge `Fin 2` patterns on finite `W` are characterized solely by `RealizeQiComparison.index H w` and two band indices `m₀ ≤ m₁`, using `bandBase` and the `ℕ`-sequence `bandStep` to avoid the finite image `{eval w x₀ \| w ∈ W}`. | **Lean-checked** | `two_no_edge_iff_ordered` |
| 3 | Every no-edge `Fin 2` pattern (`∀ w ∈ W, ¬ P.move w 0 1 ∧ ¬ P.move w 1 0`) on any finite `W` is invariant across all movers and limit ranks. | **Lean-checked** | `two_invariant_of_no_edge` |
| 4 | Every single-code `Fin 2` pattern (`W = {w}`, arbitrary code `w : Code`, no bound on critical index or stage) is invariant across all movers and limit ranks. | **Lean-checked** | `two_invariant_singleton` |
| 5 | Explicit 3-code separation from critical names: for `W3 = {pureCode 0, pureCode 1, pureCode 3}` (evaluating to `z`, `z · z`, `num 4`), every strong mover `z` satisfies `Observes z W3 P3 ∧ ¬ ObservesNamed z W3 P3`. | **Lean-checked** | `two_not_named_witness` |
| 6 | Full two-point pattern transfer (`∀ finite W, ∀ P : Pattern (Fin 2), Observes z W P → Observes z' W P`) holds **iff** `∀ n, EqBandAtlas z n ⊆ EqBandAtlas z' n`. | **Lean-checked** | `two_recover_iff_eqBandAtlas` (`eqBandAtlas_of_two_recover`, `two_recover_of_eqBandAtlas`) |
| 7 | Full orbit-atlas inclusion at stage `n` implies equality-and-band atlas inclusion at stage `n`: `Atlas z n ⊆ Atlas z' n → EqBandAtlas z n ⊆ EqBandAtlas z' n`. | **Lean-checked** | `eqBandAtlas_subset_of_atlas` |
| 8 | For all `n ≤ 5` and any two strong movers `z, z'` at any limit ranks `o, o'`, `EqBandAtlas z n = EqBandAtlas z' n`. | **Lean-checked** | `eqBandAtlas_eq_through_five` |
| 9 | Every `Fin 2` pattern on a finite `W` with `∀ w ∈ W, index H w ≤ 5` witnessed below `γ 5` transfers unconditionally from `z` to `z'`. | **Lean-checked** | `two_invariant_below_gamma_five` (via `two_transfer_of_eqBandAtlas_at`) |
| 10 | Full two-point RECOVER reduces exactly to `∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n`. | **Lean-checked** | `two_recover_iff_from_six` |
| 11 | Whether `EqBandAtlas z n ⊆ EqBandAtlas z' n` holds for all `n ≥ 6` (equivalently, whether two-point RECOVER holds unconditionally for all finite `W`). | **Conjecture / Open** | Exact remaining obstruction for Row 24 |

---

## 3. Key Proof Ideas

### 3.1 Why No-Edge Patterns Are Invariant (`two_no_edge_iff_ordered`)
When `x₀ < x₁` and no `w ∈ W` maps `x₀` to `x₁` (and `x₁ → x₀` is impossible by monotonicity `x₁ ≤ g(x₁)`), the only data visible to `W` are the fixed-point predicates `eval w x₀ = x₀ ↔ x₀ < γ (index w)` and `eval w x₁ = x₁ ↔ x₁ < γ (index w)`, which depend only on the band indices `m₀ ≤ m₁` where `x_i ∈ [bandBase m_i, γ m_i)`. Because every critical point `γ m` is a limit ordinal (`Strong.prelimit`), iterating `Ordinal.succ` from `bandBase m₁` produces an injective `ℕ`-sequence `bandStep z m₁ (k + 1)` staying strictly inside band `m₁`, which can always avoid the finite image `{eval w x₀ | w ∈ W}` to realize the non-edge constraint.

### 3.2 Why `Fin 2` Strictly Separates from `ObservesNamed` (`two_not_named_witness`)
Take `W3 = {num 1, num 2, num 4}` (i.e. `z`, `z · z`, `num 4` with critical points `γ 0 = κ₀`, `γ 1 = κ₁`, `γ 2 = κ₂`) and `P3` asserting:
- `x₀ < x₁`,
- `z(x₀) = x₁` (transfer edge),
- `(z · z)(x₀) ≠ x₀` and `(z · z)(x₀) ≠ x₁`,
- `(num 4)(x₀) = x₀` and `(num 4)(x₁) ≠ x₁`.

On critical names `x₀ = γ (n 0)`, `(z · z)(x₀) ≠ x₀` forces `1 ≤ n 0` while `(num 4)(x₀) = x₀` forces `n 0 < 2`, hence `n 0 = 1` (`x₀ = κ₁`). Then `z(κ₁) = κ₂` forces `x₁ = κ₂`, but `(z · z)(κ₁) = z(z(κ₀)) = κ₂ = x₁` by left self-distributivity (`act_app`), contradicting `(z · z)(x₀) ≠ x₁`.

On arbitrary points, `GeminiRecoverUnrelatedMovers.exists_gap_below_mu z` supplies `x₀ ∈ (κ₁, μ) \ range(z)`. Taking `x₁ = z(x₀)` gives `κ₂ = z(κ₁) < x₁` (so `num 4` moves `x₁` and fixes `x₀`), and `self_app_lt_iff_not_mem_range` gives `(z · z)(x₀) < z(x₀) = x₁`, witnessing `P3`.

### 3.3 Exact `EqBandAtlas` Reduction and Stage-5 Transfer
For any genuine edge witness `x < output z n a₀ x < γ z n`, define
$$\mathrm{eqBandSig}(z, n, a_0, x) = \bigl(a_0,\; (x < \gamma_k)_{k \le n},\; (\mathrm{output}_n(a_0, x) < \gamma_k)_{k \le n},\; (\mathrm{output}_n(a, x) = \mathrm{output}_n(a_0, x))_{a < 2^n}\bigr).$$
- **Necessity (`eqBandAtlas_of_two_recover`)**: encode `a₀`, the band profiles up to `n`, and the equality fiber using the finite code set `{pureCode a | a < 2^n} ∪ {topCodeBare k | k ≤ n}`.
- **Sufficiency (`two_transfer_of_eqBandAtlas_at`, `two_recover_of_eqBandAtlas`)**: given any witness `x₀ < x₁` with edge `w₀ ∈ W` (`eval w₀ x₀ = x₁`), pick `n = max k₁ (sup_{w ∈ W} index w)` with `x₁ < γ n`. By `DotRecoverFullOrbitAtlas.match_core`, every `w ∈ W` with `eval w x₀ = x₁` agrees at `x₀` with `output z n (letterOf n (some w)) x₀`, so transferring `eqBandSig z n a₀ x₀` to `z'` reproduces all fixed-point relations (via the two band profiles) and all `0 → 1` edges (via the equality fiber).
- **Bridge from `Atlas` (`eqBandAtlas_subset_of_atlas`)**: if `sig z n x = sig z' n y` in `DotRecoverFullOrbitAtlas`, then:
  - `x < γ k ↔ output z n (letterOf n (some (topCodeBare k))) x = output z n (letterOf n none) x`,
  - `output z n a₀ x < γ k ↔ output z n (letterOf n (some (Code.comp (topCodeBare k) (pureCode a₀)))) x = output z n a₀ x`,
  both of which are preserved by `sigBelow` and `sigCompare`. Applying `GeminiRecoverAtlasBridge.atlas_eq_through_five` yields `eqBandAtlas_eq_through_five`, `two_invariant_below_gamma_five`, and `two_recover_iff_from_six`.

---

## 4. Verification and Exact `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverTwoPoints.lean
```
Exit status: **0** (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

Exact `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_invariant_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_no_edge_iff_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_invariant_of_no_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_invariant_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_not_named_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.eqBandAtlas_of_two_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_transfer_of_eqBandAtlas_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_recover_of_eqBandAtlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_recover_iff_eqBandAtlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.eqBandAtlas_subset_of_atlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.eqBandAtlas_eq_through_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_invariant_below_gamma_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoPoints.two_recover_iff_from_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

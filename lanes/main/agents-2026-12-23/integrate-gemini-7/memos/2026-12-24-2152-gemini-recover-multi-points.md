# RECOVER for Unrelated Movers on Three or More Points (`Fin k` / Arbitrary `I`)

- **Date:** 2026-12-24
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2152-gemini-recover-multi-points.md`
- **Target:** Row 12 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`; open row *"three or more points, for movers not related in this way"* in `OPEN-TARGETS.md` §7; disjoint from `1515-gemini-recover-stage-six.md` which targets `Fin 2` at stage `n = 6`).
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMultiPoints.lean` (module `LogicUnity.CrossRepo.GeminiRecoverMultiPoints`, 1502 lines, compiles cleanly against the repo as-is with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`).

---

## Plain-Language Scope & Honesty Statement

This deliverable **does not close Row 12 in full**. Full `RECOVER` for all finite `I` between arbitrary strong movers `z, z'` at limit ranks `o, o'` reduces (`GeminiRecoverAtlasBridge.recover_iff_from_six`) to `∀ n, 6 ≤ n → Atlas z n ⊆ Atlas z' n`, which remains open from stage `n = 6` onward.

What this deliverable **does settle unconditionally** (all **Lean-checked**, across arbitrary strong movers `z : Self ho` and `z' : Self ho'` at arbitrary limit ranks `o, o'`) are the multi-point (`∀ [Finite I]`, and in Section 3 even arbitrary `I : Type w`) regimes that extend `GeminiRecoverTwoPoints.lean` from `Fin 2` to three or more points:

1. **All no-edge multi-point patterns** (`∀ [Finite I]`, arbitrary finite `W : Set Code`, arbitrary code depth).
2. **All singleton-code multi-point patterns** (`∀ [Finite I]`, arbitrary single code `W = {w}`, arbitrary depth — without even needing `Leveled`).
3. **All single-orbit multi-point patterns witnessed below `γ 5`** (`∀ I : Type w`, arbitrary `W : Set Code`, **no code-index bound required** — covering all chains, stars/forks, out-trees, and single-source DAGs).
4. **Cardinality monotonicity (`Fin m` ⇒ `Fin k` for `1 ≤ k ≤ m`) and the exact `Fin 3` pairwise-comparison atlas `PairCmpAtlas z n`**, which is strictly stronger than `Fin 2`'s `EqBandAtlas z n` (it captures strict order comparisons `output z n a₀ x < output z n a₁ x` between two distinct letter outputs), is forced by `Fin 3` recovery at every stage `n`, and agrees unconditionally across all strong movers through `n ≤ 5`.

---

## Summary of Results (All Graded)

### 1. Strict Weak Order Quotient & No-Edge Multi-Point Invariance — **Lean-checked**

- `IsStrictWeakOrder`: irreflexive, asymmetric, transitive, with incomparability a congruence for `R`.
- `swoRank`: rank of `i : I` in a finite strict weak order (`|{j | R j i}|`), with `swoRank_lt_iff` and `swoRank_eq_iff`.
- `fin_no_edge_iff`: For any `[Fintype I]`, `H : Leveled`, strong mover `z : Self ho`, finite `W : Set Code`, and `P : Pattern I` with no cross-point move edges (`∀ w ∈ W, ∀ i j, P.lt i j ∨ P.lt j i → ¬ P.move w i j`), `Observes Cmp z W P` is equivalent to a completely mover-independent combinatorial condition:
  - `IsStrictWeakOrder P.lt`;
  - `P.move w` is congruent with `P.lt`-incomparability;
  - There exists a band assignment `m : I → ℕ` respecting `P.lt` (monotone and invariant on incomparability classes) such that `m i < index H w ↔ P.move w i i` for all `w ∈ W, i : I`.
  - Constructive witness (`buildNoEdgeAux`): builds points sequentially inside each band via `bandStep z (m t) (K + r₀)`, avoiding the finite set of images of all earlier points under `W`.
- `fin_invariant_of_no_edge`: For any `[Finite I]`, finite `W`, and no-edge `P : Pattern I`,
  `Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P`.

### 2. Unconditional Multi-Point Invariance for Every Singleton Code `W = {w}` — **Lean-checked**

For `Fin 2`, `two_invariant_singleton` only needed three cases (both fixed, one fixed / one moved, both moved). On `Fin k` (`k ≥ 3`), a single mover `g = eval z w` can simultaneously have an arbitrary prefix of fixed points and an arbitrary finite order-preserving strictly-increasing partial injection `E` on moved points (chains interleaving with non-edges and multiple orbits).

- `critGrid g r k`: embeds `ℕ × ℕ` into `[crit g, o)` via `(Alg.act g)^[r] (critGridBaseAux g k)` where `critGridBaseAux g k` is a strictly increasing sequence in `[crit g, act g (crit g))` built from `Strong.prelimit` (strictly below `act g (crit g)` since `act g (crit g)` is a limit ordinal by `act_crit_prelimit`).
  - `critGrid_act`: `(Alg).act g (critGrid g r k) = critGrid g (r + 1) k`.
  - `critGrid_lt_iff`: `critGrid g r₁ k₁ < critGrid g r₂ k₂ ↔ r₁ < r₂ ∨ (r₁ = r₂ ∧ k₁ < k₂)`.
- `embed_moved_chain`: Every finite order-preserving strictly-increasing partial injection `E : Fin m → Fin m → Prop` embeds into `(ℕ × ℕ, <ₗₑₓ)` with `(r i + 1 = r j ∧ k i = k j) ↔ E i j`. Proved by induction on `t ≤ m` over `(ℕ × ℚ, <ₗₑₓ)` (using density of `ℚ` to place non-target points strictly between the maximum lower bound and minimum future-target upper bound while avoiding all finitely many shifted predecessors), then compressing the finite set of rational coordinates into `ℕ`.
- `fin_singleton_iff`: Exact mover-independent characterization `Observes Cmp z {w} P ↔ SingleCodeValid w P` for any `[Fintype I]` and any `w : Code` (places fixed classes at `0, 1, …, s - 1 < ω < crit g` via `Strong.above_omega`, and moved classes into `critGrid g`). **Does not require `Leveled`.**
- `fin_invariant_singleton`: For any `[Finite I]`, any `w : Code`, and any `P : Pattern I`,
  `Observes (universeComp ho) z {w} P ↔ Observes (universeComp ho') z' {w} P`.

### 3. Single-Orbit Multi-Point Transfer Below `γ 5` — **Lean-checked**

- `singleOrbit_transfer_of_atlas`: For **any** index type `I : Type w` (finite or infinite), **any** code set `W : Set Code` (no finiteness or index bound needed), and any `P : Pattern I`, if `Atlas z n ⊆ Atlas z' n`, `Shows Cmp z W P x`, `∀ i, x i < γ z n`, and all `x i` lie in the forward `actualCore z`-orbit of a single base point `x₀` (`∃ x₀, ∀ i, ∃ c : Option Code, (actualCore z).act c x₀ = x i`), then `Observes Cmp' z' W P`.
  - Key observation: `match_core` matches `(actualCore z).act (compOpt w (c i)) x₀` with `output z n (letterOf n (compOpt w (c i))) x₀` whenever the output is `< γ z n`, so no `index H w ≤ n` assumption is needed at all (strictly cleaner than the `hidx` hypothesis in `two_invariant_below_gamma_five`).
- `singleOrbit_invariant_below_gamma_five`: Specializes to `n = 5` via `GeminiRecoverAtlasBridge.atlas_eq_through_five`, giving unconditional transfer of every single-orbit multi-point pattern witnessed below `γ 5` across all strong movers `z, z'` at any limit ranks `o, o'`.

### 4. Cardinality Monotonicity & Three-Point Pairwise-Comparison Atlas — **Lean-checked**

- `fin_recover_mono` and `two_recover_of_three_recover`: `Fin m` pattern transfer implies `Fin k` pattern transfer for every `1 ≤ k ≤ m`; in particular, `Fin 3` recovery implies `Fin 2` recovery.
- `PairCmpSig n`, `pairCmpSig z n a₀ a₁ x`, `PairCmpAtlas z n`: For every pair of letters `(a₀, a₁ : Letters n)` and base point `x` with `x < output z n a₀ x < output z n a₁ x < γ z n`, records `(a₀, a₁)`, the band profiles up to `γ z n` of `x`, `output z n a₀ x`, and `output z n a₁ x`, and the full equality fibers of `output z n a₀ x` and `output z n a₁ x` across `Letters n`.
- `pairCmpAtlas_of_three_recover`: `Fin 3` recovery from `z` to `z'` forces `PairCmpAtlas z n ⊆ PairCmpAtlas z' n` at every stage `n`.
- `pairCmpAtlas_subset_of_atlas`: `Atlas z n ⊆ Atlas z' n` implies `PairCmpAtlas z n ⊆ PairCmpAtlas z' n` (proved directly via `singleOrbit_transfer_of_atlas`).
- `pairCmpAtlas_eq_through_five`: Unconditional equality `PairCmpAtlas z n = PairCmpAtlas z' n` for all `n ≤ 5` across all strong movers `z, z'` at any limit ranks `o, o'`.

---

## What Remains Open for Full Row 12 (`RECOVER`)

- **Stage `n ≥ 6` `Atlas` equality** (`∀ n, 6 ≤ n → Atlas z n ⊆ Atlas z' n`, which by `GeminiRecoverAtlasBridge.recover_iff_from_six` is equivalent to full `RECOVER` for all finite `I`). Note: stage `n = 6` for `Fin 2` (`EqBandAtlas z 6`) is currently claimed separately by `2026-12-24-1515-gemini-recover-stage-six.md`.
- **Multi-orbit multi-code patterns below `γ 5`** (e.g., `Fin 3` with `|W| ≥ 2` where two points lie in incomparable `actualCore z`-orbits while still interacting via cross-point move edges, such as a converging V-shape `x₀ → x₂ ← x₁` with `x₀` and `x₁` not in a common forward orbit).

---

## Verification & `#print axioms` Output

Compiled via:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMultiPoints.lean
```
Exit code: `0` (zero errors, zero warnings).

Exact `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.fin_no_edge_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.fin_invariant_of_no_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.embed_moved_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.fin_singleton_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.fin_invariant_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.singleOrbit_transfer_of_atlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.singleOrbit_invariant_below_gamma_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.fin_recover_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.two_recover_of_three_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.pairCmpAtlas_of_three_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.pairCmpAtlas_subset_of_atlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMultiPoints.pairCmpAtlas_eq_through_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

# Row 35 (`pattern-order`, §8): All-Order `CofChain` Elimination and Uniform Refutation of `C_N` for Every `N ≥ 3`

**Module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiPatOrdRefuteAllCN.lean` (`LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN`)  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1135-gemini-patord-refute-all-cn.md`  
**Status**: `DONE` (`lean -j2` exit `0`, zero warnings, zero `sorry`, zero `native_decide`, does not import `RoadFiniteProofOrder`).

## Exact Lean Statements of Main Theorems

All theorems live in `LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN` with `O := Ordinal.{0}`, `Rows` / `presents` / `pattern` / `HasCoverTop` / `canonicalValue` from `OriginalProblems.Patterns` and `Proofs.N27` / `Proofs.N61` [Lean]:

```lean
theorem row_respect_pred {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hAk1 : A (k + 1)) (hAk : 1 ≤ k → A k)
    {x y z : O} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : R (k + 1) x z) (hyzk : R k y z) :
    R (k + 1) x y

theorem cofChain_of_tower {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) :
    ∀ (r : ℕ) (_ : ∀ j, 1 ≤ j → j ≤ r + 1 → A j)
      (t : Fin (r / 2 + 2) → O) (_ : StrictMono t) (_ : 0 < t ⟨0, by omega⟩)
      (_ : ∀ (s : ℕ) (hs : s < r / 2 + 1),
        R (r + 1 - 2 * s) (t ⟨s, by omega⟩) (t ⟨s + 1, by omega⟩)),
      CofChain R r (t ⟨1, by omega⟩) (t ⟨0, by omega⟩)

theorem limit_source_reflection_tower {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r m : ℕ} (hm : r + 3 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ : O} (hbnd : bnd < a₀)
    (t : Fin (r / 2 + 2) → O) (ht_sm : StrictMono t) (ha0t : a₀ < t ⟨0, by omega⟩)
    (hRm : R m a₀ (t ⟨0, by omega⟩))
    (htower : ∀ (s : ℕ) (hs : s < r / 2 + 1),
      R (r + 1 - 2 * s) (t ⟨s, by omega⟩) (t ⟨s + 1, by omega⟩)) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R (r + 2) p₀ a₀ ∧
      (∀ d, R (r + 2) a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ R r δ d)

theorem hasCoverTop_QN_iff_BN {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) (γ : O) :
    HasCoverTop R m (patternQ N m) γ ↔ HasCoverTop R m (patternB N m) γ

theorem canonicalValue_QN_eq_BN {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) :
    canonicalValue m (patternQ N m) = canonicalValue m (patternB N m)

theorem QN_covers_BN {N : ℕ} (hN : 3 ≤ N) : Pat.Covered (BPat N hN) (QPat N hN)

theorem QN_not_strict_BN {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (hS : Pat.Stage (QPat N hN) S) :
    ¬ Pat.StrictCovered (BPat N hN) S

theorem BN_not_covers_QN {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (hS : Pat.Stage (BPat N hN) S) :
    ¬ Pat.Covered (QPat N hN) S
```

## Scope Verdict

This settles the claimed narrow question in full: a finite descending reflection tower automatically discharges `CofChain R r` for every `r ≥ 0`, giving an explicit uniform finite pattern pair `(Q_N, B_N)` for every `N ≥ 3` with `e(Q_N) = e(B_N)` (in fact identical cover tops in every pure or additive presentation `presents A b R` at every `m ≥ N`) that refutes completeness `C_N` for `(D, W, R, T⁺)` uniformly for all `N ≥ 3` [Lean].

## What Is Still Open

- **Complete sound calculus for order-`N` (`N ≥ 3`) pattern equality / decidability of `e(P) ≤ e(Q)`**: `(D, W, R, T⁺)` is incomplete at every `N ≥ 3`, and even adding a single `limit_source_reflection_tower` rule is not yet known to be complete for order-`N` pattern order `e(P) ≤ e(Q)` [conj].
- **Linking `Pat.Stage` to an upstream repo-level proof-system type**: `Pat` and `Pat.Stage` (rules `R` and `T⁺` with exact `stepRel` closure, plus `Covered`/`StrictCovered` for `D`/`W`) are self-contained definitions inside `GeminiPatOrdRefuteAllCN.lean` matching `NOTE.md` §3–§8 [source][Lean]; any future repo-side formalization of `(D, W, R, T⁺)` can transport `QN_not_strict_BN` and `BN_not_covers_QN` across a straightforward equivalence.

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.row_respect_pred' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.cofChain_of_tower' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.limit_source_reflection_tower' depends on axioms: [propext,
 choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.hasCoverTop_QN_iff_BN' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.canonicalValue_QN_eq_BN' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.QN_covers_BN' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.QN_not_strict_BN' depends on axioms: [propext, choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.BN_not_covers_QN' depends on axioms: [propext, choice, Quot.sound]
```

## Key Mechanism & Construction

1. **All-order `CofChain` elimination (`cofChain_of_tower`)**: By strong induction on `r` with step 2 (`r = 0`, `r = 1`, `r + 2`), given `t_0 < t_1 < … < t_{⌊r/2⌋+1}` with `R (r + 1 - 2s) t_s t_{s+1}`, the inductive hypothesis gives `CofChain R r t_2 t_1`, whence `limit_source_reflection_general` (with `m := r + 3`) reflects `R (r + 3) t_0 t_1` to a cofinal family of `δ' < t_1` satisfying `R (r + 2) t_0 δ'` and `CofChain R r t_1 δ'`, which is `CofChain R (r + 2) t_1 t_0` [Lean].
2. **Uniform finite pair `(Q_N, B_N)` (`N ≥ 3`)**: Set `t = ⌊(N - 3)/2⌋`.
   - `B_N` has `t + 3` points: a core `(0,1) = m`, `(0,2) = N - 1`, `(1,2) = N - 2`, followed by a descending tail `j ≥ 3` with `valB i j = N - 2 - 2*(j - 2)` [Lean].
   - `Q_N` has `t + 5` points: core edges `(0,3) = (1,2) = m`, `(0,1) = (0,2) = (0,4) = (1,4) = N - 1`, `(3,4) = N - 3`, `(1,3) = (2,3) = (2,4) = N - 2`, followed by the identical tail `j ≥ 5` with `valQ i j = N - 2 - 2*(j - 4)` [Lean].
   - For `N = 3, 4` (`t = 0`), `(Q_N, B_N)` has `(5, 3)` points (recovering the `N = 3` and `N = 4` pairs); for `N = 5, 6` (`t = 1`), `(6, 4)` points, etc. [Lean].
   - **Semantically**, `patternB N m` embeds into `patternQ N m` via `{1, 2, 4, 5, …}`, while `limit_source_reflection_tower` at `r = N - 3` lifts any covering of `B_N` with top `γ` to a covering of `Q_N` with the same top `γ`, proving `hasCoverTop_QN_iff_BN` and `canonicalValue_QN_eq_BN` for all `3 ≤ N ≤ m` [Lean].
3. **Uniform syntactic refutation (`QN_not_strict_BN`, `BN_not_covers_QN`)**: Both `R` and `T⁺` steps preserve a uniform all-order invariant `InvQ N S` (forbidding `(N, N-1)` chains, bounding incoming/outgoing edges at every `s`-level `B_N`-tower node, and forbidding `B_N`-tops strictly below `top`) and `InvB N S` (adding uniqueness of the full `B_N`-tower base `a₀` plus a bound `InvA N S a₀` forbidding `N - 1` edges into `a₀`), which block `Pat.StrictCovered (BPat N) S` from `Q_N` and `Pat.Covered (QPat N) S` from `B_N` for every `N ≥ 3` [Lean].

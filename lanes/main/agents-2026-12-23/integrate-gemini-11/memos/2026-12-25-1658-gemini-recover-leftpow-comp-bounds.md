# Row 12 / Row 24 (`RECOVER`): Sharp Left-Power vs. Composition-Power `κ`-Orbit Bounds and Infinite Named-Coincidence Family

**Status: DONE** — compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLeftPowCompBounds.lean` (0 errors, 0 warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements of Main Theorems (with all hypotheses)

In `LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds` (`GeminiRecoverLeftPowCompBounds.lean`), with section variables `{o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}` and local notation `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Cmp' := universeComp ho'`, `lp g m := RealizeQiSource.eval Cmp g (leftPow .gen m)`, `cp g r := RealizeQiSource.eval Cmp g (compPow .gen r)`:

```lean
-- Universal step law and κ-bound dominance criterion
theorem act_lp_kappa_le_step {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g : Self ho) (m k : ℕ) :
    (Alg).act (lp g (m + 1)) (kappa Alg g k) ≤ (Alg).act (lp g m) (kappa Alg g (k + 1))

theorem act_lp_lt_cp_of_kappa_lt {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g : Self ho) (m d r : ℕ) (hdr : d ≤ r)
    (hbound : ∀ k : ℕ, (Alg).act (lp g m) (kappa Alg g k) < kappa Alg g (k + d))
    {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    (Alg).act (lp g m) x < (Alg).act (cp g r) x

-- Sharp Fin 2 invariance thresholds (improving r ≥ m from GeminiRecoverSubThresholdDominance)
theorem two_invariant_leftPow_four_vs_compPow_of_two_le
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (r : ℕ) (hr : 2 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 4, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 4, compPow w r} : Set Code) P

theorem two_invariant_leftPow_five_vs_compPow_of_two_le
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (r : ℕ) (hr : 2 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 5, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 5, compPow w r} : Set Code) P

theorem two_invariant_leftPow_six_vs_compPow_of_three_le
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (r : ℕ) (hr : 3 ≤ r) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 6, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w 6, compPow w r} : Set Code) P

theorem two_invariant_leftPow_vs_compPow_of_sub_four_le
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (m r : ℕ) (hm : 7 ≤ m) (hmr : m - 4 ≤ r)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P

-- Universal infinite named-coincidence family (all r : ℕ) + concrete r ∈ {1, 2} instances
theorem two_invariant_leftPow_twoPow_sub_two_vs_compPow
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    let j := RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1))
    Observes Cmp z ({leftPow w (2 ^ j - 2), compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w (2 ^ j - 2), compPow w r} : Set Code) P

-- Plus concrete instances:
--   two_invariant_leftPow_fourteen_vs_compPow_two (m = 14, r = 2)
--   two_invariant_leftPow_{six,ten,twelve,thirteen}_vs_compPow_one (m ∈ {6, 10, 12, 13}, r = 1)
```

## Verdict
This settles the claimed narrow question completely (`yes`) and settles a substantial infinite portion of the open unequal-shift `{leftPow w m, compPow w r}` (`m ≥ 4, 1 ≤ r < m`) sub-problem of Row 12 / Row 24 (`N:integrate-gemini-10` §2), but does **not** settle all `1 ≤ r < m - 4` pairs or full `RECOVER` across arbitrary `Code` sets (`Fin 2` or `Fin k`). [Lean]

## What Is Still Open
1. **Small sub-threshold pairs `{leftPow w m, compPow w r}`**:
   - `r = 1`: `m ∈ {4, 5, 7, 8, 9, 11, ...}` (at `m = 4, 5`, `g_5(κ_2) ≥ κ_3` and `g_6(κ_1) = g_5(κ_1) < κ_3 = g^2(κ_1)`, while `g_5(κ_0) = κ_1 < κ_2 = g^2(κ_0)` and `g_5(κ_2) ≥ κ_3 = g^2(κ_1)` — the first genuine open sub-threshold crossover tests are `(m, r) = (4, 1)` and `(5, 1)`). [hand]
   - `r = 2`: `m = 6` is the sole remaining `r` for `m = 6`; `m ∈ {7, 8, 9, ...} \ {14}` remain open at `r = 2`. [Lean]
   - General `1 ≤ r < m - 4` when `m ≠ 2^j - 2` (and `m ≥ 7`): sharp `κ`-orbit bounds `g_{m+1}(κ_k) < κ_{k+d(m)}` grow much slower than `m - 4` (conjecturally logarithmic/slowly growing in `m` via Laver-table `v_2` growth). [conj]
2. **Full Row 12 / Row 24 (`RECOVER`)**: arbitrary finite `C : Set Code` with mixed `app`/`comp` structure beyond `{leftPow w m, compPow w r}` and `Fin k` (`k ≥ 3`) remains open (`OPEN-TARGETS.md` §7, `N:integrate-gemini-10` §2). [source]

## Key Proof Mechanisms
- **Universal `κ`-step law (`act_lp_kappa_le_step`)**: From `g_{m+1}(g_m(x)) = g_m(g(x))` and `κ_k ≤ g_m(κ_k)`, monotonicity gives `g_{m+1}(κ_k) ≤ g_m(κ_{k+1})` (strict if `crit g_m ≤ κ_k`). [Lean]
- **Pure-algebra `m = 4` bound (`act_lp_four_kappa_lt`)**: `g_5(κ_k) < κ_{k+2}` uses zero Laver tables, dropping the `m = 4` dominance threshold from `r ≥ 4` to `r ≥ 2`. [Lean]
- **Small-table `A_4`/`A_5` bounds (`PrefixChecker`)**: Certified via `Proofs.III25.PrefixChecker` (`decide +kernel`, zero `native_decide`) that `κ_3 = γ_4 ≤ g_5(κ_2)` (giving `g_6(κ_k) < κ_{k+2}` and `g_7(κ_k) < κ_{k+3}`), `g_7(κ_1) = κ_3`, and `κ_2 < crit g_8 = γ_3` (giving `g_8(κ_k) < κ_{k+3}` and, by induction via the step law, `g_{m+1}(κ_k) < κ_{k+m-4}` for all `m ≥ 7`). [Lean]
- **Exact `residue` law (`residue_leftPow_gen`, `index_leftPow_twoPow_sub_one`)**: `residue n (leftPow .gen m) = m % 2 ^ n + 1`, so `index H (leftPow .gen (2^j - 1)) = j` and `index H (leftPow .gen m) = 0` for even `m`. Setting `j = index (rightIter .gen (r + 1))` forces `g_{2^j - 1}(κ_0) = crit(g_{2^j}) = γ_j = κ_{r+1} = g^{r+1}(κ_0)`, triggering `two_invariant_of_named_coinc_of_codeShift_ne_base` (`GeminiRecoverCompCoinc`) for every `r : ℕ`. [Lean]

## `#print axioms` Output (verbatim)
```
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_kappa_le_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_lt_cp_of_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.index_leftPow_twoPow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_four_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_five_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_six_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_seven_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.act_lp_ge_seven_kappa_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_four_vs_compPow_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_five_vs_compPow_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_six_vs_compPow_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_vs_compPow_of_sub_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_twoPow_sub_two_vs_compPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_fourteen_vs_compPow_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_six_vs_compPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_ten_vs_compPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_twelve_vs_compPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds.two_invariant_leftPow_thirteen_vs_compPow_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# Row 12 / Row 24 (`RECOVER`): Pointwise Application–Composition Dominance and All-`n` `Fin 2` Invariance for `{.app g a, .comp h a}` Families

## Main Lean Statements (All Hypotheses Included) `[Lean]`

Module: `LogicUnity.CrossRepo.GeminiRecoverAppCompDominance` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompDominance.lean`).

```lean
-- 1. Universal pointwise dominance (all limit ranks o, strong movers g a : Self ho)
theorem act_app_lt_act_comp_of_crit_le (g a : Self ho) {x : Set.Iio o}
    (hx : (universeAlgebra ho).crit g ≤ x) :
    (universeAlgebra ho).act ((universeAlgebra ho).app g a) x <
      (universeAlgebra ho).act ((universeComp ho).comp g a) x

-- 2. Master non-coincidence Fin 2 transfer (arbitrary limit ranks o, o', strong movers z, z')
theorem two_invariant_app_of_dom (z : Self ho) (z' : Self ho') {g a w₂ : Code}
    (hshift : codeShift (.app g a) ≠ codeShift w₂)
    (hcrit : (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z g) ≤
             (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z a))
    (hdom : ∀ x : Set.Iio o,
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z (.comp g a)) x ≤
      (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z w₂) x)
    (hdom' : ∀ x' : Set.Iio o',
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' (.comp g a)) x' ≤
      (universeAlgebra ho').act (RealizeQiSource.eval (universeComp ho') z' w₂) x')
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, w₂} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, w₂} : Set Code) P

-- 3. Zero-hypothesis substitution families (for all u, w, c : Code, k : ℕ, P : Pattern (Fin 2))
theorem two_invariant_subst_app_vs_comp_left (z : Self ho) (z' : Self ho')
    (u w c : Code) (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z
      ({.app w (substCode w c), .comp (.comp u w) (substCode w c)} : Set Code) P ↔
    Observes (universeComp ho') z'
      ({.app w (substCode w c), .comp (.comp u w) (substCode w c)} : Set Code) P

-- 4. Complementary shielded coincidence regime (all limit ranks o, o', strong movers z, z')
theorem two_invariant_app_vs_comp_of_shielded (z : Self ho) (z' : Self ho') {g h a : Code}
    (hg : kappa (universeAlgebra ho) (RealizeQiSource.eval (universeComp ho) z a) 1 <
          (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z g))
    (hh : kappa (universeAlgebra ho) (RealizeQiSource.eval (universeComp ho) z a) 1 <
          (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z h))
    (P : Pattern (Fin 2)) :
    Observes (universeComp ho) z ({.app g a, .comp h a} : Set Code) P ↔
    Observes (universeComp ho') z' ({.app g a, .comp h a} : Set Code) P
```

**Scope**: This settles **part** of Row 12 / Row 24 (`RECOVER`)—specifically new stage-independent (`∀ n`) `Fin 2` families of unequal-shift `{.app g a, .comp h a}` pairs in both the dominated regime (`crit g ≤ crit a`) and the shielded regime (`kappa a 1 < min (crit g) (crit h)`), with zero hypotheses for `a = substCode w c` and `g = rightIter a r₁, h = rightIter a r₂` (`r₁, r₂ ≥ 2`)—and does **not** settle full `RECOVER` `[hand]`.

## What Is Still Open `[source]`

- **Intermediate regime for `{.app g a, .comp h a}`**: `crit a < crit g ≤ kappa a 1` (or `crit h ≤ kappa a 1 < crit g`), where neither universal strict dominance nor the `crit a` coincidence applies `[hand]`.
- **General `Fin 2` unequal-shift pairs**: pairs without a pointwise dominance, named grid, or named coincidence witness (`N:integrate-gemini-10` §2) `[source]`.
- **General `Fin 2` equal-shift pairs**: equal-shift pairs with the same critical point and distinct maps without a `PairSep` witness (`N:integrate-gemini-10` §2) `[source]`.
- **Multi-point (`[Finite I]`, `|I| ≥ 3`) invariance** beyond single codes, composition powers, `{w, w · w}` semigroup, tower monoids, and band-separated powers, as well as **stage atlases for `n ≥ 7`** (`N:integrate-gemini-8`, `N:integrate-gemini-10` §2) `[source]`.

## `#print axioms` Output `[Lean]`

Checked via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCompDominance.lean` (exit 0, zero warnings, no `sorry`, no `native_decide`, does not import `RoadFiniteProofOrder`): all 19 printed theorems (`self_le_act`, `act_app_lt_act_comp_of_crit_le`, `act_app_lt_act_comp_on_moved`, `crit_le_crit_substCode`, `two_invariant_app_of_dom`, `two_invariant_app_vs_comp_{left,mid,inner_left,inner_right}_of_crit_le`, `two_invariant_app_vs_compPow_of_crit_le`, `two_invariant_subst_app_vs_comp_{left,mid,inner_left,inner_right}`, `two_invariant_subst_app_vs_compPow`, `two_invariant_app_vs_comp_of_shielded`, `two_invariant_app_vs_comp_rightIter`, `two_invariant_appPrefixList_subst_app_vs_comp_left`, `two_invariant_appPrefixList_app_vs_comp_rightIter`) report:
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Summary of Additional Proved Theorems `[Lean]`

- **Crit-dominated families (`crit g ≤ crit a` in `z`, transferred to `z'` by `crit_le_transfer`)**: `Fin 2` invariance for `{.app g a, .comp (.comp u g) a}`, `{.app g a, .comp (.comp g u) a}`, `{.app g a, .comp g (.comp u a)}`, `{.app g a, .comp g (.comp a u)}`, and `{.app g a, .comp (compPow g k) a}` (`k : ℕ`).
- **Zero-hypothesis substitution families**: by `crit_le_crit_substCode` (`crit (eval w) ≤ crit (eval (substCode w c))` for all `w, c : Code`), all five families above hold unconditionally for `g = w`, `a = substCode w c`, and lift under arbitrary `appPrefixList l` via `recover_appPrefixList_pair_iff`.
- **Shielded coincidence family**: `two_invariant_app_vs_comp_rightIter` gives unconditional `Fin 2` invariance for `{.app (rightIter a r₁) a, .comp (rightIter a r₂) a}` (and its `appPrefixList l` lifts) for all `a : Code` and all `r₁, r₂ ≥ 2`.

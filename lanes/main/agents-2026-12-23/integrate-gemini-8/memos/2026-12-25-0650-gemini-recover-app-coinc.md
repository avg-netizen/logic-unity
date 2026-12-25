# Row 12 (`RECOVER`): Exact All-`n` Two-Point Invariance and Coincident-Edge Criterion for Application Pairs `{w₁, w₁ · w₂}`

**Module**: `LogicUnity.CrossRepo.GeminiRecoverAppCoinc` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCoinc.lean`)
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0650-gemini-recover-app-coinc.md` (`DONE`)

## Exact Main Lean Statements (with all hypotheses)

All theorems below are universally quantified over limit ordinals `o : Ordinal.{u}`, `o' : Ordinal.{v}` with `{ho : IsSuccPrelimit o}`, `{ho' : IsSuccPrelimit o'}`, strong movers `z : Self ho`, `z' : Self ho'`, and arbitrary codes `w₁, w₂, w, u : Code` (no stage bound `n`). Here `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, `compPow w 0 = w`, `compPow w (k + 1) = .comp w (compPow w k)`, `rightSelfIter w 0 = w`, and `rightSelfIter w (r + 1) = .app w (rightSelfIter w r)`. [Lean]

```lean
theorem crit_app_ne_self (a b : Self ho) :
    (Alg).crit ((Alg).app a b) ≠ (Alg).crit a

theorem act_app_eq_act_iff_exists (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act a x ↔
      ∃ y : Set.Iio o, (Alg).act a y = x ∧ (Alg).act b y = x

theorem coincident_app_moved_iff (a b : Self ho) :
    (∃ x : Set.Iio o, (Alg).crit a ≤ x ∧
        (Alg).act ((Alg).app a b) x = (Alg).act a x) ↔
      (∃ y : Set.Iio o, (Alg).crit a ≤ y ∧
        (Alg).act a y = (Alg).act b y)

theorem two_invariant_pair_app_iff_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, .app w₁ w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ w₂} : Set Code) P) ↔
    ((∃ y : Set.Iio o, (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ y ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) y =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) y) ↔
     (∃ y' : Set.Iio o', (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤ y' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) y' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) y'))

theorem two_invariant_compPow_app_compPow (z : Self ho) (z' : Self ho')
    (w : Code) (m k : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({compPow w m, .app (compPow w m) (compPow w k)} : Set Code) P ↔
      Observes Cmp' z' ({compPow w m, .app (compPow w m) (compPow w k)} : Set Code) P

theorem two_invariant_rightSelfIter (z : Self ho) (z' : Self ho')
    (w : Code) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, rightSelfIter w r} : Set Code) P ↔
      Observes Cmp' z' ({w, rightSelfIter w r} : Set Code) P

theorem two_invariant_pair_app_comp_right (z : Self ho) (z' : Self ho')
    (w₁ u : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp w₁ u)} : Set Code) P

theorem two_invariant_pair_app_comp_left (z : Self ho) (z' : Self ho')
    (w₁ u : Code)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
      (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .app w₁ (.comp u w₁)} : Set Code) P ↔
      Observes Cmp' z' ({w₁, .app w₁ (.comp u w₁)} : Set Code) P
```

## Scope Verdict
This settles the claimed narrow question in full, and settles **part of** Row 12 / Row 24 (`RECOVER`): it gives an exact all-`n` `Fin 2` invariance criterion (including coincident transfer edges) for every application pair `{w₁, .app w₁ w₂}` and proves unconditional all-`n` `Fin 2` invariance (including coincident transfer edges) for the four infinite two-code families above, rather than full two-point or multi-point `RECOVER` for arbitrary code sets. [Lean]

## What Is Still Open
1. **Unconditional coincidence invariance for arbitrary `{w₁, w₂}`**: whether `∃ y ≥ crit(eval z w₁), eval z w₁ y = eval z w₂ y` is mover- and rank-independent for completely general codes `w₁, w₂ : Code` beyond the families above (this is the exact remaining obstruction for `Fin 2` invariance on `{w₁, .app w₁ w₂}`). [Lean]
2. **Coincident transfer edges on general pairs `{w₁, w₂}` not of application form** (including pairs with `crit(eval z w₁) = crit(eval z w₂)`), **`|W| ≥ 3`**, and **general `Fin k` (`k ≥ 3`)** beyond stage `n = 6` (`Atlas z n = Atlas z' n` for `n ≥ 7`). [source]

## Proof Mechanism (General Laws, Zero Stage Bounds)
1. **Exact coincidence pullback (`act_app_eq_act_iff_exists`, `coincident_app_moved_iff`)** [Lean]: From `GeminiRecoverUnrelatedMovers.act_app_eq_self_iff` (`(a · b)(x) = a(x) ↔ a(b^*(x)) = x ∧ b(b^*(x)) = x`), `(a · b)(x) = a(x)` holds iff `x` is a common image `a(y) = x = b(y)`; restricting to moved points `x ≥ crit a` pulls back strictly to `y ≥ crit a` because `y < crit a` would force `x = a(y) = y < crit a`.
2. **Automatic critical separation (`crit_app_ne_self`)** [Lean]: `crit(a · b) = a(crit b)` is strictly below `crit a` when `crit b < crit a` and strictly above `crit a` when `crit a ≤ crit b`, so `crit(a · b) ≠ crit a` holds unconditionally for all `a, b : Self ho`.
3. **Full `Fin 2` classification (`two_invariant_pair_app_iff_coinc`)** [Lean]: Non-coincident single edges are mover-independent because `crit(a · b) ≠ crit a` supplies `exists_ge_max_crit_act_ne` and `exists_kappa_lt_crit_le_act`; no-edge and equal-point patterns are handled by `two_invariant_of_no_edge` and `two_invariant_of_eq`; and the unique coincident transfer pattern `P_coinc` reduces directly via `coincident_app_moved_iff` to `∃ y ≥ crit(eval w₁), eval w₁ y = eval w₂ y`.
4. **Four unconditional all-`n` families** [Lean]: `two_invariant_compPow_app_compPow` (strict monotonicity of `n ↦ g^[n] y` for `y ≥ crit g` rules out coincidence when `m ≠ k`, while `y = crit(w^m)` witnesses it when `m = k`); `two_invariant_rightSelfIter` (`rightSelfIter_act_kappa` inductively shows `rightSelfIter w s` agrees with `w` at `kappa w s ≥ crit w`); `two_invariant_pair_app_comp_right` and `two_invariant_pair_app_comp_left` (strict movement `u(y) > y` or `u(w₁(y)) > w₁(y)` rules out coincidence unconditionally for all movers once the mover-independent critical bound holds).

## Verbatim `#print axioms` Output
Verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverAppCoinc.lean` (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder`): [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.crit_app_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.act_app_eq_act_iff_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.coincident_app_moved_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_iff_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_compPow_app_compPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_rightSelfIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverAppCoinc.two_invariant_pair_app_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

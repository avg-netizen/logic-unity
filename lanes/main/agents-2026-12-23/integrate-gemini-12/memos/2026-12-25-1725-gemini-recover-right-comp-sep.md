# Row 12 / Row 24 (`RECOVER`): Right-Composition `PairSep` Pullback, Commutator Collapse vs. Separation, and All-`n` `Fin 2` Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverRightCompSep` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverRightCompSep.lean`) — compiled cleanly (`EXIT=0`, 0 errors, 0 warnings) with `/srv/vault/projects/gemini-mcp/bin/lean -j2` `[Lean]`.

## 1. Exact Lean Statements of Main Theorems `[Lean]`

Ambient section variables: `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Cmp' := universeComp ho'`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)`.

```lean
-- Main Theorem 1: Right-composition non-cancellation & exact braid-commutator collapse witness
theorem comp_right_not_cancel (b : Self ho) :
    (Alg).app b b ≠ b ∧ (Cmp).comp ((Alg).app b b) b = (Cmp).comp b b

theorem comp_right_comm_app_compPow_collapse (u : Self ho) (k : ℕ) :
    let v := (Alg).app u (compPowMover u k)
    (Alg).crit u < (Alg).crit v ∧
    (Cmp).comp u v ≠ (Cmp).comp v u ∧
    (Cmp).comp ((Cmp).comp u v) u = (Cmp).comp ((Cmp).comp v u) u

-- Main Theorem 2: Equal-shift right-composition Fin 2 invariance via κ(b)-orbit + arbitrary outer prefixes
theorem two_invariant_prefix_comp_right_of_codeShift_eq_of_exists_kappa_ne
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) {w₁ w₂ : Code} (b : Code)
    (hshift : codeShift w₁ = codeShift w₂)
    (hne : ∃ r : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z w₁) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (kappa Alg (RealizeQiSource.eval Cmp z b) (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp w₁ b)),
                     appPrefixList l_app (compPrefixList l_comp (.comp w₂ b))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp w₁ b)),
                       appPrefixList l_app (compPrefixList l_comp (.comp w₂ b))} : Set Code) P

-- Main Theorem 3: Right-context commutators {(u ∘ v) ∘ d, (v ∘ u) ∘ d} under κ(d)-jump
theorem two_invariant_comp_right_comm_of_kappa_jump
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v d : Code) (r : ℕ)
    (hlt : kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hge : (Alg).crit (RealizeQiSource.eval Cmp z v) ≤
      (Alg).act (RealizeQiSource.eval Cmp z u)
        (kappa Alg (RealizeQiSource.eval Cmp z d) (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) d)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) d))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) d)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) d))} : Set Code) P

-- Main Theorem 4: Self-right-context commutators {(u ∘ v) ∘ u, (v ∘ u) ∘ u} for u(crit u) < crit v
theorem two_invariant_comp_right_comm_self_of_act_crit_lt
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z u)
      ((Alg).crit (RealizeQiSource.eval Cmp z u)) <
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u v) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp v u) u))} : Set Code) P

-- Main Theorem 5: Braid-image self-right-context commutators (zero-hypothesis collapse & separation families)
theorem two_invariant_comp_right_comm_app_self_of_crit_ne
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u w : Code)
    (hne : (Alg).crit (RealizeQiSource.eval Cmp z u) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u w)) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u w) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u w)) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u w) u) u))} : Set Code) P

theorem two_invariant_comp_right_comm_app_self_compPow
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u : Code) (k : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (compPowCode u k))) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (compPowCode u k)) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (compPowCode u k))) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (compPowCode u k)) u) u))} : Set Code) P

theorem two_invariant_comp_right_comm_app_self_rightApp
    (z : Self ho) (z' : Self ho') (l_app l_comp : List Code) (u v : Code) (r : ℕ)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (rightAppCode u v (r + 1)))) u)),
                     appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (rightAppCode u v (r + 1))) u) u))} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l_app (compPrefixList l_comp (.comp (.comp u (.app u (rightAppCode u v (r + 1)))) u)),
                       appPrefixList l_app (compPrefixList l_comp (.comp (.comp (.app u (rightAppCode u v (r + 1))) u) u))} : Set Code) P
```

Additional companion theorems proved in the same file: `two_invariant_comp_right_of_codeShift_eq_of_exists_lt_crit_ne`, `two_invariant_comp_right_of_codeShift_eq_of_kappa_in_band`, `two_invariant_comp_right_of_codeShift_eq_of_min_crit_lt`, `comp_right_comm_app_self_lhs`, `comp_right_comm_app_self_rhs`, and the underlying `exists_gamma_ne_*` / `comp_comm_lt_at_kappa` separation lemmas `[Lean]`.

## 2. Scope Verdict

This settles **the claimed narrow question** (the right-composition `PairSep` pullback, the sharp collapse-vs-separation dichotomy for right-context commutators `{(u ∘ v) ∘ d, (v ∘ u) ∘ d}`, and unconditional all-`n` `Fin 2` invariance for the resulting equal-shift families), which is **part of Row 12 / Row 24 (`RECOVER`)** and does **not** settle full `RECOVER` `[Lean]`.

## 3. Why It Works & What Is Still Open

- **Key mechanism**: Since `γ z` is cofinal and `b` maps `kappa b r` to `kappa b (r + 1)`, any `r` where `w₁` and `w₂` disagree at `kappa b (r + 1)` lifts via `exists_gamma_eq_kappa` (`γ z k = kappa b r` via `rightIter`) to `γ`-orbit disagreement of `w₁ ∘ b` and `w₂ ∘ b`, feeding directly into `two_invariant_of_codeShift_eq` `[Lean]`. For right-context commutators `{(u ∘ v) ∘ u, (v ∘ u) ∘ u}`, right-composition is **not** right-cancellative (`(b · b) ∘ b = b ∘ b` despite `b · b ≠ b`) `[Lean]`, and when `v = u · u^{k+1}` we get `crit u < crit v` and `u ∘ v ≠ v ∘ u` yet `(u ∘ v) ∘ u = u ∘ (u ∘ u^{k+1}) = u ∘ (u^{k+1} ∘ u) = (v ∘ u) ∘ u` (exact collapse) `[Lean]`; conversely, `u(crit u) < crit v` forces a strict `κ(u)`-jump `κ_{r+1}(u) < crit v ≤ κ_{r+2}(u)` giving strict separation, and for `v = u · w` the braid laws reduce `{(u ∘ (u · w)) ∘ u, ((u · w) ∘ u) ∘ u}` to `{u ∘ (u ∘ w), u ∘ (w ∘ u)}`, which separates whenever `crit u ≠ crit w` `[Lean]`.
- **Still open** `[hand]` / `[source]`:
  1. Right-context commutators `{(u ∘ v) ∘ d, (v ∘ u) ∘ d}` in the narrow remaining regime `crit u < crit v ≤ u(crit u)` with `d = u` and `v` not of the form `u · w` (where `crit v` lies in the first jump `(crit u, u(crit u)]`, or more generally `d` has no `κ_{r+1}(d)` jumping across `crit v` under `u`) `[hand]`.
  2. Equal-shift non-commuting pairs `{w₁, w₂}` of general `Code` shape where `w₁ ≠ w₂` is not witnessed on the `γ`-orbit by any of the four single-constructor rules (`a · _`, `a ∘ _`, `_ · b`, `_ ∘ b`) `[hand]`.
  3. Full `Fin 2` invariance for unequal-shift pairs and full `RECOVER` (`Fin m` for `m ≥ 3`, or `Fin 2` for all `S ⊆ Code`) (`OPEN-TARGETS.md` §7, `ROW-12-RECOVER.md`) `[source]`.

## 4. Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_not_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_comm_app_self_lhs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_comm_app_self_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_comm_app_compPow_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_comm_lt_at_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_comm_lt_of_kappa_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.comp_right_comm_self_lt_of_act_crit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_of_exists_kappa_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_of_exists_lt_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_of_kappa_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.crit_comp_right_ne_of_min_crit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_compPrefixList' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_comm_of_kappa_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_comm_self_of_act_crit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.exists_gamma_ne_comp_right_comm_app_self_of_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_of_codeShift_eq_of_exists_kappa_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_prefix_comp_right_of_codeShift_eq_of_exists_kappa_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_of_codeShift_eq_of_exists_lt_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_of_codeShift_eq_of_kappa_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_of_codeShift_eq_of_min_crit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_comm_of_kappa_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_comm_self_of_act_crit_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_comm_app_self_of_crit_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_comm_app_self_compPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverRightCompSep.two_invariant_comp_right_comm_app_self_rightApp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

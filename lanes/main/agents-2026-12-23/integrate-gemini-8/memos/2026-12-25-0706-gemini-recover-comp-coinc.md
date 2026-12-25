# Row 12 (`RECOVER`) — Exact All-`n` General Two-Code `Fin 2` Coincidence Criterion & Unconditional Composition-Pair Invariance

**Lean module**: `LogicUnity.CrossRepo.GeminiRecoverCompCoinc` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCompCoinc.lean`), checked cleanly (`EXIT_CODE=0`, zero warnings) with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCompCoinc.lean` `[Lean]`.

## 1. Exact Lean Statements of Main Theorems (All Hypotheses Included)

In namespace `LogicUnity.CrossRepo.GeminiRecoverCompCoinc` with `universe u v`, `{o : Ordinal.{u}}`, `{ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}}`, `{ho' : IsSuccPrelimit o'}`, `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `γ := RealizeAbstractTables.gamma (universeAlgebra ho)` (and primed counterparts for `ho'`) `[Lean]`:

```lean
theorem two_invariant_pair_iff_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) ↔
    ((∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) x) ↔
     (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤ x' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) x'))

theorem two_invariant_pair_comp_right (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .comp w₁ u} : Set Code) P ↔
    Observes Cmp' z' ({w₁, .comp w₁ u} : Set Code) P

theorem two_invariant_pair_comp_left (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .comp u w₁} : Set Code) P ↔
    Observes Cmp' z' ({w₁, .comp u w₁} : Set Code) P

theorem two_invariant_of_named_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (k : ℕ)
    (hge : max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ γ z k)
    (heq : (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) =
           (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P

theorem two_invariant_comp_left_cancel_iff (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hle1 : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hle2 : (Alg).crit (RealizeQiSource.eval Cmp z w₂) ≤ (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P)
```

## 2. Scope Verdict

This settles our claimed narrow question completely — giving the exact all-`n` `Fin 2` coincidence criterion for arbitrary two-code sets `{w₁, w₂}` under `hsep` (including same-critical-point pairs and coincident transfer edges) and proving unconditional all-`n` `Fin 2` invariance (with zero critical-point hypotheses) for every right-composition pair `{w₁, .comp w₁ u}`, every left-composition pair `{w₁, .comp u w₁}`, and every named-coincidence pair — which settles a substantial all-`n` slice of two-point `RECOVER` (Row 24 / Row 12) but does **not** settle full Row 12 (`RECOVER` for arbitrary finite `W` and arbitrary `Fin m`) `[Lean]`.

## 3. What Is Still Open

1. **General two-code `Fin 2` coincidence invariance**: deciding whether `∃ x ≥ max (crit w₁) (crit w₂), eval w₁ x = eval w₂ x` is `(z, z')`-invariant for arbitrary unrelated codes `w₁, w₂` (not linked by `.comp`, `.app`, or a named witness `γ z k`) `[hand]`.
2. **Eliminating `hsep` for arbitrary same-critical-point distinct codes**: whether `eval w₁ ≠ eval w₂` always implies `∃ k, eval w₁ (γ z k) ≠ eval w₂ (γ z k)` (finite Laver-table computation on `A_2..A_{10}` shows pairs like `(34, 194)` in `A_9` share identical `v_2(x *_9 2^j)` for all `j < 9` and only split at `A_{10}`, so any proof must use the full infinite `γ` orbit, not a fixed finite table) `[computation]`.
3. **Full `RECOVER` (Row 12)**: all-`n` invariance for general `Fin m` (`m ≥ 3`) and arbitrary finite code sets `W`, plus stage-7+ atlas closure (`Atlas z n = Atlas z' n`) `[source]`.

## 4. Key Universal Mover Laws Behind the Proofs

- `coincident_comp_right_iff`: for any `a, b : Self ho`, `(∃ x ≥ max (crit a) (crit (a ∘ b)), a(x) = (a ∘ b)(x)) ↔ crit a < crit b` (witness `x = crit a` when `crit a < crit b`, since `b` fixes `crit a`; converse via injectivity of `a` forcing `b(x) = x` hence `x < crit b`) `[Lean]`.
- `coincident_comp_left_iff`: for any `a, b : Self ho`, `(∃ x ≥ max (crit a) (crit (b ∘ a)), a(x) = (b ∘ a)(x)) ↔ a(crit a) < crit b` (witness `x = crit a` when `a(crit a) < crit b`; converse via `b(a(x)) = a(x) → a(x) < crit b` and monotonicity `a(crit a) ≤ a(x)`) `[Lean]`.
- `comp_right_ne_at_crit` & `comp_left_ne_at_crit`: `a` and `a ∘ b` (resp. `a` and `b ∘ a`) always disagree at `crit a` or `crit b`, automatically discharging `hsep` via `RealizeQiUniversality.critical` with zero hypotheses `[Lean]`.

## 5. Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.coincident_comp_right_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.coincident_comp_left_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.two_invariant_pair_iff_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.two_invariant_pair_comp_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.two_invariant_pair_comp_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.two_invariant_of_named_coinc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompCoinc.two_invariant_comp_left_cancel_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

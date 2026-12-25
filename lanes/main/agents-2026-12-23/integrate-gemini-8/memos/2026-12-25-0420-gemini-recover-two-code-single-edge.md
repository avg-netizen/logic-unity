# Row 12 (`RECOVER`): All-`n` Invariance for Two-Code Patterns with One Active Mover

**Module**: `LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverTwoCodeSingleEdge.lean`) [Lean]

## Exact Lean Statements of the Main Theorems

All theorems below are universally quantified over limit ordinals `o : Ordinal.{u}`, `o' : Ordinal.{v}` with `{ho : IsSuccPrelimit o}`, `{ho' : IsSuccPrelimit o'}`, strong movers `z : Self ho`, `z' : Self ho'`, and arbitrary codes `w₁ w₂ : Code` (no stage bound `n`). Here `Alg := universeAlgebra ho`, `Cmp := universeComp ho`, `Alg' := universeAlgebra ho'`, `Cmp' := universeComp ho'`, and `γ := RealizeAbstractTables.gamma Alg`. [Lean]

```lean
theorem two_invariant_two_codes_single_edge (z : Self ho) (z' : Self ho')
    (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (hno_coinc : ∀ i j : Fin 2, P.lt i j → ¬ (P.move w₁ i j ∧ P.move w₂ i j))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P

theorem two_invariant_two_codes_single_edge_of_crit_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ : Code) (P : Pattern (Fin 2))
    (hno_coinc : ∀ i j : Fin 2, P.lt i j → ¬ (P.move w₁ i j ∧ P.move w₂ i j))
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₂)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P

theorem fin_invariant_two_codes_passive_lower_crit {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w₁ w₂ : Code) (P : Pattern I)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z w₂) <
      (Alg).crit (RealizeQiSource.eval Cmp z w₁))
    (hno_cross₂ : ∀ i j : I, (P.lt i j ∨ P.lt j i) → ¬ P.move w₂ i j) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) P
```

Supporting universal mover laws (valid for all `g, h : Self ho` with no code or stage restriction) [Lean]:
- `exists_kappa_lt_crit_le_act`: `crit g < crit h → ∃ r, crit g ≤ kappa g r < crit h ≤ g(kappa g r)`. [Lean]
- `exists_ge_max_crit_act_ne`: `crit g ≠ crit h → ∃ x ≥ max (crit g) (crit h), g(x) ≠ h(x)`. [Lean]
- `act_kappa_add_crit_ne`: `crit h < crit g → ∀ r₁ r₂, (h(kappa g r₁)).val + (h(crit h)).val ≠ (kappa g r₂).val + (crit h).val`. [Lean]

## Scope Verdict

This settles **part** of Row 12 / Row 24 (`RECOVER`): it proves stage-independent (all-`n`) invariance for every `Fin 2` two-code pattern without a coincident transfer edge (under `hsep`, in particular whenever `crit(w₁) ≠ crit(w₂)`) and for every finite-`I` two-code pattern where the lower-critical code has no cross-point edges, leaving coincident transfer edges, `|W| ≥ 3`, and general multi-active-mover `Fin k` patterns open. [Lean]

## Proof Idea (Three Universal Laws, Zero Stage Bounds)

1. **`Fin 2` (`two_invariant_two_codes_single_edge`)**: When `P.lt 0 1`, `P.move w₁ 0 1`, and `¬ P.move w₂ 0 1`, `Observes z {w₁, w₂} P` reduces to an exact mover-independent disjunction on `(P.move w₂ 0 0, P.move w₂ 1 1)` governed only by `g(crit g) < crit h`, `crit g < crit h`, and `g ≠ h` (`two_codes_one_edge_iff_ordered`). The three cases are witnessed respectively by `crit g`, `kappa g r` from `exists_kappa_lt_crit_le_act`, and an `x₀ ≥ max (crit g) (crit h)` with `g(x₀) ≠ h(x₀)` from `exists_ge_max_crit_act_ne` (or `γ k`). [Lean]
2. **Arbitrary finite `I` (`fin_invariant_two_codes_passive_lower_crit`)**: Given a witness `x : I → Iio o`, quotient `I` into a strictly increasing `u : Fin k → Iio o` partitioned into `B0` (`< crit h`), `B1` (`[crit h, crit g)`), and `B2` (`≥ crit g`). Embed the `g`-edges on `B2` via `embed_moved_chain` into `(r_p, c_p) : ℕ × ℕ` (`GeminiRecoverMultiPoints`). Map `B0` to finite ordinals `a`, `B1` to `crit h' + (2a + 1)` (odd finite offset), and `B2` to `kappa g' (r_p) + crit h' + 2 c_p` (even finite offset). Then `g'` shifts `(r_p, c_p) ↦ (r_p + 1, c_p)` via `act_add`, while `h'` avoids all image points on `B1 ∪ B2` by `prelimit_add_nat_inj`, odd/even parity separation between `B1` and `B2`, and `act_kappa_add_crit_ne` within `B2`. [Lean]

## What Is Still Open

1. **Coincident two-point transfer edges** (`P.move w₁ 0 1 ∧ P.move w₂ 0 1` on `Fin 2`, i.e., `∃ x, g(x) = h(x)` for unrelated codes `w₁, w₂` of arbitrary depth `n`) — still reduces to the `EqBandAtlas` / full-orbit atlas problem beyond stage `n = 6`. [source]
2. **Same-critical-point separation**: whether `crit(eval z w₁) = crit(eval z w₂) ∧ eval z w₁ ≠ eval z w₂` implies `∃ x ≥ crit(eval z w₁), eval z w₁ x ≠ eval z w₂ x` (or `∃ k, w₁(γ k) ≠ w₂(γ k)`) without the explicit `hsep` hypothesis. [hand]
3. **Passive higher-critical code on `|I| ≥ 3`**: `fin_invariant_two_codes_passive_lower_crit` requires `crit(w₂) < crit(w₁)`; the dual case `crit(w₁) < crit(w₂)` with `w₂` passive on `|I| ≥ 3` involves how `g`-orbits cross `crit h` and remains open. [hand]
4. **Two or more active movers on `|I| ≥ 3`**, and **general `|W| ≥ 3`**. [source]

## Axiom Check (`#print axioms`)

Verified via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverTwoCodeSingleEdge.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder`) [Lean]:

```text
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.exists_kappa_lt_crit_le_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.exists_ge_max_crit_act_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.act_kappa_add_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.two_invariant_two_codes_single_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.two_invariant_two_codes_single_edge_of_crit_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverTwoCodeSingleEdge.fin_invariant_two_codes_passive_lower_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

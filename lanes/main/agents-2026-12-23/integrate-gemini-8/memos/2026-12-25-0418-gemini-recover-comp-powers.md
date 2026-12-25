# Row 12 (`RECOVER`): Unconditional Multi-Point Invariance for Composition-Power Families

**Status**: DONE — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCompPowers.lean` (`LogicUnity.CrossRepo.GeminiRecoverCompPowers`) compiles cleanly (`EXIT=0`, zero errors, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statement of the Main Theorem

In `namespace LogicUnity.CrossRepo.GeminiRecoverCompPowers` (with `universe u v w`):

```lean
inductive IsCompPower (w : Code) : Code → ℕ → Prop
  | base : IsCompPower w w 1
  | comp {u₁ u₂ : Code} {d₁ d₂ : ℕ} :
      IsCompPower w u₁ d₁ → IsCompPower w u₂ d₂ → IsCompPower w (.comp u₁ u₂) (d₁ + d₂)

theorem fin_invariant_comp_powers
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w₀ : Code) (W : Set Code)
    (hW : ∀ u ∈ W, ∃ d, IsCompPower w₀ u d) (P : Pattern I) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P
```

Corollaries proved in the same file [Lean]:
- `fin_invariant_compPow_set`: `W = compPow w₀ '' S` for any `S : Set ℕ`.
- `fin_invariant_all_comp_powers`: `W = {u | ∃ d, IsCompPower w₀ u d}` (full infinite composition semigroup of `w₀`, any bracketings).
- `fin_invariant_gen_powers`: any `W ⊆ Set.range RealizeQiSource.power`.

## Assessment

This settles our narrow claimed question in full (yes, unconditionally, with no `Leveled` hypothesis and no stage or finiteness bound on `W`) [Lean], and advances Row 12 (`RECOVER`) by generalizing `GeminiRecoverMultiPoints.fin_invariant_singleton` (`W = {w}`) [source] to arbitrary finite or infinite composition-power families of a single code `w₀`, while leaving the full Row 12 target open.

## What Is Still Open on Row 12

- **Multi-word sets mixing `.app` and `.comp`** [source]: when `W` contains two codes whose evaluations are not both iterates of a single embedding (for example `{.gen, .app .gen .gen}`), a single `critGrid g'` does not simultaneously encode both actions.
- **Stage `n ≥ 7` of `Atlas` / `EqBandAtlas`** [source]: `Atlas z n = Atlas z' n` is proved unconditionally through `n = 6` (`GeminiRecoverAtlasSix`, card 21) [source]; stage `n = 7` and the all-stages unconditional theorem `∀ n, Atlas z n = Atlas z' n` (without `Leveled`) remain open.

## `#print axioms` Output (Verbatim)

Checked via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverCompPowers.lean` (`EXIT=0`):

```text
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.isCompPower_eval_act' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.critGrid_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.fin_transfer_comp_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.fin_invariant_comp_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.fin_invariant_compPow_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.fin_invariant_all_comp_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverCompPowers.fin_invariant_gen_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Summary (One-Paragraph Law)

By induction on `IsCompPower w₀ u d` (`isCompPower_eval_act`), `E.act (eval C j u) x = (E.act (eval C j w₀))^[d] x` in any `EmbeddingAlgebra` with `ComposeLaws` [Lean]. Given a finite realizing tuple `x : I → Set.Iio o` for `g = eval Cmp z w₀`, partition `I` into `I_fix = {i | x i < crit g}` and `I_mov = {i | crit g ≤ x i}` [Lean]. If `I_mov` is nonempty, let `x_max = max_{i ∈ I_mov} x i` and choose a uniform bound `M : ℕ` with `x_max < kappa Alg g M` via `orbit_cofinal` [Lean]. Form the finite `g`-orbit truncation `S = {g^[t](x i) | i ∈ I_mov, t ≤ M}`, embed `(S, <, g)` into `(ℕ × ℕ, <ₗₑₓ, (r, k) ↦ (r + 1, k))` via `GeminiRecoverMultiPoints.embed_moved_chain` [source], and map `I_mov` into `critGrid g'` and `I_fix` into `natPt < crit g'` [Lean]. By `critGrid_iterate`, `(g')^[d]` shifts the first coordinate by `+ d` [Lean]. For `d ≤ M`, `S`-closure matches `g^[d](x i) = x j` exactly; for `d > M`, `x j ≤ x_max < kappa Alg g M ≤ g^[M](x i) < g^[d](x i)` forces both sides of the move predicate to be false, so arbitrarily high powers in an infinite `W` transfer simultaneously [Lean].

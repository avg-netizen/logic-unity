# RECOVER: Universal Black-Box Passive-Lower-Critical Lifting Theorem (`[Finite I]`)

**Module:** `LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverPassiveLowerLift.lean`)
**Claim:** `2026-12-25-1715-gemini-recover-passive-lower-lift` | **Status:** DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, zero warnings, zero `sorry`)

## Exact Lean Statements of Main Theorems [Lean]

```lean
theorem fin_invariant_union_passive_lower_crits
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_act W_pass : Set Code}
    (hw_act : w ∈ W_act)
    (hW_act_crit : ∀ v ∈ W_act,
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w) ≤
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z v))
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w))
    (hact : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes (universeComp ho) z W_act Q ↔ Observes (universeComp ho') z' W_act Q)
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes (universeComp ho) z (W_act ∪ W_pass) P ↔
      Observes (universeComp ho') z' (W_act ∪ W_pass) P

theorem multi_invariant_full_selfAppSemigroup_union_passive_lower
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_pass : Set Code}
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z u) <
      (universeAlgebra ho).crit (RealizeQiSource.eval (universeComp ho) z w))
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes (universeComp ho) z ({ u | IsSelfAppSemigroup w u } ∪ W_pass) P ↔
      Observes (universeComp ho') z' ({ u | IsSelfAppSemigroup w u } ∪ W_pass) P
```

Also proved in the same file [Lean]: one-way transfer `fin_transfer_union_passive_lower_crits`, subset form `multi_invariant_selfAppSemigroup_union_passive_lower`, and left-application prefix closure `multi_invariant_appPrefixList_selfAppSemigroup_union_passive_lower` for `appPrefixList l '' (W_act ∪ W_pass)` with finite `W_act ⊆ IsSelfAppSemigroup w`.

## Verdict

This settles the black-box passive-lower-critical lifting problem for arbitrary active code sets `W_act` and arbitrary finite passive lower-critical sets `W_pass` unconditionally for all `[Finite I]` (all `n`, no `Leveled`, no stage bounds), which is a strict partial advance on Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) [Lean].

## What Is Still Open [source][hand]

- **Active lower-critical move edges**: patterns `P` containing strict move edges `P.lt i j ∧ P.move u i j` for `u ∈ W_pass` alongside active edges from `W_act` (the simultaneous multi-mover / mixed-band problem for Row 12) remain open.
- **Unrestricted multi-code active sets `W`**: full multi-point invariance for arbitrary finite `W : Set Code` (beyond `IsSelfAppSemigroup w`, composition powers, and their passive-lower / prefix-list / coincidence extensions) remains open, as does the single-word `n = 9` / general-`n` `RECOVER` target in `ROW-12-RECOVER.md` [source].

## Key Mechanism [Lean]

For any critical point `c = crit u₀` in `V_o` and `D := c * ω`:
1. **Left-divisibility** (`mul_omega_dvd_of_isCrit_lt`): every critical point `K > c` satisfies `∃ q, D * q = K`, proved via Euclidean division `K = D * q + r` and additive closure of critical points [Lean].
2. **Universal ordinal-scaling map** (`scalePt hc y := D * y + c`): strictly monotone, `≥ y`, always a limit ordinal (`IsSuccPrelimit`), commutes with every strong mover `v` with `c < crit v` (`act_scalePt_of_lt_crit`), and satisfies `h(scalePt hc y₁) ≠ scalePt hc y₂` for every strong mover `h` with `crit h ≤ c` and all `y₁, y₂ < o` (`act_scalePt_ne_of_crit_le`) [Lean].
3. **Black-box band gluing**: restrict `P` to `I_high := {i // crit w ≤ x i}`, transfer `Q` on `W_act` via `hact` to `y_high` (necessarily `≥ crit w'` since `w ∈ W_act`), apply `scalePt` at `c_max' := max_{u ∈ W_pass} crit u'` on `I_high`, and place `I_low` points at `crit u_i' + (rank i + 1)` (or `rank i` below all `W_pass` crits). Limit-vs-successor separation and `prelimit_add_nat_inj` kill all spurious `W_pass`-move edges without inspecting the internal structure of `y_high` [Lean].

## `#print axioms` Output (Verbatim) [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.mul_omega_dvd_of_isCrit_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.act_scalePt_of_lt_crit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.act_scalePt_ne_of_crit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.fin_transfer_union_passive_lower_crits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.fin_invariant_union_passive_lower_crits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.multi_invariant_selfAppSemigroup_union_passive_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.multi_invariant_full_selfAppSemigroup_union_passive_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift.multi_invariant_appPrefixList_selfAppSemigroup_union_passive_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

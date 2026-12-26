# Row 12 / Row 24 (`RECOVER`): Definable Order-Type Reflection and Epsilon-Numberhood at First Failure

## Main Theorems (exact Lean statements, all hypotheses)

In `LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverFirstFailureReflection.lean`), with `universe u v`, `{o : Ordinal.{u}}`, `{ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}}`, `{ho' : IsSuccPrelimit o'}`, `{ord : Bool}`, and `O := Set.Iio o`:

```lean
theorem first_failure_reflects_orderType (z : Self ho) (z' : Self ho')
    {x : O} (fail : ¬ Copies z z' ord x) (less : ∀ y < x, Copies z z' ord y)
    {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop}
    (hφ : Form (o := o) φ) (hx : OrdPred φ x) :
    predType (OrdPred φ) x = x.val

theorem first_two_epsilon (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverRules.Two z z') :
    ∃ x : O,
      ¬ Copies z z' false x ∧
      (∀ y < x, Copies z z' false y) ∧
      Root (actual z) x ∧
      proj z z x < x ∧
      0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val ∧
      (proj z z x).val ^ x.val = x.val ∧
      (ω : Ordinal.{u}) ^ x.val = x.val ∧
      Ordinal.IsPrincipal (· + ·) x.val ∧
      Ordinal.IsPrincipal (· * ·) x.val ∧
      Ordinal.IsPrincipal (· ^ ·) x.val ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → OrdPred φ x → predType (OrdPred φ) x = x.val)

theorem first_full_reflects (z : Self ho) (z' : Self ho') (bad : ¬ CodexRecoverProfile.Full z z') :
    ∃ x : O,
      ¬ Copies z z' true x ∧
      (∀ y < x, Copies z z' true y) ∧
      Root (actual z) x ∧
      proj z z x < x ∧
      0 < (proj z z x).val ∧
      (proj z z x).val * x.val = x.val ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → OrdPred φ x → predType (OrdPred φ) x = x.val) ∧
      (∀ {φ : (Fin 1 → Space o) → (Unit → Universe o) → Prop},
        Form (o := o) φ → ¬ (OrdPred φ x ∧ ∀ γ : O, OrdPred φ γ → γ = x))
```

## Verdict

This settles the narrow question affirmatively in full generality (`Two z z'` and `Full z z'`), while settling only part of the overarching Row 12 / Row 24 recovery problem by severely constraining any hypothetical least failing ordinal `x` [Lean].

## What Is Still Open

- Proving `Two z z'` (equality-only recovery across arbitrary finite word families) or `Full z z'` (full ordered signed recovery, Row 12 / Row 24) remains open; in particular, ruling out an epsilon-number least failure `x` with `proj z z x < x`, `t ^ x = x`, and full order-type reflection for all parameter-free `Form`-definable predicates remains open [hand].
- Extending `Ordinal.IsPrincipal (· + ·) x.val` (and hence `ω ^ x = x`) from `Two z z'` (`ord = false`) to `Full z z'` (`ord = true`) remains open, because `CodexRecoverDivision.principal_or_copies` currently uses `join` only for equality matching (`ord = false`) [source].

## `#print axioms` Output

Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverFirstFailureReflection.lean` (exit 0, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`):

```text
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.copies_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.first_failure_reflects_orderType' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.first_failure_not_definable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.epsilon_of_principal_first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.first_two_epsilon' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFirstFailureReflection.first_full_reflects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Mechanism (Summary)

1. **Equivariant descent** (`copies_of_equivariant`): any `StrictMono` map `f : O → O` commuting with `atPoint z w` for all `w : Code` preserves `Copies z z' ord` [Lean].
2. **Definable order-type enumeration** (`isEnum_form`, `exists_isEnum`, `isEnum_unique_type`, `predType_act`): for any parameter-free `Form`-definable unary predicate `φ` on `V_o`, the relation `IsEnum φ L x β c` stating that `c` codes a strictly increasing bijection from `β` onto `{v < x | φ(v)}` is itself `Form`-definable; by `graph_code` and `Strong.form`, `predTypeO (OrdPred φ)` commutes with every `atPoint z w` [Lean].
3. **Profile preservation & reflection** (`copies_of_predType`, `first_failure_reflects_orderType`, `first_failure_not_definable`): if `OrdPred φ x` holds, then `predType (OrdPred φ)` is strictly increasing on the entire word-orbit of `x`, so `predTypeO (OrdPred φ) x` has the exact same ordered profile as `x`; minimality of a least failing `x` forces `predType (OrdPred φ) x = x.val`, ruling out all parameter-free `Form`-definable ordinals [Lean].
4. **Epsilon-numberhood of least `Two` failures** (`posPrincipalAdd_form`, `posPrincipalAdd_iff`, `predType_posPrincipalAdd_eq_log`, `epsilon_of_principal_first_failure`, `first_two_epsilon`): positive additive principality (`0 < γ ∧ IsPrincipal (· + ·) γ`) is parameter-free `Form`-definable via coded increasing maps into `[α, δ)`. Below an additively principal `x = ω ^ β > 0`, the order type of smaller positive additively principal ordinals is `log ω x = β`. Combining reflection with `CodexRecoverDivision.first_two` [source] forces `β = x`, i.e., `ω ^ x = x`, which yields multiplicative and exponential principality and `t ^ x = x` for `t = proj z z x` (using `1 < t` from `mul_val` on `1` and `proj_crit`) [Lean].

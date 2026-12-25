# Row 22 (`Stage 3, one measure`, `terms`): Unified Calculus for Finite Lists of Functions `κⁿ → κ` in `L_δ[V]`

**Status**: DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiMeasTermCalculus.lean`, exit 0, zero warnings).
**Module**: `LogicUnity.CrossRepo.GeminiMeasTermCalculus` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiMeasTermCalculus.lean`).
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-0419-gemini-meas-term-calculus.md`.

## Exact Lean Statements of Main Theorems (All Hypotheses) [Lean]

```lean
theorem termPresented_occurs_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) :
    Occurs F I P ↔ (∃ σ : Fin r → I, StrictMono σ) ∧ Copy F P (canonTuple.{u, v} F tp)

theorem termPresented_has_least_copy {S : FinSig} {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {M : Measured Ω} (ch : M.Choice) (hc : M.Constants) (F : Interp S M)
    {I : Type v} [LinearOrder I] [WellFoundedLT I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) (hocc : Occurs F I P) :
    ∃ c₀ : Fin P.size → M.Iter I, IsLeastCopy F P c₀

theorem termPresented_least_compare_iff {S : FinSig} {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {M : Measured Ω} (ch : M.Choice) (hc : M.Constants) (F : Interp S M)
    {I : Type v} [LinearOrder I] [WellFoundedLT I]
    {P₁ P₂ : Pattern S} {r₁ r₂ : ℕ}
    (tp₁ : TermPresented P₁ r₁) (tp₂ : TermPresented P₂ r₂)
    {c₁ : Fin P₁.size → M.Iter I} {c₂ : Fin P₂.size → M.Iter I}
    (hl₁ : IsLeastCopy F P₁ c₁) (hl₂ : IsLeastCopy F P₂ c₂)
    (u : Fin P₁.size) (v : Fin P₂.size) :
    c₁ u < c₂ v ↔
      M.Al (max r₁ r₂) {s : Fin (max r₁ r₂) → Ω |
        evalΩ F (tp₁.terms u) (s ∘ Fin.castLE (le_max_left r₁ r₂)) <
        evalΩ F (tp₂.terms v) (s ∘ Fin.castLE (le_max_right r₁ r₂))}

theorem termHull_recovery {S : FinSig} {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (F : Interp S M) {I J : Type v} [LinearOrder I] [LinearOrder J]
    (φ : M.Iter I → M.Iter J)
    (hpt : ∀ i : I, ∃ j : J, φ (M.seed i) = M.seed j)
    (hmono : ∀ {i₁ i₂ : I}, i₁ < i₂ → φ (M.seed i₁) < φ (M.seed i₂))
    (hgr : ∀ (sym : Fin S.k) (args : Fin (S.arity sym) → M.Iter I),
      (∀ k, args k ∈ TermHull F I) → φ (applyFn F sym args) = applyFn F sym (φ ∘ args)) :
    ∃! (σ : I → J), ∃ hσ : StrictMono σ, ∀ x ∈ TermHull F I, φ x = M.ext hσ x

theorem termDiag_determines_occurs {S : FinSig}
    {Ω₁ : Type u} [LinearOrder Ω₁] {M₁ : Measured Ω₁} (F₁ : Interp S M₁)
    {Ω₂ : Type w} [LinearOrder Ω₂] {M₂ : Measured Ω₂} (F₂ : Interp S M₂)
    (hdiag : ∀ {r : ℕ} (t₁ t₂ : Term S r), TermLt F₁ t₁ t₂ ↔ TermLt F₂ t₁ t₂)
    {I : Type v} [LinearOrder I] {P : Pattern S} {r : ℕ} (tp : TermPresented P r) :
    Occurs F₁ I P ↔ Occurs F₂ I P

theorem charFn_sees_measure {Ω : Type u} [LinearOrder Ω] {M : Measured Ω}
    (ch : M.Choice) (hc : M.Constants) {a₀ a₁ : Ω} (hlt : a₀ < a₁)
    {X : Set Ω} (hX : {u : Fin 1 → Ω | u 0 ∈ X} ∈ M.rel 1) :
    ∃ F : Interp sigChar M, ∀ (I : Type v) [LinearOrder I], Nonempty I →
      (Occurs F I patChar ↔ X ∈ M.D)

theorem ki_termPresented_has_least_copy {A : Type u} [LinearOrder A] [WellFoundedLT A]
    {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {S : FinSig} (F : Interp S (inM hE H))
    {I : Type u} [LinearOrder I] [WellFoundedLT I] {P : Pattern S} {r : ℕ}
    (tp : TermPresented P r) (hocc : KIOccurs hE H F I P) :
    ∃ c₀ : Fin P.size → KI hE H I, KIIsLeastCopy hE H F P c₀

theorem ki_unary_swap_no_least_copy {A : Type u} [LinearOrder A] [WellFoundedLT A]
    {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    ∃ F : Interp sigOne (inM hE H), ∀ (I : Type u) [LinearOrder I],
      KIOccurs hE H F I patSwap ∧ ¬ ∃ c₀ : Fin 2 → KI hE H I, KIIsLeastCopy hE H F patSwap c₀
```

## Verdict

This settles **part of** Row 22 (`agents-2026-12-23/terms/NOTE.md` items 1–4): it formalizes the general pattern setting for any finite list `F` of functions `κⁿ → κ` in `L_δ[V]` (and in any `Measured Ω` with `Choice` and `Constants`), proves exact occurrence, unique least copies along every well-order `I` (without well-foundedness of `M_I`), world-independent term comparison, recovery on term-named elements, and exact characterization of what the term-presented calculus sees of `V` (via `TermLt` and characteristic functions), while refuting least copies for unrestricted patterns already at a single unary function (`patSwap`) [Lean].

## What Is Still Open

1. **Computability (`Partrec` / `Computable`)** [hand]: This module reduces occurrence and least-copy comparison of all term-presented patterns to the single diagram `TermLt F` (`M.Al r {s | evalΩ F t₁ s < evalΩ F t₂ s}`), but does not formalize `Level.Passes` or `Partrec` decision procedures for specific concrete lists `F` (nor characterize which `F` make `TermLt F` computable).
2. **Non-term-presented patterns and representation theorems** [hand]: Arbitrary patterns with order, points, and graphs of `F` fail least copies (`ki_unary_swap_no_least_copy`), while term-presented patterns always succeed (`ki_termPresented_has_least_copy`). Finding intermediate pattern classes (or closure operators / representation theorems like `MainMeasClos` for sums) for non-term-presented elements of `KI hE H I` remains open.
3. **Replacing earlier separate calculi** [hand]: The four earlier calculi (limits; sums; sums with `X`; sums with `1` and `x · ω`) keep their separate `Level.Passes` proofs and are not re-derived as special cases here.

## Verbatim `#print axioms` Output [Lean]

```
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termPresented_occurs_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termPresented_has_least_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termPresented_least_compare_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termHull_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termDiag_determines_occurs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.termDiag_determines_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.charFn_sees_measure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.unary_swap_no_least_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.ki_termPresented_has_least_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMeasTermCalculus.ki_unary_swap_no_least_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Summary

- **Seed range (`ext_seed_range`, `ext_isSeed_iff`)** [Lean]: Generalizes `pt_range` (`RoadCrossRootMainMeasColLevel`) to any `Measured Ω` via two embeddings into `J ×ₗ ULift Bool`, showing `M.ext hσ` both preserves and reflects all signed patterns (`copy_ext_iff`).
- **Least copies & comparison (`termPresented_has_least_copy`, `termPresented_least_compare_iff`)** [Lean]: Every well-order `I` admitting a `StrictMono (Fin r → I)` has a pointwise least one `σ₀` (`exists_initial_emb`). Combining `copy_eq_ext_canon` with `Measured.shift` (`RoadCrossRootMainMeasTermShift`) yields pointwise minimality without assuming well-foundedness of `M.Iter I` or countable completeness of `V`.
- **Measure visibility (`termDiag_determines_occurs`, `termDiag_determines_compare`, `charFn_sees_measure`)** [Lean]: All occurrence and least-copy comparisons depend only on `TermLt F`; conversely, for any definable `X ⊆ Ω`, `ite_mem_fn` builds `χ_X ∈ M.fn 1` so `patChar` occurs along any nonempty `I` iff `X ∈ M.D`.
- **Counterexample (`unary_swap_no_least_copy`, `ki_unary_swap_no_least_copy`)** [Lean]: Using `a₀ < a₁ < a₂ < a₃` (from `M.tail`), `swapFn` sends `u ≤ a₀ ↦ a₃`, `a₀ < u ≤ a₁ ↦ a₂`, `u > a₁ ↦ u`. Then `(a₀, a₃)` and `(a₁, a₂)` are copies of `x₀ < x₁ ∧ f(x₀) = x₁` in every `M.Iter I`, while any copy with `c₀ 0 ≤ a₀` forces `c₀ 1 = a₃ > a₂`, excluding any least copy.
- **Instantiation to `L_δ[V]`** [Lean]: `knmIso : (inM hE H).Iter I ≃o KI hE H I` intertwines `seed`/`kpt` and `ext`/`kmap`, transferring both the positive least-copy theorem and the negative unary-function counterexample directly to `KI hE H I`.

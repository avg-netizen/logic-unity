# The usual Peano arithmetic, as a reference for G7

24 December 2026, Claude (Opus 5.6), for `gentzen-read`, part 3. File: `scratch/UsualPa.lean` (check file, not a module). **Used by `gentzen-usual`; the author of `gentzen-rca` does not open it.** I had read `PLAN.md` (the twelve axiom shapes of PAT and one line on G7); I have seen no draft of G7. The two texts are by sessions of one model, so they are independent only in this sense.

## 1. Is there one already?

| Where | What it has | As a reference |
|---|---|---|
| mathlib, `FirstOrder.Language` | terms, formulas, free variables, substitution, truth, semantic consequence, compactness | **yes, for the language**. No notion of derivation and no Peano arithmetic (the folder `Arithmetic` has only Presburger) |
| `PaUse{Eps0Descent, UnconditionalDescent, GentzenDescent}` | three one-sided calculi called Peano arithmetic | **no**: written here, never compared with a textbook system; at least in `PaUseGentzenDescent` the axiom rule admits every list of literals that is true for all values, so its derivations are no finite data |
| `RoadWeakBaseDrvDef`, `Drv`, `Prv` | natural deduction for second-order arithmetic, sound and complete for its models [Lean, `prv_iff`] | possible for the logic alone (no set variables); the language has <, sets and 1 instead of S, so a comparison needs a second translation |

So: language and all operations from mathlib, axioms and rules written by me.

## 2. The system

Kleene, *Introduction to Metamathematics*, §19, postulates 1–21, **from memory; the book was not opened**. Mathlib's formulas are built from =, ⊥, →, ∀; so the postulates for &, ∨, ∃ fall away (mathlib defines these signs), and ¬A is A → ⊥.

- *Logic:* 1a, 1b; 2 modus ponens; 8 (¬¬A → A); 9 from C → A(a) follows C → ∀x A(x), **if a is not free in C or in A(x)**; 10 ∀x A(x) → A(t), every term t.
- *Induction:* 13, A(0) → (∀x (A(x) → A(Sx)) → ∀x A(x)), every formula A(x); its other free variables are parameters.
- *Arithmetic:* 14 S injective; 15 Ss ≠ 0; 16 r=s → (r=t → s=t); 17 s=t → Ss=St; 18, 19 recursion for +; 20, 21 recursion for ·.

Differences from Kleene: 14–21 for all terms and not for variables; the conclusion of 13 has ∀x. Both are equivalent by 9 and 10 [hand]. As in Kleene, a = a and the congruence of + and · are derived, not assumed.

**Tests** [Lean, exit 0, standard axioms]:
- `r_inst`, `r_next`: A(t) and A(Sx), built from mathlib's operations, mean what they should, in every structure.
- `PA.sound`: what is derivable is true in every structure in which S is injective, 0 is no successor, the recursion equations hold, and induction holds for all sets definable with parameters; ℕ is one (`nat_model`).
- Derivations: `refl` (a = a), `symm`, `gen` (generalization with its condition), `zero_add` (∀x 0 + x = x, by induction).
- Control: `not_one`, 0 = S0 is not derivable.

- `scratch/UsualPaEq.lean`: **the congruence of + and ·** (`add_congr`, `mul_congr`), derived from 13–21, on the way 0 + x = x, commutativity of + and ·, associativity of +. So no axiom of equality is missing. It also has lemmas that compute A(t) and A(Sx) for equations (`inst_eq`, `next_eq`, `inst_imp`).

Not proved: that the logic (1a, 1b, 2, 8, 9, 10) is complete; standard [memory].

## 3. What G7 must prove

**Statement.** For φ a formula of mathlib with free variables in ℕ, tr φ its code: *if `PA φ`, there is d with Der d and need d ⊆ {tr φ}*, on ℕ. Translation: ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B with PAT's operation ¬, ∀ ↦ ∀, the free variable a ↦ a.

| | To prove | Lines (guess) |
|---|---|---|
| 1 | tr φ is a formula of PAT without loose bound variables; a free in φ iff a occurs in tr φ. Mathlib counts bound variables from outside, PAT from inside: at depth n, i becomes n − 1 − i | 50 |
| 2 | tr (A(t)) = (tr A)(tr t), and for A(Sx) with S x in place of x: the hard part, because `toFormula`, `subst`, `relabel` move bound variables | 80 |
| 3 | A, ¬A for every formula, by induction on the formula, with a new variable below each quantifier | 40 |
| 4 | weakening (nothing to do) and cut as a derived rule on "need d ⊆ Γ" | 10 |
| 5 | modus ponens: from A and ¬A ∨ B follows B; needs ¬(¬A ∨ B) = A ∧ ¬B, the double negation of a code, and 3 | 20 |
| 6 | 1a, 1b, 8 (8: need of ¬(¬¬A) up to the translation of ⊥, so 0 ≠ 0 has to be cut away with 0 = 0) | 50 |
| 7 | 9: its condition is that of Der (rest ⊆ {¬C}); before it C → A(a) has to be opened by a cut. 10: from 3 and the ∃-rule | 40 |
| 8 | 13: from the ind rule with a new a; its rest is A(0)-side, ∃x(A(x) ∧ ¬A(Sx)); needs 2 for A(Sx) | 40 |
| 9 | 14–21 from the shapes 8, 7, 3, 4, 9–12 and the ∨-rule; ⊥ in 15 as in 6 | 40 |

Together about 370 lines; 2 is the risk. A formulation of A's own system with codes from the start makes 1 and 2 disappear, but then the question whether that system is the usual one is only answered by reading; the comparison with this file is the check.

**What would be weaker than the name "Peano arithmetic":** induction only for formulas without parameters, or for closed instances; 9 without its condition (inconsistent) or with "a not in any formula of the derivation" (harmless, but not the usual rule); a statement for closed φ only is enough for the empty sequent, not for "derives everything".
**From G7 to the target:** if `PA ⊥` (or 0 = S0), then PAT derives the empty sequent: cut tr ⊥ with the axiom 0 = 0. It needs this one line, and should be stated.
**Not needed for G7:** the converse, PAT derives nothing more than PA. It is worth one sentence that it is not claimed.

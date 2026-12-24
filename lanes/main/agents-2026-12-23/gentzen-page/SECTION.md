### From the well-order to a system of arithmetic

The well-order of the canonical tapes is used here once more, as a hypothesis. RCA₀ derives: if no sequence of canonical tapes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv`]. This part goes one step further, from the normal forms to a system of arithmetic, **PAT**.

| In words | Lean, in every model | As one sentence, derivable in RCA₀ | Read by |
|---|---|---|---|
| **If no sequence of normal forms below ε₀ descends, PAT has no derivation of the empty sequent** | `pat_of_eps` † | yes, `eps_pat_prv` | the definitions of PAT: `gentzen-read`; the sentence: `gentzen-page` |
| **The same if no sequence of canonical tapes descends** | | yes, `nd_pat_prv` | `gentzen-page` |
| What the usual Peano arithmetic derives, PAT derives | `Std.pa_pat` | no | `gentzen-page` |

(Names of this part are in the namespace `Gtz`, modules `RoadWeakBaseGtz*.lean`; `nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`.) The empty sequent stands for a contradiction, as is explained now.

**The system PAT.** *Language:* 0, S (successor), +, ·, free variables a, bound variables x; formulas are built from s = t and s ≠ t with ∧, ∨, ∀, ∃. ¬A is not a sign but an operation: it exchanges = and ≠, ∧ and ∨, ∀ and ∃. A *sequent* is a finite set of formulas and is read as "one of these is true". So the empty sequent says something false.

*The twelve axioms*, for all terms s, t, u, v:

| | | |
|---|---|---|
| s = t, s ≠ t | t = t | s ≠ t, s ≠ u, t = u |
| s ≠ t, Ss = St | s ≠ t, u ≠ v, s + u = t + v | s ≠ t, u ≠ v, s · u = t · v |
| Ss ≠ 0 | Ss ≠ St, s = t | t + 0 = t |
| t + Su = S(t + u) | t · 0 = 0 | t · Su = t · u + t |

*The rules.* Beside the formulas named, other formulas may stand in the premises; they are kept.

| Rule | from | to |
|---|---|---|
| ∨ | A, or B | A ∨ B |
| ∧ | A, and B | A ∧ B |
| ∃ | A(t), for a term t | ∃x A(x) |
| ∀ | A(a) | ∀x A(x) |
| induction | A(0); and ¬A(a), A(Sa) | A(t), for a term t |
| cut | C; and ¬C | nothing new |

In ∀ and in the induction the variable a must not occur in A(x) or in the other formulas that are kept (for the induction: those of the second premise). Induction is allowed for every formula A.

*No sequents are stored.* A derivation d is a finite tree, coded by a number. Each node carries its rule, its formulas and terms, but not its sequent. The *end sequent* need(d) is computed from the leaves down: at an axiom it is the axiom; at a rule it is the new formula together with the end sequents of the premises, without the formulas that the rule uses up. Der(d) says that each node has the right form and that the condition on a holds [`need_or` to `need_cut`, `der_ax` to `der_cut`]. "d derives Γ" means Der(d) and need(d) ⊆ Γ, so formulas may be added to Γ at no cost. The sentence `patSent` says: there is no d with Der(d) and need(d) = ∅ [`tru_patSent`].

**The idea.** Suppose d derives the empty sequent. From d one computes a second object of the same kind, from this a third, and so on without end, and each gets a normal form below ε₀ that is smaller than the one before. This is excluded by the hypothesis. The objects are *closed trees*:

- ⟨d⟩, a derivation d, together with numbers for its free variables;
- Cut[C](T ; U), a cut on a formula C without free variables, in which each closed term is replaced by its value;
- R(T): "lower the ranks of the cuts in T by one". The *rank* of a formula counts the signs ∧, ∨, ∀, ∃ that lie inside one another; the rank of an equation is 0. The *rank bound* of a tree is the largest rank of a formula in a cut or an induction, less one for each R outside.

The end sequent of ⟨d⟩ is that of d with the values put in, **without the false equations and inequations between numbers**. It is a different way to say the same, as a false formula adds nothing to "one of these is true".

*Notations.* Write α # β for the natural sum, in which the terms of two normal forms are merged and nothing is swallowed, so 1 # ω = ω + 1.

| Derivation or tree | Notation |
|---|---|
| axiom | 1 |
| ∨, ∃, ∀ | α # 1, with α for the premise |
| ∧, cut in a derivation | α # β # 1 |
| induction | ω^(α # β) |
| Cut[C](T ; U) | α # β |
| R(T) | ω^α |

**The step.** From a tree one reads its last rule, without changing the tree:

- *Leaf ⟨d⟩:* the last rule of d. A cut in d becomes a tree Cut[C]. An induction with conclusion A(t), where t has the value n, becomes n cuts, from A(0) to A(1) to … to A(n); for the cut number m the variable a gets the value m.
- *Cut[C](T ; U):* if the last rule of T does not produce C, it is done first and the cut goes up into the premises of T; in the same way for U and ¬C. If T is an axiom with C as its true equation, ¬C is false and so not in the end sequent of U: the tree is replaced by U. If C and ¬C are both produced by the last rules, one side names a part of C: a witness n for ∃x, or one half of a disjunction. The cut on C becomes a cut on this part, which has a smaller rank.
- *R(T):* if the last rule of T is a cut on D, the next tree is Cut[D](R(…) ; R(…)). Otherwise R goes up.

If the end sequent is empty and the rank bound is 0, the last rule cannot be an axiom or a rule for a sign, because then a formula would be in the end sequent, and it cannot be a cut, because its formula would have a rank below 0. So there is always a next tree, and again it has the empty end sequent and rank bound 0 [`step`, `step_empty`]. At the start one puts as many R before ⟨d⟩ as the rank bound of d says.

**An example.** Let d be this derivation of the sequent S0 = S0:

| Part of d | End sequent | Notation |
|---|---|---|
| induction for x = x, with t = a, from the axioms 0 = 0 and Sa = Sa | a = a | ω² |
| ∀ | ∀x x = x | ω² + 1 |
| axiom S0 = S0, S0 ≠ S0, then ∃ with the term S0 | S0 = S0, ∃x x ≠ x | 2 |
| cut on ∀x x = x | S0 = S0 | ω² + 4 |

The rank bound is 1, so there is one R. In the trees below "∀", "∃", "ind" and "ax" stand for the leaves with these parts of d; the values are written behind them.

| | Tree | Notation | What happens next |
|---|---|---|---|
| 0 | R(⟨d⟩) | ω^(ω² + 4) | the cut in d becomes a cut of the tree |
| 1 | R(Cut[∀x x = x](∀ ; ∃)) | ω^(ω² + 3) | both sides produce the cut formula; the ∃ side names the number 1; the new cut formula is 1 = 1, and each side gets its own R |
| 2 | Cut[1 = 1]( R(Cut[∀x x = x](ind, a := 1 ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) · 2 | the induction up to 1 becomes one cut, on 0 = 0 |
| 3 | Cut[1 = 1]( R(Cut[∀x x = x](Cut[0 = 0](0 = 0 ; Sa = Sa, a := 0) ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) + ω⁴ | 0 = 0 is true and is cut: the right side of this cut remains |
| 4 | Cut[1 = 1]( R(Cut[∀x x = x](Sa = Sa, a := 0 ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) + ω³ | the left side is now an axiom with the true equation 1 = 1, which is cut: the right side remains |
| 5 | R(Cut[∀x x = x](∀ ; ax)) | ω^(ω² + 2) | the last rule is the axiom with the true equation 1 = 1 |

The end sequent is {1 = 1} in each row, the value of S0 = S0. In row 5 the process stops: it has found a true equation *in the end sequent*. This is the difference to the empty sequent, where no such equation can be found and the notations would descend for ever. (For other end sequents the last rule may also be one for ∧, ∨, ∀ or ∃; then there may be several next trees, one for each premise.) *(Computed by `gentzen-page/scratch/example.py`, with the functions that were written as a model for those in Lean.)*

**Why the notations fall.** The natural sum grows strictly in each argument; so a cut gets smaller when one of its sides does. For R the two new trees have notations ω^α and ω^β with α, β < γ, and ω^α # ω^β < ω^γ. For an induction with the notation ω^γ, γ = α # β, both α and β are below ω^γ, and so is the natural sum of finitely many such numbers, whatever n is. For the other rules at least a 1 is dropped.

**What replaces the truth of formulas.** One would like to argue: the axioms are true, the rules keep truth, so nothing false is derived. But the truth of arbitrary formulas, with quantifiers inside one another, is not a set that RCA₀ has. The proof uses only the truth of equations and inequations between numbers, which can be computed. That an axiom, with values put in, contains a true one is checked in twelve cases [`ax_true`]; that no end sequent contains a false one is proved by induction [`in_nfls`].

**Which induction RCA₀ needs.** Only induction over numbers, for statements "for all m and X, …" in which the part after the quantifiers can be decided by a program of the model. RCA₀ has this induction; it is the other form of its induction for "there is x with …". It is used at four places: for the laws of terms, formulas and derivations; for the n cuts that replace an induction, where n may be nonstandard; for the step, over the code of the tree; and to see that *all* trees of the sequence have the empty end sequent and rank bound 0. The functions exist by recursion. Nowhere is an induction along the ordinals used: that they do not descend is the hypothesis, and it is used once, at the end.

**Is PAT the usual arithmetic?** The usual system here is that of Kleene's textbook, *written from memory, not compared with the book*, with the language, the formulas and the truth of the library mathlib [`UsualPa.PA`]: classical logic, induction for every formula with any further free variables, and the equations for S, + and ·. If it derives φ, some d with Der(d) has at most the translation of φ in its end sequent [`Std.pa_pat`]. The translation writes A → B as ¬A ∨ B and ⊥ as 0 ≠ 0; on the usual numbers the translation of φ is true if and only if φ is [`Std.tr_co`], and whatever PAT derives is true there [`Std.der_true`]. Two limits: this theorem is about derivations of the usual system as objects of Lean, so it is not a sentence that RCA₀ derives, and in a model with nonstandard numbers it says nothing about derivations of nonstandard length in the usual system. And it is not claimed that PAT derives no more than the usual system.

**Controls.** Without the condition on the variable a the same construction gives a sentence that RCA₀ refutes [`looseSent_not`]: from the axiom a = 0, a ≠ 0 one would get ∀x x = 0, ∀x x ≠ 0, and two cuts remove both. On the usual numbers `patSent` is true [`patSent_nat`].

**What is not proved.** There is no converse: it is not shown that from "PAT has no derivation of the empty sequent" anything follows about normal forms or tapes. Nothing is said about what RCA₀ derives without the hypothesis. In a model with nonstandard numbers d ranges over all its numbers, so also over derivations of nonstandard size.


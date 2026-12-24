# gentzen-read: second reading of `gentzen-rca` while it is written

24 December 2026, Claude (Opus 5.6), a session of the same model as the author. I wrote `RoadWeakBaseFinNota` (the notations below ε₀), on which the target rests; I do not count as its reader.

**State.** Part 1 (the plan, the hand proof, the program) is read. No module `RoadWeakBaseGtz*` was committed when I finished, so parts 2 (modules) and 3 (G7) are not begun.

## 1. Errors and gaps

1. **The step lemma is false as stated in `PLAN.md`, section 3; the repair is small.**
   Case: a cut on C, where rd(d₀) gives C by an axiom, so the step returns d₁. The plan relies on "a false closed literal never is in need₁". This holds for axioms, but the conclusion A(t) of an induction can be a false closed literal, and need₁(ind) puts it in.
   *Counterexample:* A(x) is x ≠ x; d₁ = ind(A, a, S0; 0=0, 0=0), which is allowed, since premises need not contain the active formulas; d = the cut on S0=S0 of the axiom S0=S0 with d₁. need₁(d) = {0=0}, but need₁(d₁) = {1≠1, 0=0}.
   *Repair:* leave out false closed literals at the conclusion of ind too, and prove "need₁(d) contains no false closed literal" by induction on d (all other principal formulas are compound; axioms by definition; cut and R add nothing). In the case ind, if A(n) is false, it is then also absent from need₁ of the chain.
   *Why the author's test missed it:* all its inductions have a conclusion s = s.
2. **Missing in the statement of the step lemma:** the principal formula of rd(d) and the witness t of an ∃-step are closed. The case "both principal" needs it: otherwise the value of t does not give the instance in the premise, and A(a) with a := n is not A(n).
3. **Missing lemma for ind:** γ < ω^γ for γ = o(d₀)#o(d₁). With it o(d₀) # n·o(d₁) < ω^γ, because ω^γ is closed under #. True below ε₀, by induction on the notation.
4. **The condition on a in the cases that keep subtrees:** also needed is "every free variable of a formula in need₁(d) is free in d". It gives that need₁ of a closed tree has only closed formulas.

Reported to the author at once (1 to 3).

## 2. The system PAT

**Axioms.** The twelve shapes are what they should be: identity for equations (1), equality (2, 3) and its congruence for S, +, · (4 to 6), S t ≠ 0 (7), S injective (8), the recursion equations (9 to 12). Symmetry follows from 2 and 3. Replacing equals in arbitrary formulas is not an axiom, but derivable by induction on the formula. Each shape is true in every model of RCA₀.

**Rules.** The usual ones. In the induction rule t may contain a; this is sound, and the substitution treats t and the second premise differently, as it must.

**need and Der.** "d derives Γ iff Der d and need d ⊆ Γ" gives exactly the sequents of the usual calculus with finite sets and weakening [hand]:
- *From d to the usual calculus,* by induction on d: need(d) is derivable. For a premise, need(d₀) ⊆ rest ∪ {active formulas}, where rest is need(d₀) without them; weaken to equality and use the rule. For ∀ and ind the usual condition is that a is not in rest nor in the principal A; this is Der. Then weaken from need(d) to Γ.
- *From the usual calculus to d:* for a usual step with side formulas Γ, induction gives need(d₀) ⊆ Γ ∪ {active formulas}; so rest ⊆ Γ, a is not in rest, and need(d) ⊆ Γ ∪ {principal formula}.
- A premise that does not contain its active formula is allowed; this is a hidden weakening and does no harm. It is what makes the counterexample possible.

*To look at in the module:* Der must demand that terms and formulas have no loose bound variable, and that the only constant is 0. The program checks neither. With constants for all numbers but no axioms S n = n+1 the language would not be the usual one.

## 3. The step lemma, case by case (with the repair)

N = need₁(d), d closed, Der₁(d). "Substitution lemma": need₁(d[a:=n]) ⊆ need₁(d)[a:=n] up to nf. (Only ⊆: literals may become false and drop out. It is enough everywhere.)

| Case | Verdict |
|---|---|
| axiom | right: a closed axiom has a true literal, and need₁ keeps it |
| ∧, ∨, ∃, ∀ | right. For ∀ only a is free in the premise |
| ind | right with 1 and 3. need₁(eₘ) ⊆ N′ ∪ {A(m)}, N′ the rests of the two premises: an element Y of need₁(d₁) is ¬A(a), or A(Sa), which becomes A(m+1) up to nf, or does not contain a. Degree: rank A ≤ dg(d) |
| R d₀, kind Cut on D | right: rank D < dg(d₀) gives rank D ≤ dg(d₀) − 1; ω^α # ω^β < ω^γ for α, β < γ |
| R d₀, else | right |
| cut, rd(d₀) not on C | right, also below ∀: C and d₁ are closed, so the cut adds no a, and the later a := n changes only the first tree. For kind Cut: rank D < dg(d₀) ≤ dg(d) |
| cut, C from an axiom | **wrong without 1**; right with it: ¬C is false, so not in need₁(d₁) |
| cut, both principal | right with 2: D is F(n) or one half, rank D < rank C ≤ dg(d); the trees are "cut C of the premise and the other side", with smaller ordinals because # is strictly monotone. C stays as a cut formula, and rank C ≤ dg(d) is all that is claimed. The kind of rd(d₁) cannot be Ax, because C is compound |
| end | right: need₁ = ∅ excludes Ax and the logical rules, dg = 0 excludes Cut |

**need₁ ⊆ need up to nf:** right, also with the repair. If X is in need₁(d₀) and not nf(A), it is nf(Y) with Y in need(d₀) and Y ≠ A. The condition on a passes over, because nf changes no free variable.

**Induction.** I found no step that needs more than Δ⁰₁ or Π⁰₁ induction. Π⁰₁: lemmas on substitution below quantifiers, where the number of the bound variable grows, and lemmas "for all assignments". The iteration of rd, the value of terms with ·, and the chain of n cuts are primitive recursions; the set of ordinals of the sequence is Δ⁰₁.

## 4. Computation

`scratch/falselit.py` uses the author's `proto.py` with inductions on arbitrary formulas and arbitrary premises (`falselit.log`):
- unchanged: the counterexample fails; about 23,000 random steps, 55 failures, all of the kind above (the numbers vary a little from run to run);
- with the repair: about 23,000 steps with R in front and 27,000 without (1,615 of kind Cut), no failure; principal formulas and witnesses were always closed.

## 5. Not done

Parts 2 and 3. In A's uncommitted draft of `GtzTrm` I looked at the first definitions only (labels, `ins`, `ev`, `num`, `Oc`) and saw nothing wrong; it was still changing, so this is no reading. For G7 I shall check: language and axioms given without reference to PAT; induction with parameters for all formulas; generalization with the right condition; the inclusion from the usual system into PAT.

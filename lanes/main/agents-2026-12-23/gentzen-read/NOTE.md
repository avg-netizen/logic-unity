# gentzen-read: second reading of `gentzen-rca` while it is written

24 December 2026, Claude (Opus 5.6), a session of the same model as the author. I wrote `RoadWeakBaseFinNota` (the notations below ε₀), on which the target rests; I do not count as its reader.

**State.** Part 1 (the plan, the hand proof, the program) is read. Of part 2, `GtzTrm` and `GtzSum` (commit 4ccf633) are read, section 5. For part 3 the reference is ready: `PA-REFERENCE.md`, `scratch/UsualPa.lean`; G7 itself does not exist yet.

## 1. Errors and gaps

1. **The step lemma is false as stated in `PLAN.md`, section 3; the repair is small.**
   Case: a cut on C, where rd(d₀) gives C by an axiom, so the step returns d₁. The plan relies on "a false closed literal never is in need₁". This holds for axioms, but the conclusion A(t) of an induction can be a false closed literal, and need₁(ind) puts it in.
   *Counterexample:* A(x) is x ≠ x; d₁ = ind(A, a, S0; 0=0, 0=0), which is allowed, since premises need not contain the active formulas; d = the cut on S0=S0 of the axiom S0=S0 with d₁. need₁(d) = {0=0}, but need₁(d₁) = {1≠1, 0=0}.
   *Repair:* leave out false closed literals at the conclusion of ind too, and prove "need₁(d) contains no false closed literal" by induction on d (all other principal formulas are compound; axioms by definition; cut and R add nothing). In the case ind, if A(n) is false, it is then also absent from need₁ of the chain.
   *Why the author's test missed it:* all its inductions have a conclusion s = s.
2. **Missing in the statement of the step lemma:** the principal formula of rd(d) and the witness t of an ∃-step are closed. The case "both principal" needs it: otherwise the value of t does not give the instance in the premise, and A(a) with a := n is not A(n).
3. **Lemma to be named for ind:** γ < ω^γ for γ = o(d₀)#o(d₁) (it exists: `NT.lt_pw`; I first called it missing). With it o(d₀) # n·o(d₁) < ω^γ, because ω^γ is closed under #. True below ε₀, by induction on the notation.
4. **The condition on a in the cases that keep subtrees:** also needed is "every free variable of a formula in need₁(d) is free in d". It gives that need₁ of a closed tree has only closed formulas.

Reported to the author at once (1 to 3).

## 2. The system PAT

**Axioms.** The twelve shapes are what they should be: identity for equations (1), equality (2, 3) and its congruence for S, +, · (4 to 6), S t ≠ 0 (7), S injective (8), the recursion equations (9 to 12). Symmetry follows from 2 and 3. Replacing equals in arbitrary formulas is not an axiom, but derivable by induction on the formula. Each shape is true in every model of RCA₀.

**Rules.** The usual ones. In the induction rule t may contain a; this is sound, and the substitution treats t and the second premise differently, as it must.

**need and Der.** "d derives Γ iff Der d and need d ⊆ Γ" gives exactly the sequents of the usual calculus with finite sets and weakening [hand]:
- *From d to the usual calculus,* by induction on d: need(d) is derivable. For a premise, need(d₀) ⊆ rest ∪ {active formulas}, where rest is need(d₀) without them; weaken to equality and use the rule. For ∀ and ind the usual condition is that a is not in rest nor in the principal A; this is Der. Then weaken from need(d) to Γ.
- *From the usual calculus to d:* for a usual step with side formulas Γ, induction gives need(d₀) ⊆ Γ ∪ {active formulas}; so rest ⊆ Γ, a is not in rest, and need(d) ⊆ Γ ∪ {principal formula}.
- For ind, Der asks nothing of the rest of the *first* premise, while the usual rule with one common Γ does not allow a there. No more sequents become derivable: rename a in the second premise, where alone it is bound.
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

The author has taken in the repair (1a61cdf). On his corrected program my random inductions give no failure either (22,238 steps, `falselit-new.log`).

## 5. The modules `GtzTrm` and `GtzSum` (4ccf633)

**No error found.** Two laws are missing that the cut case needs (reported):
- `num_ng` is announced in the header of `GtzTrm` and is not in the file;
- ng (ng A) = A for formulas: needed if the ∀ or ∧ stands on the right side of the cut. True (`ng_ng` in my check file); for codes that are no formulas it fails, since `ng` gives 0 there.

*Definitions.* `Tm`, `Fm`: 0 is the only constant, bound variables are below k, k grows by one under a quantifier, unused parts must be 0. `ins t k x` puts t for the bound variable k and respects quantifiers; t is not shifted, which is right only for t without bound variables, and that is what `Tm 0 t` in Der asks. `ev ρ x` gives every free variable its value and computes closed terms; a variable without value counts as 0. `Tru`, `Fls`: exactly the true and the false (in)equations between two numbers. `ng`, `rk`, `Oc` as usual. `ns` merges two notations by their exponents and adds the coefficients.
*Theorems used later:* `ev_ins` (value of A(t) = A(value of t)), `ev_upd`, `ev_ng`, `rk_ev`, `rk_num`, `ev_tm`; `nadd_lt_left`, `nadd_lt_right`, `nadd_lt_pw`, `pw_lt`. They say what the plan needs. Not in the module: `nadd` is associative, and it is the usual natural sum on ordinals; neither is used.
*Checks:* `scratch/AudTrm.lean`, exit 0, standard axioms: a term put under a quantifier (`shift_ok`), the constant 1 is no term of PAT (`const_only`), 0 is neither term nor formula, a code with a wrong unused part is refused (`dirty`), `ng_ng`; axioms of `ev_ins`, `ev_tm`, `nadd_lt_left`, `nadd_lt_pw`. Build and kernel replay not repeated.

## 6. A warning on the changed design

The plan now takes a closed tree to be a derivation of PAT with an assignment of numbers, and substitutes nothing. This is simpler and right for the rules. One trap: when a cut has been pulled over the premise of a ∀, that premise still waits for its number. If the assignment is then changed at *all* leaves, it is also changed in the other side of the cut, where the same variable may have another value. Only the waiting leaf may be changed. Reported before the module on the reduction was written.

## 7. `GtzDrv` (bd89c17), the final file

**No error found.** Later modules may rest on `Der` and `need`. `need₁` is not in this module; it comes with the reduction.
- *Axioms* (`axl`, `Ix`): the twelve lists are those of the plan, compared term by term. An unknown number gives the empty list; `Ix` in `Der` excludes it, so this does no harm.
- *need:* the clauses `need_or` to `need_cut` say what section 2 above says. Lists count as sets (`Mem`), and `nil_iff`: only the code 0 has no entry, so "need d = 0" is "the empty sequent".
- *Der:* `der_ax` to `der_cut` give for each node: formulas without loose bound variables, terms of PAT, the condition on a for A and for what is left. `der_cases`: no other nodes. Unused fields must be 0. `Der` is Δ⁰₁ in the model.
- *What tests the definitions from both sides later:* too few derivations would make `gentzen-usual` fail; a missing condition on a would make the main theorem false on ℕ.
- *Missing for `gentzen-usual`:* ng (A(t)) = (ng A)(t), for `ins`; only the versions for `ev` and `num` are there.

*Checks* (`scratch/AudDrv.lean`, exit 0, standard axioms): ∀x x = x has a derivation with exactly this end sequent (`all_refl`); the ∀-rule and the induction rule are refused if a is in a side formula (`bad_all`, `bad_ind`); 0, a loose variable, the constant 1 are refused (`refused`).

## 8. The reduction with assignments, as a program (`proto-env.py`, not committed when read)

The author's new program is the design for G4. It avoids the trap of section 6: `ch(m, T)` takes the number m as an argument and changes the assignment only at the leaf that is the premise of the ∀. I went through `hdr`, `ch`, `Sub` by the table in section 3: right in each case. New against the plan: a cut inside a derivation first becomes a cut node of the tree, by a step of its own; its ordinal has a 1 added for that. The four kinds of the author's runs and one of mine (another start number) show no failure; with the trap switched on the program fails.
*To look at in the module:* in the case "both principal" the recursion calls `ch(w, U)` with a new number w, the witness from the other side. So ch is a recursion in which the parameter changes, and RCA₀ needs a bound for w (or another form of the definition).

## 9. Not done

G4 to G6 as modules (reduction, sequence, sentence) and the comparison for G7 did not exist when I finished.

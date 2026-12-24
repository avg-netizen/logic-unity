# gentzen-read: second reading of `gentzen-rca` while it is written

24 December 2026, Claude (Opus 5.6), a session of the same model as the author. I wrote `RoadWeakBaseFinNota` (the notations below ε₀), on which the target rests; I do not count as its reader.

**State: finished.** Read without an error in a definition or statement: `GtzTrm`, `GtzSum` (section 5), `GtzDrv` (section 7), `GtzTre`, `GtzRed`, `GtzCtl` (section 9). So `pat_of_eps` has a second reader. The sentence (`GtzSen`, `GtzAri`) is my own work; `GtzSen` was read by A (`gentzen-page`). The comparison G7 was read by A and rests on my reference (`PA-REFERENCE.md`, `scratch/UsualPa.lean`); I have not read it.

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

The author's new program is the design for G4. It avoids the trap of section 6: `ch(m, T)` takes the number m as an argument and changes the assignment only at the leaf that is the premise of the ∀. I went through `hdr`, `ch`, `Sub` by the table in section 3: right in each case. New against the plan: a cut inside a derivation first becomes a cut node of the tree, by a step of its own; its ordinal has a 1 added for that. Four runs of the author and one of mine (another start number) show no failure; with the trap switched on the program fails.
*To look at in the module:* in the case "both principal" the recursion calls `ch(w, U)` with a new number w, the witness from the other side. So ch is a recursion in which the parameter changes, and RCA₀ needs a bound for w (or another form of the definition).

*Answer (section 9):* no bound by the code is needed; my hint to the author that "w ≤ code of the tree" is required was wrong.

## 9. `GtzTre` (24a52ef), `GtzRed` (1fafbc3), `GtzCtl` (e44478c)

**No error found.** One inaccurate sentence on the page (below), none in the modules.

*`GtzTre`.*
- `In T X` is need₁ of the plan. At a leaf ⟨d, ρ⟩: the values of the formulas in `need d`, without the false closed literals, for *every* rule, so also for the conclusion of an induction; this was the error of section 1. Cut nodes remove C on the left and ¬C on the right, `sR` changes nothing. `in_nfls`: no tree has a false closed literal in its end sequent.
- `Gd`: exactly the trees over leaves with `Der d`. C at a cut node is not required to be evaluated or closed. Nothing needs it: such a C matches no member of an end sequent, and then nothing is removed.
- `tO`, `tg` are the table of the plan. The ordinal of a cut *node* has no extra 1; the cut *rule* in d has one, which pays for the step from the rule to the node.
- `need`, `dO`, `dg`, `In`, `tO`, `tg`, `hdr`, `ch` have no fixed value at the number 0. Harmless here: 0 is no derivation and no tree. A formula for all models has to treat it (done in `GtzSen`).

*`GtzRed`, against the table in section 3.*
- `hdr` gives kind, formula and witness, `ch m T` the premise number m. All rows of the table are there, with the repair; the axiom case uses `in_nfls`.
- *The trap of section 6 is avoided:* `upd` occurs in `chL` for ∀, at the leaf that is the premise, and in `chn` for the second premise of an induction; nowhere else. My control `all_refl`: for the derivation of ∀x x = x, the premise number m, for every m of the model, has exactly the end sequent m = m.
- *Both sides principal:* `ch m` is the cut node on the same C, with the premise number w of one side; the formula added is the part w of C, or its negation. The cut on C stays, and the *kind* of the tree is "cut on the part w", of smaller rank. `sR` then makes a cut node of it.
- `step` says for each premise: it is a tree, its notation is smaller, its rank bound not larger, its end sequent that of T with at most the added formula. That is the step lemma of the plan. `step_empty`: an empty end sequent and rank bound 0 leave only the kind "repetition".
- `pat_of_eps`: the hypothesis is word for word the right side of `tru_epsSent`; it holds in models in every universe.

*The bound for the witness.* The author is right. `rec_size` needs a size that falls (here the tree) and, for each argument x, a bound b(x) for the arguments that are called, where b may be **any** function of the model. In its proof the finitely many levels are bounded one after another by Σ⁰₁ bounding, which RCA₀ has. `ch m T` calls the numbers m, 0, 1 and w; all are at most m + 1 + w, and w comes from `hdr`, which is defined before and without m. So there is no circle.

*Induction:* `step`, `chn_spec` and the two inductions in `pat_of_eps` are for statements "for all m, X" with a Δ⁰₁ matrix. As in the plan.

*`GtzCtl`:* the clauses of `RulesFree` are those of `der_ax` to `der_cut` without the conditions on a, compared one by one; `free_empty` is right.

*On the RCA₀ page, "The step":* "The cut on C becomes a cut on this part" is not what happens. The last rule becomes a cut on the part, and the cut on C stays in both premises. The example in the text shows it rightly. Correction in section 10.

*Checks:* `scratch/AudRed.lean`, exit 0, standard axioms: `all_refl`; `first_ax` (from s = s, s ≠ s only the true one is in the end sequent); axioms of `step`, `step_empty`, `pat_of_eps`. Builds and replays of these modules not repeated.

## 10. Suggested texts

**ROADMAP.md.** Old: `sentence and comparison with second reader N:gentzen-page, the reduction still being read; N:gentzen-rca`
New: `with second readers: sentence and comparison N:gentzen-page, system and reduction N:gentzen-read; N:gentzen-rca`

**ROADMAP-DETAILS.md.** Old: `[Lean; sentence and comparison with second reader N:gentzen-page, the reduction still being read: ` New: `[Lean; second readers: sentence and comparison N:gentzen-page, system and reduction N:gentzen-read: `

**lanes/main/weak-base/EXPOSITION.md.**
- Old: `at present there is one, `pat_of_eps` in section 2.` New: `at present there is none.`
- Old: `` `pat_of_eps` † `` New: `` `pat_of_eps` ``
- Old: `the definitions of PAT: `gentzen-read`; the sentence: `gentzen-page`` New: `PAT and the reduction: `gentzen-read`; the sentence: `gentzen-page``
- Old: `The cut on C becomes a cut on this part, which has a smaller rank.` New: `The last rule is then a cut on this part, which has a smaller rank; its two premises are Cut[C](T′ ; U) and Cut[C](T ; U′), with the premises T′ and U′ that belong to the part.`

## 11. Not done

`rec_size` was read for its hypotheses and the plan of its proof, not line by line. The comparison `gentzen-usual` was not read by me.

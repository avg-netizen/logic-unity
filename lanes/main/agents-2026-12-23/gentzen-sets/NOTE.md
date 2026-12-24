# gentzen-sets: a system with set variables below the canonical codes, paper test

24 December 2026, Claude (Opus 5.6), subagent.

**Verdict: it works on paper.** The critical case goes through, also with nested assignments and under the node E. Each step lowers the ordinal, and Π⁰₁ induction (in RCA₀ the same as Σ⁰₁) is enough. I found no step that RCA₀ does not carry.

## 0. Weak or missing
1. **Nothing here is proved in Lean**, and nobody else has read the proof. It is [hand]; the program is [computation].
2. **Almost nothing of `RoadWeakBaseGtz*` carries over unchanged.** The labels of terms and formulas, the rank and the notations are fixed inside those modules. The proofs serve as a model; most text must be written again (section 5).
3. One lemma of the Lean version for PAT becomes **false**: `rk_ev`, "an assignment does not change the rank". With a set term for Y the rank of 0 ∈ Y can rise from 1 to any number (example in `scratch/examples.out`: 1 to 19). The proof below therefore never states a finite rank bound for a derivation.
4. The system S (section 1) has terms {x : A}. That the usual form, without such terms, goes into S is a sketch only (end of section 1).
5. The program left out 8,651 branches whose ordinal was too long to write. The empty end sequent was not tested: the rules are true on ℕ [hand], so no tree has it.
6. The method (cuts on set quantifiers lie at rank ω and above; one epsilon step lowers ω to 0) is known in the literature *(from memory, not checked)*. No novelty is claimed. Nothing is said on strength.

## 1. The system S
*Language:* that of PAT, with set variables, t ∈ X, t ∉ X, ∀X, ∃X, and set terms {x : A} for A **without set quantifiers**. A may have free number and set variables, other set terms, and number variables bound outside.
*Rules:* those of PAT for all formulas (also cut and induction), and
* axiom: s ≠ t, s ∉ X, t ∈ X, for any set term or set variable X;
* A(t) gives t ∈ {x : A}; ¬A(t) gives t ∉ {x : A};
* F(T) gives ∃X F, for a set term or variable T; F(Y) gives ∀X F, if Y occurs neither in F nor in the rest. (The same condition, for the number variable, in the rule for ∀x and in the induction. "Nor in F" was missing in the first version of this text; the program had it. Found by the second reader.)

*Comprehension:* ∃X∀x(x ∈ X ↔ A(x)) has a derivation, with witness {x : A} (made and checked by the program for random A, `comp_cut`). *C, ¬C* has a derivation for every formula C. So a derivation in the usual form, with comprehension as axioms and ∀X instantiated by variables only, goes into S [sketch].

*Set terms are kept as terms.* E's version replaces X by A inside F and would have to rename bound variables. With the two rules for t ∈ {x : A} the replacement is only "a closed term for a variable", as for numbers.

## 2. The reduction
**Values.** An assignment gives each free number variable a number and each free set variable a *value*: a closed {x : B}, B without set quantifiers and without free variables. ev(T) for a set term T is then again a value. This is all there is to nesting: a value holds no variables, so a later change of the assignment cannot touch it. A value is also *evaluated*: its closed terms are constants. An entry that is no value counts as {x : 0 ≠ 0}; numbers and sets have separate keys. So every assignment is allowed and no side condition is needed.

**Two ranks.** h(C) = 0 if C has no set quantifier; h(∀X F) = h(F)+1; for the other connectives h = 0 if the parts have 0, else the maximum plus 1. *An assignment and an instance by a value do not change h.* For h(C) = 0 and C closed: n(C) = the usual rank, with n(t ∈ {x:B}) = n(B)+1.

**Trees.**
* *Upper trees:* ⟨d⟩ρ (a derivation with an assignment); Cut[C](T;U); R(T); and two new ones, for closed C with h(C) = 0: Id(C), with end sequent C, ¬C; and Id(C; m), its premise, with end sequent C_m, ¬C. (C_m: the part or instance number m; for t ∈ {x:B} it is B(t).) Rank bound: h of the cut and induction formulas; R lowers it by 1.
* *Lower trees:* E(T) for an upper tree with bound 0; R; Cut[C] with h(C) = 0. Rank bound: 0 at E(T); n(C) at cuts; R lowers it by 1.

**Ordinals.** w(α) = φ(0, α+1), e(α) = φ(1, α+1). The "+1" keeps the argument away from fixed points, so these are always normal forms; no bound below ε₀ is needed anywhere.
Axioms: 1, but **the axiom with X: ω**. Logical rules and cut in a derivation: sum of the premises plus 1. Induction: w(α#β). Cut[C]: α#β. R: w(α). E: e(α). Id(C): 2n(C)+1. Id(C; m): 2n(C).

**Steps** (new ones only; the rest as for PAT):
* ⟨d⟩, d the axiom with X: if the values of s and t differ, it is an axiom; otherwise Rep to Id(k ∈ B).
* ∀X F in ⟨d⟩ρ: premise number m = ⟨d₀⟩ρ[Y := m]. ∃X F: the witness is ev(T).
* **Critical cut**, C = ∀X F: the ∃-side names a value B. Result: Cut on F(B), with Cut[C](T_B; U) and Cut[C](T; U′).
* **E over a critical cut on D** (h(D) = 0, n = n(D)): Rep to Rⁿ(Cut[D](E(T₀); E(T₁))).

**Start:** for d with bound k: E(R^k⟨d⟩). It is a lower tree with bound 0.

## 3. The step lemma [hand]
For each premise T′ of T: T′ is a tree of the same sort; its end sequent is in that of T plus the formula the rule adds; o(T′) < o(T); the bound does not rise. For a critical cut on D: in an upper tree h(D) ≤ bound − 1 (cut off at 0); in a lower tree h(D) = 0 and n(D) < bound. No end sequent holds a false closed literal; all its formulas are closed. *Hence a lower tree with bound 0 and empty end sequent has a next one, with smaller ordinal.*

*The places that could fail:*
1. **Critical cut, ordinal.** T_B has the same derivation part d₀ as the ∀-rule, only another assignment, and o(⟨d₀⟩ρ) does not depend on ρ. So o(T_B) < o(T), and # is strictly monotone. The size of B enters later, when the axiom with X is reached: then ω goes to 2n+1. With 1 in place of ω this step is false (deliberate error `axs1`).
2. **Critical cut, rank.** h(F(B)) = h(F) = h(C) − 1. If h(F) = 0, F(B) has h = 0; its finite rank is not bounded before, but no bound for it is claimed in an upper tree.
3. **Under E.** T₀, T₁ have ordinals α, β < γ. ε_{γ+1} is closed under # and x ↦ ω^{x+1} and lies above e(α), e(β). So n steps w stay below e(γ), for every n (Δ⁰₁ induction on n). Rⁿ lowers the bound from n to 0.
4. **The trap of last time:** the new value goes only to the leaf that is the premise; the other side may use the same variable with another value. The cut formula is stored evaluated, so it does not change. In the ∀X-rule Y is not in the rest, so ev of the rest is unchanged. With the value at every leaf the test fails at once (`leaves`).
5. **Substitution:** ev_ρ(F(T)) = ev_ρ(F)(ev_ρ T) and ev_{ρ[Y:=B]}(F(Y)) = ev_ρ(F)(B). T and B are closed under binders, so nothing is lifted.
6. **Id:** n(C_m) ≤ n(C) − 1, so 2n(C_m)+1 < 2n(C) < 2n(C)+1 < ω.
7. **Induction with set quantifiers:** the cuts have formulas A(i) with the same h. The chain has an ordinal below w(α#β), since γ < φ(0, γ+1) for every γ.
8. **Comprehension with set quantifiers in A** is excluded; allowed, claim 2 fails (`impred`).

*Induction used:* all functions are primitive recursive. The step lemma is "for all m and X, a decidable statement on T", by induction on T: Π⁰₁. B ranges over codes, so no quantifier over sets of the model enters. The sequence of trees is a function of the model; the hypothesis is used once.
*Ordinals:* all lie below φ(1, ε₀) (checked at each step by the program). For the implication it is enough that they are notations with first argument 0, which `nd_gam_prv` covers.

## 4. The program
`scratch/sets.py` (the reduction), `tests.py` (random derivations), `examples.py` (derivations by hand).
* 14 runs, 42,000 random derivations, 2,405,080 steps; 46,112 critical cuts on a set quantifier seen, 24,699 of them directly under E, 26,672 with a set term that contains membership; at 8,110 steps the variable of a ∀-rule had several values in the tree. 8,651 branches were left out because the ordinal was too long. Checked at each step: everything in the step lemma, normal form, bound φ(1, ε₀). No failure.
* The random derivations hold cuts on ∀X F(X) against instances, comprehension against uses of it, induction on formulas with set quantifiers, and few variables, so that they collide.
* Built to break it: nested sets by induction on "some set has n as a member" (witness nested n deep; found for n = 1 to 4, also after one more cut for n = 1 to 3); the induction axiom for sets at a set term; a cut on 0 ∈ Y with a set term of rank 18 for Y. All end in a true axiom.
* Six deliberate errors all make the test fail (`errors.out`): the axiom with X at 1; w in place of e; one R too few under E; the value at every leaf; the witness without its assignment; set quantifiers in set terms.

## 5. For Lean, if wanted
| | Module | Content | Lines (estimate) |
|---|---|---|---|
| S1 | terms, formulas | set terms, four new formula shapes, two depths of binders, ev, instances, negation, h, n; laws | 850 |
| S2 | sums | natural sum, w, e on the notations of `RoadWeakBaseLopNot`; monotone, closed below w(γ) and e(γ) | 250 |
| S3 | derivations | need, Der with twelve rules | 330 |
| S4 | trees | upper and lower trees, end sequent, ordinal, both bounds, Id | 350 |
| S5 | reduction | header, premises, step lemma for upper and for lower trees, the sequence, controls | 950 |
| S6 | sentences | `Der`, need as formulas; the implication from `ndSent` through `nd_gam_prv` | 400 |
| | | **the implication for S** | **about 3,100** |
| S7 | usual form | Hilbert system with comprehension as axioms goes into S | 1,300 |
| S8 | on ℕ | each derived sequent is true for all subsets of ℕ | 600 |

Without S7 a page may only say "the system S". *My time* for S1–S6, by comparison with `gentzen-rca` (about 1,900 lines, 42 minutes): 70 to 100 minutes; S7 and S8 again about as long.

*Unchanged and importable:* from `GtzTrm`: `L`, `nd`, `p1`, `p2`, `upd`, `get`, `rel_ex`; from `GtzDrv`: lists (`Mem`, `app`, `rem`, `list_ind`) and the node `dn`; from `GtzRed`: `tri`, `Hit`, `rec_call`, `iter_ex`; `cV`, `NFV`, `Z1`, `gam_lin`, `eq_of_cV` and `nd_gam_prv` from `Lop*`.
*To write again after the old model:* the rest of `Trm` (`Bin`, `Qu`, `Lf` are fixed lists of labels), `Sum` (it is for notations below ε₀), `Drv`, `Tre`, `Red`, `Sen`, `Hil*`, `Std*`.
*Changed statements:* `rk_ev` falls away; `StH` says "rank ≤ bound − 1" for upper trees; the step for R and Cut is needed twice, once for each rank.
*Largest risk:* S1 (two depths of binders, set terms inside terms), as before; not the ordinals.
*First step with an early stop:* S1 up to the two substitution laws of point 5. If it passes 1,200 lines, stop.

# gentzen-sets: systems with set variables below the canonical codes

24 December 2026, Claude (Opus 5.6), subagent.

**Result [Lean]:** RCA₀ derives: if no sequence of canonical codes descends, then
* the system S (section 1) has no derivation of the empty sequent (`nd_s_prv : Prv RCA (ndSent ⟹ sSent)`);
* the usual system with set variables, with comprehension as axioms and without set terms (section 6), does not derive ⊥ (`nd_u2_prv : Prv RCA (ndSent ⟹ u2Sent)`).

Both sentences are also true on ℕ (`sSent_nat`, `u2Sent_nat`).

## 0. Weak or missing
1. **No second reader has seen the Lean text.** The paper proof (sections 1 to 3) has one (`gentzen-sets-read/NOTE.md`): right, after two corrections to the definitions, which are in the text below. Reader and author are the same model.
2. **The usual system is given on codes only** (`HDer`, `fml`). A comparison with a system written down apart from the codes, as `pa_iff` gives it for the usual Peano arithmetic, is missing. What a reader can check: one clause for each formula sign, axiom and rule, and that all it derives is true for all sets of numbers.
3. That S derives no more than the usual system is not proved and not claimed.
4. The usual system has comprehension only for formulas **without quantifiers over sets**. With such quantifiers in A the method fails (section 3, point 8).
5. In the usual system ∀X is instantiated by set variables only, and = is between numbers only.
6. The method (cuts on set quantifiers lie at rank ω and above; one epsilon step lowers ω to 0) is known in the literature *(from memory, not checked)*. No novelty is claimed. **Nothing is said on the strength of S, of the usual system or of RCA₀.**
7. The program of section 4 left out 8,651 branches whose ordinal was too long to write. It is not used in the Lean proof.

## 1. The system S
*Language:* that of PAT, with set variables, t ∈ X, t ∉ X, ∀X, ∃X, and set terms {x : A} for A **without set quantifiers**. A may have free number and set variables, other set terms, and number variables bound outside.
*Rules:* those of PAT for all formulas (also cut and induction), and
* axiom: s ≠ t, s ∉ X, t ∈ X, for any set term or set variable X;
* A(t) gives t ∈ {x : A}; ¬A(t) gives t ∉ {x : A};
* F(T) gives ∃X F, for a set term or variable T; F(Y) gives ∀X F, if Y occurs neither in F nor in the rest. (The same condition, for the number variable, in the rule for ∀x and in the induction. "Nor in F" was missing in the first version of this text; the program had it. Found by the second reader.)

*Comprehension:* ∃X∀x(x ∈ X ↔ A(x)) has a derivation, with witness {x : A} (made and checked by the program for random A, `comp_cut`). *C, ¬C* has a derivation for every formula C. So a derivation in the usual form, with comprehension as axioms and ∀X instantiated by variables only, goes into S [Lean, section 6].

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

## 5. The Lean modules
All in `lean/LogicUnity/CrossRepo/`, 4,833 lines. Up to `Sen`: the implication for S.
| Module `RoadWeakBaseGts…` | Lines | Content |
|---|---|---|
| `Trm`, `Fml` | 921 | terms, formulas with two sorts of bound variables, set terms, values, the two laws of substitution (`ev_ins`, `ev_upd`), the two ranks |
| `Sum` | 364 | natural sum, w and e on the notations of `RoadWeakBaseLopNot` |
| `Drv` | 167 | the rules (`Der`) and the end sequent (`need`) |
| `Tre`, `Red` | 1,125 | upper and lower trees, the reduction; `s_of_gam`: in every model of RCA₀ |
| `Sen` | 286 | `sSent`; `nd_s_prv`, `gam_s_prv`; control `looseSSent_not` |
| `Dv` | 656 | derived rules; `idn_fm`: S derives A, ¬A for every formula code A |
| `HilFm`, `HilDrv` | 744 | the usual system on codes; `hder_der`, `hder_bot`: its derivations go into S |
| `HilSen` | 85 | `u2Sent`; `s_u2_prv`, `gam_u2_prv`, `nd_u2_prv`; controls `comp_prv`, `comp_not` |
| `Std` | 485 | on ℕ: `der_true`, `hder_true`, `sSent_nat`, `u2Sent_nat`, `not_one` |

*Control for S:* without the condition on the variable, in the rule for ∀X only, the same construction gives a sentence that RCA₀ refutes (`looseSSent_not`).
*Checks:* official build; axioms `propext`, `Classical.choice`, `Quot.sound` for 23 statements; kernel replay of all twelve modules; no `sorry`. The proofs of the 17 main statements use no module of the list of Gemini's modules (`scratch-lean/Uses.lean`). A first version of `sSent_nat` did, through `phiSent_nat`, which rests on `RnRespectingForestWQO`; now it comes from `der_true`.

## 6. The usual system [Lean, `HDer` in `RoadWeakBaseGtsHilDrv`]
*Formulas* (`Hf`): from ⊥, s = t, t ∈ Y (Y a set variable) by →, ∀x, ∀X. ¬, ∧, ↔ are written with → and ⊥. No set terms.
*Axioms and rules*, with Kleene's numbers as in `UsualPa.PA`:
* 1a, 1b, 8, modus ponens; ∀xA → A(t), and from C → A(a) to C → ∀xA; the arithmetical axioms 14–21;
* **induction for every formula, also with quantifiers over sets**, parameters of both sorts allowed;
* ∀X F(X) → F(Y), and from C → F(Y) to C → ∀X F(X), Y not free in C or F;
* s = t → (s ∈ Y → t ∈ Y);
* **comprehension ¬∀X¬∀x(x ∈ X ↔ A(x)) for every A in which no quantifier over sets occurs**, parameters of both sorts allowed, X not in A.

*Truth* (`Th` in `RoadWeakBaseGtsStd`): own clauses for the usual formulas, with ∀X over all subsets of ℕ; `th_cax`: the comprehension axiom is true iff some set has as members exactly the numbers with A.

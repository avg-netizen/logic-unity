# gentzen-sets-read: second reading of the paper proof in `gentzen-sets/NOTE.md`, sections 1 to 3

24 December 2026, Claude (Opus 5.6), subagent. Read: the version of commit b9e19c0.

**Verdict: right, after two corrections to the definitions.** The step lemma holds [hand], and I found no false step in the reduction. Two definitions were too weak as written. Read literally, the first makes S contradictory and the second makes the step lemma false. A's program had both right, and A has corrected the text. Nothing is said on strength.

## 0. Weak or missing
1. This is a reading by hand and a program, no Lean. Reader and author are the same model.
2. The program is my own, written from sections 1–3 before I looked at A's. It follows the same reduction, so it tests the steps, not the choice of the method.
3. It left out 26,255 branches whose ordinal was longer than 4,000 terms. The rest of those runs ended in a true axiom.
4. The way from the usual system to S is checked rule by rule (section 3), but not written as a proof on codes.

## 1. The two corrections
**(a) The rule for ∀X.** The text asked only that Y is not in the rest. It must also not be in F. Otherwise 0∈Y ∨ 0∉Y gives ∀X(0∈X ∨ 0∉Y). With X := {x : x≠x}, then ∀Y and Y := {x : x=x}, S derives the empty sequent (`special.py lit`; the reduction fails there at the end sequent). The same clause belongs to ∀x and to induction.

**(b) Values.** The text asked only for a closed {x : B}. It must also be *evaluated* (closed terms are constants), or be normalised when it is read. The step lemma speaks of all premises m, so also of m = {x : 0+0 = x}. If the instance by a number evaluates terms (as `num` does in `GtzTrm`) and the look-up does not, ev_{ρ[a:=k]}(A(a)) and the instance k of ev_ρ(A) differ, and the end sequent of the premise is wrong (mode `raw`). The witnesses that the reduction itself uses are ev(T), so they are evaluated.

*A related trap, not an error of the text:* numbers and sets need separate keys in the assignment. With a common key, ρ[Y:=B] also changes a number (mode `oneindex` fails). According to A, the Lean definitions have (b) and separate keys, and the rules will have (a); I have not read those files.

## 2. The points asked about
| Point | Result |
|---|---|
| Critical cut on ∀X F, ordinal independent of the assignment | Right. A value enters only at a leaf ⟨d⟩ρ, and o(⟨d⟩ρ) = o(d). Through R, Cut, E the premise number is passed down unchanged. Id has h = 0, so it never has ∀X F as principal formula |
| Id(C), Id(C; m) | Right. Here the ordinal depends on the stored C, but not on m. n(C_m) ≤ n(C)−1 for each m, since an instance by a number does not change n. A literal has n = 0, but there Id is an axiom; k ∈ {x:B} has n ≥ 1 |
| Axiom with X at ω | Right: 2n+1 < ω for every n of the model. ω is needed, because the value is not known when the ordinal is given |
| Ranks h and n, hidden bound on n | None. Upper trees claim only h(D) ≤ bound − 1, cut off at 0. With h(C) ≥ 1 every part has h ≤ h(C) − 1; with h(C) = 0 every part has 0. n is first used at E, for one given D |
| E over a critical cut, n copies of R | Right. D is the formula of the last rule of T, computed from T, and n(D) is a recursion on its code; so n is known before the step, and Rⁿ is a recursion on n. For all n: Rⁿ(…) stays below e(γ), by Δ⁰₁ induction from x < e(γ) ⇒ φ(0, x+1) < e(γ) |
| The same with n = 0 | Right. The cut is then on a number literal and the bound is 0. Such a cut is never critical (the true side is an axiom, the false literal is in no end sequent). 2,554 cases seen |
| Induction with set quantifiers | Right. All cuts A(i) have the h of A; the set variables of A keep their values. α#β#…#β < ω^{γ+1} for γ = α#β |
| Y free in the rest | Right with (a). The other side of the cut may use Y with another value: the cut formula is stored evaluated |
| Number variables bound outside a set term | Right. When a rule is applied, the outer variable is already a free variable or a number, so T has no loose bound variable. Inside F the replacement goes below {x : …} and needs no lifting. Tested with ∀y∃X∀x(x∈X ↔ x+y even), with two instances for y |
| Π⁰₁ induction | Enough. For the premise of a critical cut the hypothesis is used at another number (the witness), so "for all m" is needed; the matrix is decidable. No quantifier over sets of the model occurs. Bound, normal form and n steps of R are Δ⁰₁ |
| Normal forms, `nd_gam_prv` | Right. The notations are φ(0,0,c) and φ(0,1,c) with sums, so `Z1` holds. `NFV` asks that the arguments are below the term; for c = α+1 and c = 0, 1 this always holds. e(α) < φ(1, ε₀) for the ordinals α at the start, and later steps only go down |

## 3. The usual system
It goes into S as sketched. The form tested has only →, ⊥, ∀x, ∀X, as in `GtzStdRef`, with ∃ and ↔ written out. Derived in S for 3,000 random choices each, then reduced without failure (`usual.py`):
* comprehension ¬∀X¬∀x(x∈X ↔ A(x)), with witness {x : A};
* ∀X F → F(Y);
* s = t → (s∈Y → t∈Y);
* the step from C → F(V) to C → ∀X F.

Two things to say when it is stated: X does not occur in A, and the third formula must be among the axioms, since the system for numbers has no counterpart. The sets in the usual system are variables only; set terms appear only as witnesses for comprehension.

## 4. For Lean
* Id(C; m) needs an orientation: for a disjunctive C the first rule is that of ¬C, so Id(C) = Id(¬C) there. The text gives only one direction. `Gd (Id C)` must say: closed, evaluated, h = 0.
* The negative side of t ∈ {x:A} has the part ¬A(t), not A(t).
* The notations have no coefficients, so 2n+1 is a list of 2n+1 ones. This needs its own recursion, with "below ω" and "strictly increasing" by Δ⁰₀ induction.
* New laws for (b): a value is unchanged by `num`, `ev` and by the instance for a set variable; and the instances for a number and for a set variable commute.
* E is allowed only over bound 0; that the bound does not rise is therefore part of "is a tree" for the premise.

## 5. The program
`scratch/own.py` (syntax, ordinals, trees, step with all checks), `run.py` (random derivations), `special.py`, `usual.py`.
* Seeds 11–16: 36,000 derivations, 2,267,805 steps, 23,969 critical cuts on a set quantifier, 22,868 steps of E over a critical cut (n up to 30), 81,745 branches down to a true axiom. No failure.
* Six deliberate errors all fail (`errors.out`): axiom with X at 1, w for e, one R too few, (a), (b), a common key for numbers and sets.
* Orders: 200,000 random triples; w, e, # strictly increasing, and e(γ) closed under # and w. No failure (`special.out`).

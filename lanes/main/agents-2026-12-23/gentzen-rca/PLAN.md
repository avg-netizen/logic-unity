# gentzen-rca: plan (stage a), written before the Lean part

24 December 2026, Claude (Opus 5.6), subagent.

**Target.** RCA₀ derives: if no sequence of notations below ε₀ descends, the system PAT (section 1) has no derivation of the empty sequent. With `nd_eps_prv` the same from the canonical codes.

**Main decision.** I propose not to port `PaUseGentzenDescent` (3,239 lines), but to use a shorter reduction with the same ordinals. No step was found that RCA₀ does not carry.

## Corrections after the second reading (E, `gentzen-read/NOTE.md`, 5a03f39)
* **The step lemma below was false in one case**, as first written: a cut on C, with C from an axiom and ¬C the false closed conclusion of an *induction*. need₁ left out false closed literals only at axioms. Repair: need₁ leaves them out at every node; lemma: *need₁(d) contains no false closed literal*. The first test did not find this, because all its inductions had true conclusions; it now also makes inductions on arbitrary formulas.
* The step lemma also says: the principal formula and the witness of an ∃-step are closed; every free variable of a formula in need₁(d) is free in d. For induction it uses γ < ω^γ.
* Der demands that no bound variable is loose and that 0 is the only constant. The program checks neither.
* *Change in the Lean version:* no substitution into derivations. A closed tree is a derivation of PAT together with an assignment of numbers to its free variables; the formulas are evaluated under the assignment. need₁ of such a leaf = the values of the formulas in need(d), without the false closed literals. So Der₁ is not needed as a second notion, and closedness holds by construction.
* *The reduction in Lean* is not one function that returns trees, but two: `hdr T` (kind, formula, witness) and `ch m T` (the premise number m, with the number as an argument). For ∀ only the leaf that is this premise gets the value m for a. If every leaf got it, the lemma would be false: a cut can be pulled over a ∀ whose other side uses the same variable with another value (E's warning). Test in this form: `scratch/proto-env.py`, `proto-env.out`: 73,549 steps, 3,228 of them cuts, no failure; with the value at every leaf the test fails at once.
* Status: G1 to G5 are done in Lean (`NOTE.md`). G6 was given to E, G7 to B. The sentence "nothing here is proved in Lean" in section 0 is the state of the plan.

## 0. Open or weak
1. Nothing here is proved in Lean. The step lemma (section 3) is proved by hand, by cases, and tested by a program on 18,823 random steps.
2. That PAT is Peano arithmetic is a statement of its own. The sentence is about PAT as written; module G7 below ties it to the usual axioms on ℕ.
3. The idea (a derivation is read as a name for an infinitary one, with a node that lowers the cut rank) is known; I recall it from Buchholz's work on Gentzen's proof *(from memory, not checked)*. No novelty is claimed.
4. The largest risk is the bookkeeping of substitution and of "the same up to values of closed terms" (G1, G2), not the ordinals.

## 1. The system PAT
**Language.** Terms: 0, free variables a₀, a₁, …, bound variables (de Bruijn), S, +, ·. Formulas: s = t, s ≠ t, ∧, ∨, ∀, ∃. Negation is an operation that swaps the pairs. Free and bound variables are different kinds, so substitution never has to rename.

**Axioms**, twelve shapes with terms s, t, u, v; each is a finite list of literals:
| | | | |
|---|---|---|---|
| 1 | s=t, s≠t | 7 | Ss≠0 |
| 2 | t=t | 8 | Ss≠St, s=t |
| 3 | s≠t, s≠u, t=u | 9 | t+0=t |
| 4 | s≠t, Ss=St | 10 | t+Su=S(t+u) |
| 5 | s≠t, u≠v, s+u=t+v | 11 | t·0=0 |
| 6 | s≠t, u≠v, s·u=t·v | 12 | t·Su=t·u+t |

**Rules** (Γ a finite set of formulas; the principal formula may stay in Γ):
A or B gives A∨B; A and B give A∧B; A(t) gives ∃xA; A(a) gives ∀xA; A(0) and "¬A(a), A(Sa)" give A(t) (induction, for all formulas); C and ¬C give the cut. In the rules with a: a does not occur in A or in the rest of the sequent.

**Derivations as codes.** A derivation d is a tree of rule nodes that carry their formulas and terms, but no sequents. Its end sequent is computed from the leaves down:
need(axiom) = its literals; need(rule) = principal formula, together with need(premise) without the formulas that the rule uses up.
`Der(d)`: each node has the right form, no bound variable is loose, and the condition on a holds for what is left after removal. d derives Γ iff Der(d) and need(d) ⊆ Γ. So weakening is no operation, and it changes no ordinal. Der and need are recursions on d; a program and RCA₀ can check them.

**The sentence** `patSent`: there is no d with Der(d) and need(d) = ∅.

## 2. What replaces the present axiom rule
Now: "some literal of Γ is true for all values", which is no finite check. It is used at three places. For each the plan has a finite substitute, inside the *reduction* only; PAT itself keeps the twelve shapes.
The reduction works on a wider class of trees, "Der₁, need₁":
* constants for all numbers n (instead of S…S0);
* **formulas are compared after closed subterms are replaced by their values** (nf);
* **need₁ leaves out false closed literals, at every node** (corrected; first: only at axioms).
Each derivation of PAT is one of these, with need₁(d) ⊆ need(d) up to nf. Then:
| used in the old proof for | now |
|---|---|
| a closed axiom contains a true literal | twelve cases; each is an equation or implication that holds in every model of RCA₀ |
| deleting a false literal from a derivation (`elimFalseLit`) | nothing to do: it never is in need₁ |
| replacing t by the numeral of its value (`equivDeriv`) | nothing to do: the formulas count as the same |

## 3. The reduction step
**Ordinals**, notations below ε₀ (# is the natural sum): o(axiom) = 1; o(∨, ∃, ∀) = o(d₀)#1; o(∧) = o(d₀)#o(d₁)#1; o(ind) = ω^(o(d₀)#o(d₁)); o(cut) = o(d₀)#o(d₁); for a new node R, "lower the cut rank by one", o(R d₀) = ω^o(d₀).
**Degree** dg: the largest rank of a cut or induction formula in d; dg(R d₀) = dg(d₀) − 1.
Compared with `PaUseGentzenDescent`: the same towers, but written into the derivation by R instead of computed from the degree.

**The function rd**, one recursion on d, for closed d. It returns a kind, a formula and one or two trees:
* *axiom:* Ax, with its first true literal. *Logical rule:* that rule, with its premises. For ∀ the variable a stays in the premise; it is replaced only when a number is known. (So the recursion has no parameter that changes.)
* *ind*, t with value n: Rep, the chain of n cuts from A(0) to A(n).
* *R d₀:* if d₀ gives Cut on C with e₀, e₁: Rep, the cut on C of R e₀ and R e₁. Otherwise as d₀, with R before each tree.
* *cut on C of d₀, d₁:* if the formula of rd(d₀) is not C: as d₀, with the cut pulled into each tree. If it is C by an axiom: ¬C is false, so Rep with d₁. Otherwise the same for d₁ and ¬C. If both are principal: Cut on the smaller formula that the ∃- or ∨-side names (A(n) or one half), with the two trees "cut C of the premise and the other side".

**Step lemma.** Let d be closed with Der₁(d). For each tree e of rd(d): Der₁(e); need₁(e) ⊆ need₁(d) plus the formula that the rule adds; need₁(d) has no false closed literal; the principal formula and the witness are closed; **o(e) < o(d)**; dg(e) ≤ dg(d); e is closed (for ∀: only a is free). For Cut on D: rank D < dg(d). For Ax and the logical rules the principal formula is in need₁(d).
*So if need₁(d) = ∅ and dg(d) = 0, the kind is Rep*, and the tree again has need₁ = ∅, dg = 0 and a smaller ordinal.

*Why the ordinals fall:* # is strictly monotone on both sides (cut); α, β < γ gives ω^α # ω^β < ω^γ (R); n summands below ω^γ stay below ω^γ (ind).

**Start.** Given d in PAT with need(d) = ∅: replace the free variables by 0, and put dg(d) nodes R before it. Iterating rd gives the sequence, a function of the model.

There is no search for a suitable cut, no end-piece and no bubbling with one or two cut formulas (`reduceSuitable`, `SuitRes`).

**Test** (`scratch/proto.py`, `proto.out`), with the repair: random trees with all rules, also inductions on arbitrary formulas; every claim of the step lemma checked at 18,823 steps, 347 of them with kind Cut. Without the repair the same test fails at once ("need"). Five other deliberate errors were found by the version before the repair. This is a computation; no tree tested had the empty sequent.

## 4. Which induction each step needs
| Step | Form | Principle |
|---|---|---|
| all functions (value, nf, substitution, need, o, rd, the iteration) | primitive recursion | total in every model of RCA₀; by `rec_one`, `rec_sum`, `rec_stage` |
| lemmas on terms, formulas, trees, with parameters | ∀ parameters (Δ⁰₁) | Π⁰₁ induction; `strong1`–`strong3` |
| the chain of n cuts | Δ⁰₁ in n | Δ⁰₁ induction |
| step lemma | Δ⁰₁ in d (all quantifiers are bounded by the lists) | Δ⁰₁ induction on d |
| "every member of the sequence is good" | Δ⁰₁ in the index | Δ⁰₁ induction |
| there is no descending sequence | the hypothesis | used once |
`patSent` itself is Π⁰₁. Truth is needed only for closed literals (Δ⁰₁), never for formulas with quantifiers. The set variable occurs only in the hypothesis.

## 5. The claims as sentences
* `patSent`, with `tru_patSent` in every model of RCA₀.
* `eps_pat_prv : Prv RCA (epsSent ⟹ patSent)`, and `nd_pat_prv : Prv RCA (ndSent ⟹ patSent)` through `nd_eps_prv`.
* If a step fails: the exact step, as the result.
* Controls: PAT without the condition on a derives ∅, or without axiom 7 does not derive Ss≠0 (one of the two, whichever is short); some small derivations checked by evaluation.

## 6. Modules and lines (estimate)
| | Module `RoadWeakBaseGtz…` | Content | Lines |
|---|---|---|---|
| G1 | `Trm`, `Fml` | terms, formulas: value, nf, negation, rank, two substitutions, occurrence; their laws | 400 |
| G2 | `Drv` | trees: need, Der, need₁, Der₁, substitution, closing, o, dg; their laws | 450 |
| G3 | `Sum` | natural sum on the notations below ε₀ in every model | 200 |
| G4 | `Red` | rd and the step lemma | 300 |
| G5 | `Seq` | the sequence, the theorem in every model | 80 |
| G6 | `Sen` | the formula for Der and need, the sentences | 170 |
| G7 | `Std` | on ℕ: PAT derives the twelve axiom groups in the usual form and each instance of induction, is closed under modus ponens and generalization; every derived sequent is true in ℕ | 300 |
| | | together | about 1,900 |

G1–G6 are the target. G7 is what makes the name "Peano arithmetic" a theorem and not a claim; without it the page may only say "the system PAT".
My time for all of it, judging by `lower-eps` and `lower-phi` (1,160 lines in about 15 minutes): roughly 40 to 90 minutes, more if G1 or G2 resists.
Order: G3 and G1 first (they are independent), then G2, G4. If G2 passes 900 lines, I stop and report.

**Existing modules used:** `RoadWeakBaseFinRec`, `FinTree`, `FinScript` (recursion, codes, lists), `FinNota` (notations, `lt_pw`), `LoeMap`, `LoeSen` (`epsSent`, `nd_eps_prv`), `LinDfn`, `LinTree`, `DrvRca` (formulas, `prv_imp`). `PaUseGentzenDescent` serves as a model for the natural sum (its section 1); nothing is imported from it.

## 7. Questions before Lean
1. Is the shorter reduction accepted in place of a port?
2. Is G7 wanted in full, or first only its first half (the axioms, induction, modus ponens)? I would do G1–G6 first.
3. Is the name PAT acceptable?

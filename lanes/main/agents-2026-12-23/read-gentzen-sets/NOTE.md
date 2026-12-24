# read-gentzen-sets: second reading of the Lean text of `gentzen-sets`

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseGts*` as of f72fe3a. No module changed.

**Verdict: no error found.** No usual axiom or rule is missing from the usual system or weakened. `nd_s_prv` and `nd_u2_prv` say what the texts say.

## 0. Weak or missing
1. Reader and author are the same model.
2. Read clause by clause: the definitions and statements in `Trm` (part), `Fml`, `Drv`, `HilFm`, `HilDrv`, `Sen`, `HilSen`, `Std`. The proofs were left to the kernel. `Sum`, `Tre`, `Red`, `Dv` I did not read: they enter the results only through proofs. The replay and the list of modules used are A's logs; I did not run them again.
3. That = may be replaced in + and · is not an axiom. It is derived by induction, as in Kleene; I checked this by hand (section 1), not in Lean.
4. My theorem `own` goes from sequences to trees. The converse is not proved and not needed.

## 1. The usual system, clause by clause
| Textbook | Lean | Result |
|---|---|---|
| Formulas from ⊥, s = t, t ∈ Y by →, ∀x, ∀X | `Hf` | complete; ¬, ∧, ↔, ∃ are written out. No <, no = between sets, no set terms |
| Propositional logic | 1a, 1b, 8, modus ponens | complete for →, ⊥ |
| ∀xA → A(t) | number 3 | every term t; no capture, since t has no open bound variable |
| ∀X F → F(Y) | number 13 | every free set variable Y |
| C → A(a) gives C → ∀xA | `hGen` | a not in C and not in A(x): the usual condition |
| the same for sets | `hGnX` | Y not in C and not in F(X): the usual condition |
| Equality | 16, 17, s = t → (s ∈ Y → t ∈ Y) | s = s is derived (`refl_hder`); + and · see below |
| S, +, · | 14, 15, 18–21 | all six, for all terms |
| Induction | number 4 | every formula with one open place, also with ∀X, parameters of both sorts |
| Comprehension | number 15 | every A(x) with `sh A = 0`, parameters of both sorts; X cannot occur in A |

* `sh A = 0` is "no ∀X occurs", sign by sign. `Oc` is "occurs", sign by sign; variables of the two sorts are never confused.
* A(Sx) (`nxt`) is right: any term c put into it gives A(Sc) (`ins_nxt`).
* Axioms 14–21 ask that unused data are terms too. This is harmless: 0 can be taken.
* *+ and · [hand]:* a = b → a+c = b+c by induction on c. 0+b = b, Sa+b = S(a+b), then a+b = b+a, each by induction on b, without replacement on the right. So c = d → a+c = a+d. The same for ·.
* Not too much: `hder_true`; its truth clauses are the usual ones, ∀X over all subsets of ℕ.

## 2. The system S and the sentences
* `DerT`, `needT`: the condition on the variable is there in ∀x, ∀X and induction, for the principal formula and for the rest of the end sequent (the correction by D). Set terms need `sh A = 0`, also inside set terms.
* `ndSent` (`tru_ndSent`): no function of the model has only canonical codes as values and descends at each step. `sSent`: no d with `Der d` and `need d = 0`. `u2Sent`: no d with `HDer d` and `fml d` = ⊥. `nd_s_prv`, `nd_u2_prv` have no hypotheses.
* Empty cases: 0 is not a derivation; other numbers without a rule label are none either, so the default values of `need` and `fml` do no harm. The systems are not empty (`comp_prv`, `refl_hder`).
* `hder_der`: from `HDer d` a derivation of S whose end sequent has at most the translation of `fml d`. `hder_true`: `fml d` is true for all values. Neither has a further hypothesis.

## 3. In my own words (`scratch/Check.lean`, compiles, usual three axioms)
`Axm` is my list of the axioms, without numbers and dummy data. `Good f i`: formula i is in `Axm` or comes from earlier ones by modus ponens or one of the two generalizations.
* `axm_hder`: every axiom of my list has a derivation in A's system.
* `seq_hder`: every sequence of the model with all formulas `Good` gives a derivation of its last formula.
* **`own`**, from `nd_u2_prv`: in a model of RCA₀ in which no sequence of canonical codes descends, no such finite sequence ends in ⊥. **`ownS`**, from `nd_s_prv`: every derivation of S has a formula in its end sequent.

## 4. Is a comparison like `pa_iff` needed?
**Not for the sentences in ROADMAP.** They are about derivations in every model of RCA₀. A comparison with an inductive type would cover only the standard numbers. It would be a further check on `ins`, `nxt`, `Oc`, `sh`; these are fixed by their clauses, which I read, and `Axm` and `Good` cover the axioms and rules. It would be needed for a sentence such as "Lean's own second-order arithmetic (an inductive type) has no contradiction". The text should say that the system is given on codes; the new text does.

## 5. Texts
`scratch/texts.md`: the two sentences in ROADMAP, old and new. Both agree with Lean. The first leaves out the induction for all formulas; the new text adds it.

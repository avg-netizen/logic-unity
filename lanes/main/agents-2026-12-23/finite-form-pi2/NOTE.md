# finite-form-pi2: the finite form as ∀k ∃w over a bounded formula

24 December 2026, Claude (Opus 5.6), subagent. Section 1 was written before the Lean part.

## 1. By hand

**Which functions need a table.** All that are given by recursion: for `Ls`, `leng`, `nth`, `app` a table over the tails of a list; for `Rcg` the parser `DD`, the stream `St`, the rows `RR`, `wr`, `Tb`, the maps `act`; for `Cov` in addition `sh`, `sA`, `rd` and `Emb`; for `Der` and `need` the functions `ins`, `ng`, `rem`, `app`, `need` and the relations `Tm`, `Fm`, `Oc`, `Mem`, `Der`; for `HDer` the same kind.
The present formulas (`Af` in `FnfArr`) say "some table s satisfies the clauses, in each table s′ that extends s". This has a quantifier over all s′, so the shape is not visible.

**Tables with a bounded condition.** The clause for x uses the function at arguments y with μ(y) < μ(x), y < B(x) only. Call s *closed* if for each entry x of s, all y < B(x) with μ(y) < μ(x) have an entry in s. A closed table in which each entry satisfies its clause *in s itself* gives the right values, by induction on μ; and such a table exists for each x (the table that `tab_iff` builds is closed). All quantifiers in "closed and correct" are bounded, once μ, B and the clause are given by formulas of the same kind. So "y = F(x)" is ∃s (bounded).

**Both sides.** Let a relation P be *decidable* here if P and ¬P are each ∃x θ with θ bounded, one θ for all models of RCA₀. A total function whose graph is ∃x θ is decidable: y ≠ F(x) iff some z ≠ y is the value. The class is closed under ¬, ∧, ∨, functions put into relations, quantifiers ∀x < F(v), ∃x < F(v) (for ∀ by bounding, that is Σ⁰₁ induction), and the recursion above.

**A bound for the sequences inside RCA₀: there is one.** In `kruskal-above`, `list_cap` used arithmetical comprehension, only because it was stated as "there is a bound". With the function rep(c, 0) = 0, rep(c, m+1) = cons c (rep(c, m)), which is total in RCA₀, the claim "a list with at most m entries ≤ c has a code ≤ rep(c, m)" is bounded in L, m, and strong induction of RCA₀ is enough. The entries are bounded in RCA₀ already (`sb_RR`). So a recognized tape with at most N rows has a code ≤ cap(N), an explicit function; and the sequences may be taken as lists L of n tapes, so L ≤ rep(cap(N(k, n)), n), where N(k, n) bounds the numbers of rows: k + n, and 2^((k+1)^n) for the other form.
Hence "each sequence of n tapes with the bound on the rows has a good pair" is decidable, and the finite form is ∀k ∃n over a decidable part; its two number quantifiers ∃n ∃x can be joined.

**Consistency.** "No d with Der(d) and need(d) = 0" is ∀d over a decidable part, so ∀x θ with θ bounded.

## 2. In Lean

**What is missing.** In the sentences the inner variable w is a bound for n and for the witness of the decidable part together, not n itself; that the part in k and n is decidable is a separate definition (`flmDec`, `ffmDec`). Likewise x in ∀x θ bounds the derivation and its witness. Nothing is said on the size of n, on simpler forms, or on strength. The formulas are not printed or counted. The second reader is missing.

**Proved** [Lean], in `RoadWeakBasePitCov`, `RoadWeakBasePitSen`:

- `flm_pi2_prv : Prv RCA (flmArSent ⟺ flmPi2)`, `ffm_pi2_prv : Prv RCA (ffmArSent ⟺ ffmPi2)`, with `flmPi2_shape`, `ffmPi2_shape : ∃ θ : Fml Tm 2 0, Bdd θ ∧ … = θ.ex.all`.
- `pat_pi1_prv : Prv RCA (patArSent ⟺ patPi1)`, `pa_pi1_prv : Prv RCA (paArSent ⟺ paPi1)`, with `patPi1_shape`, `paPi1_shape : ∃ θ : Fml Tm 1 0, Bdd θ ∧ … = θ.all`.
- `flmPi2_patPi1_prv`, `flmPi2_paPi1_prv`, `ffmPi2_flmPi2_prv`: the known implications for the new sentences. `ar_pi`: no set variable in the four sentences. `pi_nat`: they are true on ℕ.
- `flmDec`, `ffmDec : Pf …`: "each sequence of n tapes within the bound has a good pair", for k and n, and its negation are each ∃x θ with bounded θ, one θ for all models of RCA₀.
- `le_rp`, `le_cap`, `good_iff` (`RoadWeakBasePitFin`): the explicit bound for the sequences, in every model of RCA₀.

`Bdd` admits =, <, "t ∈ X" for a free set variable X, ¬, ∧ and ∀x < t with x not in t; here there is no free set variable. Control: `not_bdd`.

**How.** `RoadWeakBasePitArr` has the class (`Sg`, `Pf`, `PfF`) with the rules of `FnfArr`; the recursion rule `PfF.rec1` rests on `ctab_iff` (closed tables). `PitArl`, `PitArw`, `PitArp`, `PitPat` are the definitions of `FnfArl`, `FnfArw`, `FnfArp`, `GtzAri`, `FnfPa` with changed names, made by the scripts `scratch/gen_arr.py`, `gen3.py`, `gen_pat.py`; the recursions were not rewritten.

**Checks.** Official build, axioms (three standard ones), kernel replay of the eight modules: `scratch/build.log`, `scratch/replay.log`. No constant in the statements or proofs of the theorems above is declared in a module of the list of modules ascribed to Gemini or in a module `Dot*` (`scratch/closure.log`); 99 modules of the list are imported through older modules and not used.

## 3. Texts

ROADMAP-DETAILS.md, one place. Old: "Modules `RoadWeakBaseFnl*`, NOTE section 5, second reader N:reader-1." New: the same sentence, followed by

"RCA₀ derives that `flmArSent` and `ffmArSent` are equivalent to sentences ∀k ∃w θ, and `patArSent` and `paArSent` to sentences ∀x θ, where θ has bounded quantifiers only and no set variable (`flm_pi2_prv`, `ffm_pi2_prv`, `pat_pi1_prv`, `pa_pi1_prv`; the forms: `flmPi2_shape`, `ffmPi2_shape`, `patPi1_shape`, `paPi1_shape`); w bounds n together with a witness, and nothing is said on the size of n [Lean; `RoadWeakBasePit*`, N:finite-form-pi2, no second reader yet]."

The headers of `RoadWeakBaseFnfAri`, `FnlSen`, `FnfPa` say "Not claimed: a bound on the quantifiers"; that stays true of those modules.

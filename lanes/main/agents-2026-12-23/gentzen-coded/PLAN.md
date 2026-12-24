# gentzen-coded: plan

24 December 2026, Claude (Opus 5.6), subagent. Target: the usual Peano arithmetic as a system on codes in every model of RCA₀, and "what it derives, PAT derives" proved inside the model.

**Codes of its own.** A usual formula is a code with the clauses: ⊥ = `Fa`; s = t; A → B = `Im A B`; ∀A (`Hf k A`, k open places). → is a node with the label that PAT uses for ∨, and ⊥ is the node 0 ≠ 0; they are read by `Hf`, not by PAT. Reason: with A → B written as ¬A ∨ B in PAT, "is a usual formula" needs two clauses (for A and for ¬A), the clause for → is an equivalence only for formulas, and PAT has formulas (∧, ∨, ∃, s ≠ t) that are not translations. With own codes each clause is an equivalence, the system is defined without PAT's negation, and `ins`, `Oc` of `GtzTrm` can still be used, because they only look at the kind of a label. The translation `tr` is then a function of the model: `Im A B` ↦ ¬A ∨ B, the rest unchanged.

**Steps**

| Module | Content | Lines |
|---|---|---|
| `HilFm` | `Hf`, A(Sx) as `nxt`, the translation `tr`; `ins`, `nxt`, `Oc`, ¬ on codes and under `tr` | 260 |
| `HilIdn` | an induction principle for "for all k below a bound there is e"; A, ¬A for every formula code | 150 |
| `HilDrv` | `HDer`, `fml`, one lemma for each rule; **if `HDer d`, there is e with `Der e`, `need e` ⊆ {tr (fml d)}** | 250 |
| `HilSen` | `paSent`, `tru_paSent`, `epsSent ⟹ paSent`, `ndSent ⟹ paSent`, `patSent ⟹ paSent` | 90 |
| `HilStd` | on ℕ: `PA φ` if and only if the code of φ has a derivation `HDer` | 220 |

About 970 lines. My working time: about one hour, checks included.

**Which induction.** No function d ↦ e is needed. The statement "`HDer d` → there is e" is Σ⁰₁ (`need e` ⊆ {…} is bounded), and Σ⁰₁ induction is an axiom of RCA₀. The strong form (all d' < d) uses Σ⁰₁ collection, which RCA₀ proves (`bounding`).

**The one risk: A, ¬A for a coded formula.** By induction on A, but at ∀xF one needs it for F(a), whose code may be larger than that of ∀xF, and "for all instances there is e" is Π⁰₂. Way out: do not substitute one after the other. `opn q j F` puts free variables for all open places from j on at once, the variable q − (i − j) for place i. Then `ins (fv (q+1)) 0 (opn q 1 F) = opn (q+1) 0 F`, and the induction is on the subformula F itself, with q as a parameter. q grows by one at each ∀, so q + (code) ≤ C stays true, and "for all q ≤ C there is e" is Σ⁰₁ with collection.

**The way back on ℕ** (HDer to PA φ) is short: each code with `Hf` is the code of a formula, and different formulas have different codes; then one case for each rule.

No obstacle seen. Not planned: that PAT derives no more than the usual system.

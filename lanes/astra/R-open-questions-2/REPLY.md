## Corrections to the brief

- B concerns **nonempty** finite sets. The distinction matters for charts, which fail B already at one point.
- `filled_passes` works by admitting only patterns satisfied by the initial segment of the right length. Its patterns can have many copies. B excludes this construction when the relation distinguishes increasing pairs of the same order type. For a relation determined by order and equality alone, the construction survives.
- Failure of leastness for the unrestricted calculus means that **some** patterns lack least copies. It leaves open a theorem for a structurally distinguished class.

## 1. What counts as finished?

**Recommendation.** Keep `Passes` unchanged, report B and F separately beside it, and require either both or a representation theorem for an independently specified calculus of finite closed structures before counting a level as finished.

**Reason.** B and F are faithful to pure stage 0. Carlson's arithmetic benchmark is different. Every finite set extends to a finite closed set, and leastness is proved for covered patterns against closed coverings (2009, Definition 2.3, Lemma 2.5, Theorem 14.10). A decomposable ordinal alone need not be closed. F is natural for a fixed finite relational signature. Neither condition is a general conclusion of his theorems. B alone admits lists of constants. Making both compulsory would exclude a legitimate arithmetic route and rule out the present chart format before examining its mathematics.

For the alternative, require a definition of closure from the intended structure, a proof that the calculus represents **all** its finite closed diagrams with the intended copies, and a theorem explaining exactly what restriction to arbitrary finite observations preserves. Mere containment in some larger copy fails the trail test. Keep decision 3 intact. A finite front earns the second score only.

**Strongest objection.** An exception for closure invites precisely the manoeuvre of `closedMovers` along ω. I would require independent justification of the closure and embeddings, including what the calculus recovers about the intended hierarchy. A pass for bare orders with `Follows` cannot establish that.

**What would change my mind.** A theorem converting the natural closed calculi to B and F while preserving leastness, comparison and recovery would make the exception unnecessary.

**Still required.** Fix the intended worlds and observations beforehand. Retain comparison under iteration where applicable, two-sided strength bounds and actual proof use. Report how much of the intended core the names reach. `line_rat` shows why even the strengthened score cannot judge that. Carlson's initial-segment conclusion also exceeds `Agree`.

## 2. When to change course

**Recommendation.** Replace both versions with a review triggered by exhausted, explicitly recorded routes to programme-level progress, and recommend a switch only to a candidate with a proved representation theorem addressing a named obstruction.

**Reason.** The old RANK condition is refuted. The proposed rule asks for negatives over unspecified labels and recursive classes. Moreover, A-R2392–2395 already provide corrected forward choices from a supplied minimal input. Failure of the original solver cannot establish failure of that route. CLOSURE being parked records a research decision. It supplies no mathematical obstruction. Candidate A could also stop advancing without any of these conjectures being decided.

I would use this wording:

> At a roadmap review, if every current Candidate A route to a named programme need is settled without supplying it, or parked with a written residual and no new proposed attack, report the impasse to the user. Compare available alternatives by the obstruction each demonstrably removes. Recommend a change of priority only on that evidence. A restriction on one model never counts as exhaustion of a route. The user decides.

**Strongest objection.** A succession of minor results can postpone review indefinitely. Count progress only when it supplies a named need or materially narrows its stated settling condition.

**What would change my mind.** A precise class of permissible repairs and a theorem reducing its failure to a recognizable obstruction would justify a more mathematical trigger.

## 3. FINITE PROOF

**Strongest objection.** The user's standing method calls for general laws proved in Lean. Here the strength of the correctness proofs is the very question at issue. `CLOSE.md` still describes obligations (6) and (7) as sketches and leaves the direct normal-form identities unwritten. Tests and ambient proofs cannot certify the induction strength.

**Recommendation.** Confirm the paper-proof scope as an explicit exception graded [hand], but withhold completion until an independent weak-base audit accepts the entire chain.

**Reason.** The mathematical question is whether the reductions work over RCA₀. A paper proof can answer it without building a formal theory of RCA₀. No present consumer requires that infrastructure. The recorded stopping point warrants an audit, with any gaps returned for completion. It does not itself certify the result.

Require a reader independent of the proof to reconstruct each arrow on the specified number codes, checking parser and comparator totality on their domains, legality, L1 and L2, the normal-form identities, induction formulas and sequence comprehension. The argument must work internally for arbitrary codes, including nonstandard ones, without ordinal semantics or assumed well-foundedness. Record a verdict for each arrow.

**Credit on acceptance.** At `epsStep 5`, the sequence WQO of recognized Mixed tapes follows from KT(Σ) and implies absence of descent in the canonical `QiCode` order, whose type is independently calibrated as τ. These are two relative bounds for **that covering principle** (5, 8). A-R2313 supplies separate proof use (10). Exact strength, reversals, independence, consistency strength, calibration of the whole moving level and completion of Mixed remain open.

**What would change my mind.** A downstream result requiring a checked weak-base derivation, or an audit finding essential stronger induction, would reopen the scope.

## The most important missing question

**What must a named refinement preserve when its names are forgotten?** Decide this before counting a named success towards Mixed. I would ask whether the raw pattern alone effectively supplies finitely many refinements whose projected copies exhaust its intended copies, with projection compatible with completion. Then the minimal projected least copies give exactly the unlabelled front. That would connect the two scores by a theorem and expose where dependence on a particular realization enters.
# explore-1, E: the programme as a whole, against `next-needs-2`

24 December 2026, Claude (Opus 5.6), subagent. Reading only. **Its answer "no further useful free target" does not hold in one place:** requirement 4 has a free next step (item 1). For least copies, recovery and a use in a proof I found nothing free. I wrote several modules that item 1 would use (`RoadWeakBaseFin*`, `Kru*`, `Lst*`). Chances and sizes are judgements; that something does not exist was checked by searching notes and module names in `lanes/main` and the RCA₀ modules.

## 1. Unlocked

**No gate of ROADMAP.md has opened.** What is new since 08:31 is our own (finite form, exact case of Kruskal's theorem, usual PA on codes).
- *Queue.* CROSS-ROOT, RECOVER: blocked rows. ONE MEASURE (a), (b): question 7.
- *Parked.* CLOSURE, MIXED-MINIMA: unchanged. FINITE PROOF: the exact case for all recognized tapes is done; "strength of KT(Σ)" is still listed as missing, and nobody has written down a first step. There is one: item 1.
- *Later.* ALL ORDERS, HIGHER ROWS: neither a consumer nor the WALLS3 condition is there. TWO MEASURES: question 8. NAMES FORGOTTEN: rows 1, 11. TRACK A: row 20. WILKEN-BRIDGE: its first theorem is done, the rest has no user.
- *Pruned.* Nothing reopens. PA-USE and WEAKBASE were parked with gaps that PAT over RCA₀ has since filled for a finite list of axioms; the row says so.

## 2. Free work, best first

**1. A named theory above KT(Σ).** *Statement:* Π¹₁-CA₀ derives `ktSent`, so with the implications we have also `codSent` and `covSent`. *Second part:* ACA₀ derives `covSent ⟹ ffmArSent`, so Π¹₁-CA₀ derives both finite forms.
- *Serves* requirement 4 and component 8. Today the only thing above the order is KT(Σ), whose strength is "not known here"; its truth is proved on ℕ only (`ktl_nat`), and so is that of the finite form (N:finite-form, section 1, points 1 and 5). Afterwards the covering stands between two named systems: Π¹₁-CA₀ derives it, and over RCA₀ it implies that PAT has no contradiction. The two are far apart; this is a bound, no calibration.
- *First step:* in a model of RCA₀ with comprehension for ∀X θ (θ without set quantifiers), the set of finite sequences that extend to a bad sequence exists; take its leftmost branch. Then the branches of the trees on it have good pairs, and three thinnings (one for each place) and the finitely many labels give a good pair [hand, the usual minimal bad sequence].
- *Exists:* `GoodPairs`, `KT`, `Emb`, `rec_ex`, `SigmaCA`, `tru_ktSent`, `prv_iff`, `tru_comp`. The axiom scheme can be written with `compAx θ.allS`, and `Prv PI1 ktSent` typechecks (`scratch-E/Check.lean`). For part two: `rcg_rows`, `ffmB_nat` as a model.
- *Size:* medium; part two small to medium. *Blocked rows:* none near; no tape ranks, no copies, no base steps (23).
- *How it fails:* hardly in the mathematics; the theorem is standard for Kruskal's theorem *(from memory; the source quoted in DETAILS for KT_ℓ(3) points the same way)*. The risk is the value: whether so wide a gap counts for requirement 4 is a judgement. Part two needs a bound on the codes of tapes with a given number of rows, in the model.

**2. A system beyond Peano arithmetic below the codes.** *Statement:* RCA₀ derives: if no sequence of canonical codes descends, PAT with set variables, comprehension for formulas without set quantifiers and induction for all formulas has no derivation of the empty sequent.
- *Serves* component 10, and requirement 4 from below. It is a first step towards "an analysis at the full height of Mixed", which `next-needs-2` lists without one. It is no use in a proof (requirement 5): any order of that size would serve.
- *Why it could work* [hand, sketch]: the reduction for PAT has a node R that lowers the cut rank by one, with ordinal ω^a. Give formulas with set quantifiers rank ω + n and add a node E that lowers rank ω to 0, with ordinal φ(1, a). A cut of finite rank n under E becomes n + 1 nodes R over a cut of two nodes E, and its ordinal falls, because φ(1, a) is an epsilon number. All ordinals stay below φ(1, ε₀), so `nd_gam_prv` covers them.
- *First step, on paper and by a program:* the cut on ∀X F(X) against F({x : A}). The premise must be read with X replaced by A, as an assignment like the one for number variables. **It fails quickly** if such nested assignments cannot be carried without a new ordinal, or need more than Σ⁰₁ induction.
- *Exists:* `RoadWeakBaseGtz*`, `idn_fm`, `RoadWeakBaseLop*`. *Size:* large. *Blocked rows:* none near.

**3. The finite form as a sentence "for all k there is n" over a decidable part**, and `patArSent`, `paArSent` as "for all d" over one. *Serves* component 5: today only "no set variable" is proved (N:finite-form, section 1, point 2). *First step:* in `tab_iff`, give the two forms of "y = F x" by tables, one with ∃ and one with ∀, for T decidable. *Fails* if a recursion has no bounded T. *Size:* medium. It removes a stated gap, no obstacle.

**No first step for the other two "unknown" items.** *A proof that needs Mixed:* everything we have uses only the order or the covering of trees. *Upper bound for all ranks:* a general bound exists already (section 3, first point); a bound that uses tapes needs an invariant, and the attempts by row width are row 3.

## 3. Integration and cleaning

1. **A bound for R without a measure or I3 is in the library and in no list.** `RankLowerBounds.rank_lt_literal_type`: the rank of any ranked tape is below the order type of the Kleene–Brouwer order on its call addresses. No hypothesis; axioms are the usual three (printed again today). Membership and comparison are executable (A-R322), so R is at most the supremum of the computable well-orders [hand; computability is not stated in Lean]. This holds for any calculus with computable calls and says nothing about tapes, so RANK stays open, but its wording is too wide:
   - `ROADMAP.md`, 2c. Old: "an upper bound for R without a measure or I3, or with a notation". New: "an upper bound for R that uses the tapes, without a measure or I3, or with a notation (the general one, by computable well-orders, follows from `rank_lt_literal_type`)".
   - `ROADMAP.md`, RANK. Old: "An upper bound for R without displays, or one with a notation; it needs a new idea." New: "An upper bound for R without displays that uses more than the computability of the calls, or one with a notation; it needs a new idea."
   - `ROADMAP-DETAILS.md`, 2c. Old: "An upper bound for R without a measure or I3, or one with a notation". New: "An upper bound for R without a measure or I3 that uses more than the computability of the calls, or one with a notation".
2. **`I1-PROGRAMME.md` sends new readers to an old file.** Old: "gives the current state per component in ≤10 lines (start there; this table keeps history)". New: "gives the state of 17 December 2026; for the current state start with [`ROADMAP.md`](ROADMAP.md) (this table keeps history)". Its rows 5, 8 and 10 lack the results over RCA₀ of 23 and 24 December (`rca_main`, `cov_nt_prv`, `nd_pa_prv`, `flmAr_paAr_prv`); one line with a pointer to `lanes/main/weak-base/EXPOSITION.md` in each is enough.
3. `ROADMAP.md`, first line. Old: "State of 24 December 2026, 07:00 CST." The text holds results up to 10:51; the time should follow.

## 4. Not free, and why

- Least copies: row 11. Recovery: row 12. Names below H: rows 1, 7, 9, 10, 13–19. WITNESSES: rows 2, 8. (W): row 3. Closure: rows 4–6. Calculi with sums and movers, or with functions: rows 21, 22. Track A: row 20.
- Exact case of Kruskal's theorem for the canonical codes: no first step (`kruskal-case/CANONICAL.md`).
- A statement that RCA₀ does not derive the well-order: needs a further theorem on RCA₀ itself, and our rules allow no such claim; the user's decision.
- One measure (a), new levels: question 7. Two measures: question 8. Strong cardinals and above, mice, ptykes: no start.
- Rank existence, WALLS3: shelved or parked by the user.

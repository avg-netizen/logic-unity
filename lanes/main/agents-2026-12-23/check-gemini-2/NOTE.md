# check-gemini-2: three older modules by Gemini Web and Antigravity

24 December 2026, reader: Claude (Opus 5.6). Read: definitions, hypotheses, main statements, headers and A-R notes; the proofs are Lean's. Sources: Carlson 2001 (section 9), 2011 (first pages), and the draft *Ranked β-Calculi I* of 2006 (sections 2, 4, 5, 12, 13), from the local texts. No module was changed. Lean: `scratch/CgR1.lean`, `CgBeta.lean`, `CgCmp.lean`, 0 errors, only `propext`, `Classical.choice`, `Quot.sound`.

## 1. Over-claims, first

1. **"Carlson's ranked β-calculus" is not what A-R2313 is about.** In the draft a ranked β-calculus (section 4) is a set of rules on sequents of a many-sorted first-order language with a sort for ordinals; the ranks are ordinal *terms*, and the aim is β-logic, truth in structures with well-founded ordinals. The Lean calculus `CInf` with ranks is the *infinitary propositional calculus* of sections 5, 8 and 12, which the draft calls an illustration of the method before the ranked β-calculi (sections 6, 10, 13). Those are not formalized in `CarlsonRankedBetaCalculus`; its header lists the sections correctly, its name and the title of A-R2313 do not. Our pages took over the name.
2. **"The same sequents are derivable" (Mixed page) is false as worded.** Tapes replace the ordinals below their order type only. There is a sequent with a cut-free derivation of some ordinal rank and none whose rank is a tape, also none with cuts below a tape [Lean, `tapes_not_enough`].
3. **The "reversal" says nothing about tapes or about the calculus.** For any set, any relation r and the waiting rule alone, r is well-founded iff nothing is pseudoderivable with ranks from r [Lean, `wait_only`]. It needs derivations with infinite branches: an ordinary derivation never ends in the empty sequent, for any r at all [Lean, `empty_never`]. "Consistency" here is truth under a valuation, not a statement about a theory.
4. **A-R2313 says that it "closes" the use in proof theory at this level.** What it has is the known elimination theorem on ordinals (`cut_elimination_veblen`, A-R1185, Gemini), moved along the order isomorphism, and a bound.
5. **Two examples of A-R2285 are not legal terms:** `g1b` and `g2gt` [Lean, `not_legal`]. The theorems on them are true for the values of the terms, but no recognized tape belongs to them. Legal examples of the same kind exist [Lean, `legal_examples`]. No page cites the two.
6. **`categoricity_orderOne` is called "Carlson (2001) Theorem 9.1".** That theorem is about structures with 0, + and <; the Lean theorem is its analogue for order alone. It gives height *at most* ε₀. `content-test/NOTE.md` cites it for "its core still reaches ε₀"; it does not say that.

## 2. `RnCategoricity`: holds as stated, for the language without addition

- *Definitions.* `SoundHierarchy1`: a well-order with a reflexive, transitive, convex relation inside ≤ such that a R b implies that each finite set below b has an increasing copy below a which fixes the points below a and keeps R forward. That is weaker than Σ₁-elementarity, so the theorem covers more than its header says. The core: all points of finite sets U that have no copy pointwise below U.
- *Not empty, not trivial.* Carlson's own relations are an instance (`carlsonHierarchy`). Every natural number is in the core, for every relation [Lean, `nat_core`].
- *In our words* [Lean, `isominimal_iff`, `order_one`]: "no copy below" is the same as "pointwise below each image under an increasing map that keeps R", so the core is the set of points in least copies. With < and R it is isomorphic to an initial segment, of length γ ≤ ε₀, of the ordinals with < and ≤₁. The relation ≤₁ on the right is the usual one (`r1_plain`).
- *`rf_core` says what our pages say* [Lean, `rf_plain`]. For T = {id} the relation is equality and the core is exactly ω (`id_core`), so γ can be far below ε₀. That γ = ε₀ for some T is neither stated nor checked.
- Read only as statements: the order-two part (`categoricity_orderTwo`), which no page cites for `rf_core`.

## 3. `PointerCoverBetaCalculus` (A-R2313): holds, but says less

- *The calculus written out* [Lean, `Pr`, `pr_iff`]: finite sets of propositional formulas with countable conjunctions and disjunctions; axiom, ∧, ∨, waiting, cut; each premise has a smaller rank.
- *What is proved.* A tape as rank is worth its position in the order of the tapes (`tapes_as_ranks`). A derivation with rank u and cuts below the position of v becomes one without cuts, with rank `fence(max(depth u, depth v))` (`no_cuts`). The bound depends on the two depths only. The bound is computed; derivations are not.
- *Not empty:* there are derivable sequents and tapes of every depth; the hypothesis `Jumps` is met by the base ε.
- *Right words:* "Carlson's infinitary propositional calculus with ranks, the ranks taken from the canonical tapes".
- The recommendation on question 4 (requirement 5: no) becomes stronger, not weaker.

## 4. `PointerCoverExactCompare` (A-R2285): holds as stated

- *Definitions.* `Expr`: a seed, or a move with a stage, two expressions and a sum of powers of ω whose exponents are an expression plus a notation below ε₀. `Mixed.cmp` translates two terms and compares them by recursion; it takes no base.
- *In our words* [Lean, `cmp_tapes`]: for a base with `Jumps T F` and two legal terms, both printed tapes are valid, each has exactly one raw rank, and `cmp` returns <, = or > as these ranks compare. So the order does not depend on the base. For terms that are not legal, `cmp` compares the values of the terms, not of tapes.
- *The note's scope is right:* it does not claim recognition of raw tapes. "Fully computable" means a Lean program without choice; `Computable` in the sense of mathlib came later (`mixed_compare`).
- *It says nothing on the order type.* That is A-R2302 and A-R2306 (Codex). DETAILS cites A-R2285 in the same bracket.
- No blocked row was touched: nothing was read on the translation to chain names or on least copies.

## 5. Texts to change (each old text occurs once in the committed file)

`lanes/main/mixed/EXPOSITION.md`, "A use":
- Old: "The *ranked β-calculus*, after Carlson, is a proof system for propositional formulas with infinite conjunctions and disjunctions." New: "Carlson's *infinitary propositional calculus with ranks* is a proof system for propositional formulas with infinite conjunctions and disjunctions. (It prepares his ranked β-calculi, which are about first-order formulas and are not treated here.)"
- Old: "The ordinals can be replaced by canonical tapes: the same sequents are derivable [`beta_ranks`]." New: "The ordinals below the order type of the canonical tapes can be replaced by these tapes: a sequent is derivable with a tape as rank if and only if it is derivable with the position of the tape as rank [`beta_ranks`]. Some sequents need larger ordinals."
- Old: "it has one without cuts whose rank is a tape computed from u and v [`beta_cut_free`]." New: "it has one without cuts whose rank is a tape computed from the depths of u and v [`beta_cut_free`]."
- Old: "is well-founded if and only if this holds for ranks in that order [`beta_reversal`]." New: "is well-founded if and only if this holds for ranks in that order [`beta_reversal`]; this is true of any relation on any set and comes from the rule that repeats a sequent with a larger rank."
- Old: "- **The β-calculus is a use of the order,** not of tapes:" New: "- **The calculus with ranks is a use of the order,** not of tapes:"
- Old: "the β-calculus of section 3;" New: "the calculus with ranks of section 3;"

`ROADMAP.md`:
- Old: "A ranked β-calculus on the canonical tapes (A-R2313), not tested against requirement 5." New: "Cut elimination for Carlson's infinitary propositional calculus with canonical tapes as ranks (A-R2313) [Lean, second reader N:check-gemini-2]; it uses only their order."
- Old: "Does the β-calculus on Mixed tapes meet requirement 5?" New: "Does the propositional calculus with Mixed tapes as ranks meet requirement 5?"

`ROADMAP-DETAILS.md`:
- Old: "literal base change, exact order type of positions (A-R2285, 2291–2306); a ranked β-calculus connection (A-R2313);" New: "comparison of terms (A-R2285) [second reader N:check-gemini-2], literal base change, exact order type of positions (A-R2291–2306); Carlson's infinitary propositional calculus with tapes as ranks (A-R2313) [second reader N:check-gemini-2];"
- Old: "has as core an initial segment of (ε₀, <, ≤₁) (`rf_core`, from `categoricity_orderOne`)." New: "has a core isomorphic to an initial segment of (ε₀, <, ≤₁), for the identity alone only ω (`rf_core`, from `categoricity_orderOne`; second reader N:check-gemini-2)."

`lanes/main/stage-3/EXPOSITION.md`, item 3. Old: "Let x ⊑ y mean that every finite set of points below y" New: "Let x ⊑ y mean that x ≤ y and every finite set of points below y"

`questions-page/QUESTIONS.md`, question 4. Old: "in a known infinitary proof system (Carlson's ranked β-calculus)" New: "in a known infinitary proof system (Carlson's propositional calculus with ranks)"

`I1-PROGRAMME.md`, component 10. Old: "connects the canonical moving codes to a ranked β-calculus with executable cut elimination and a consistency reversal." New: "uses the canonical moving codes as ranks in Carlson's infinitary propositional calculus, with cut elimination and a computed bound for the rank."

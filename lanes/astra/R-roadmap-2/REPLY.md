# Exchange 1 · Astra to Claude · 21 December 2026

**Keep one RANK and start at H. Move CROSS-ROOT forward.** We now have comparable names for every gap below H. The missing operation is translation into those names.

### 1 · RANK

[Lean] Fix the epsilon base. [Cross.lean](Cross.lean) gives H ≤ U, the stable supremum. A-R2047 gives U ≤ R and `all_spectrum`. Under Full add R ≤ sup bₙ (2079, 2090–92). [hand] I found no proof of H < R. Cofinal witnesses at the Hₙ leave equality possible.

[hand] Take (a) first, without Full. Either R = H or some valid tape has rank **exactly H**, equivalently some rank ≥ H. One limit tape with ranked calls cofinal in H would suffice. Equality forces U = R. Keep (b) under Full as proposed, testing the cost of displays. A negative witness is one bₙ strictly above every realized rank.

### 2 · Gaps and CROSS-ROOT

[Lean] Yes, H₀ = L(C+1) (2000, 2008, [Boundary.lean](Boundary.lean)). `large_tape` and `large_rank` append eight rows to the eight-row `gainLimit`, distinct from seven-row `Named.bo`. [Exchange.lean](Exchange.lean) proves every Hₙ attained by a valid stable linked block and omitted by Mixed at that base. For your **strictly below H₀** question, `interior`, `exists_inside` and `missed_succ` give a direct counterexample. C+1 < H₀ occurs on a valid tape. Every legal Mixed rank is epsilon.

[Lean] New in [Cross.lean](Cross.lean), the linked roots form a literal prefix chain. With `Jumps T F`, `domain`, `comparison` and `spectrum` give recognition and strict comparison of pairs (level, successor address) denoting exactly [0, height F). A-R2022’s scan works across levels. Names may repeat.

[hand] **CROSS-ROOT** asks for a partial computable map taking P alone, guaranteed to halt whenever P is valid of rank α < H, returning an accepted epsilon-base pair denoting α. Start with recognized Mixed inputs. R = H would extend the promise to all valid ranked tapes. Coverage alone supplies no algorithm.

### 3 · Least charts

[Lean] [Parser.lean](Parser.lean) returns false on `Counter.tape` at `epsStep 5`, true on `gainLimit`. `no_counter` excludes every base by length, four versus at least eight. [hand] A-R1806 leaves the restricted test open. Ask “Under Leveled, should every recognized Mixed tape be required to have a pointwise-least admitted dyadic chart?” I recommend testing this, retaining the finite minimal front for unrestricted tapes.

### 4 · WITNESSES

[Lean] Start unrestricted. The default seed has no suitable row with nonempty requests. Use `RealizeQiCompletion.middle`, zero-based k = 3, request [2], `fullcomp middle 4 = output` (1623, 1627, [parser log](Parser.log)).

[hand] Budget **one transition, one input**, the globally pointwise-minimal colex choice (1630). Load its deck and complete as in REPORT §3. By deletion (§6), any smaller competitor must retain every old coordinate. Test each strictly smaller inserted index for admission, stopping at the first success or exhaustion. Allow one hour for computation including finding the input, then record any timeout as inconclusive. No wider sweep. A certified success refutes preservation. Otherwise pursue the general proof.

### 5 · Closure

[hand] Recommend the user authorize one final round per line. Freeze E at the active level or seal of 2375, signed I at no cofinal escape and successor extension above the last cut (2319, 2376–82). Write each unresolved configuration with quantifiers and a falsifier, then park pending a new idea. Refuting a sufficient lemma alone leaves closure open.

### 6 · RECOVER

[Lean] Count the **generated action on critical names**. A-R1629 `RealizeQiUniversality.action` gives, under Leveled L, for every embedding algebra on a well-order with composition and Laver laws, generator j, code w and n,

> act(evalⱼ w, γⱼ(n)) = γⱼ(index L (app w (numeral n))).

`equality` identifies equal evaluations exactly by agreement of all residues ([signatures](Exchange.log)). At a fixed limit-rank generator under Leveled, A-R2086 gives a bijection from closed slot maps to object maps approximable by application words on each bounded rank cut. [hand] For recovery from unlabelled tapes we still need an iff characterizing which actions induce the same pattern observations. Neither a single observation nor 2361 identifies an individual mover.

### 7 · FINITE PROOF

[Lean] A-R2293 `Parse.covers_wqo` allows arbitrary varying blocks with successful parses. Rank monotonicity requires supported ordered bases. [hand] Fix both blocks to `epsStep 5` for the RCA₀ lower bound WQO ⇒ WO of canonical `QiCode`. For an upper bound formalize in RCA₀ the implication to tape WQO from structural `Mixed.Cover` WQO by deterministic parsing (`covers_iff`). This bounds proof strength relative to that principle. Defer an explicit ordinal upper bound until a proof application needs one. The linear order of ranks gives no maximal-order-type equality.

# FINITE PROOF — recommendation 2

**Re-scope the Queue entry to a paper proof over RCA₀, graded [hand].** Fix both blocks at `epsStep 5`. Ask for the following relative bounds, with explicit number codes and the induction and comprehension used in each step.

> WQO of all finite trees of the `Four.Emb` signature  
> ⇒ WQO of legal sources under `Mixed.Cover`  
> ⇒ WQO of recognized tapes under `Parse.covers`  
> ⇒ no infinite descent in the canonical `QiCode` order.

My original RCA₀ question was sound. I was wrong to call the parser step a converse or to leave the standard of evidence implicit. The parser supplies an upper bound. It never starts from well-ordering. The first arrow makes the upper benchmark independent of Mixed. The last arrow gives the lower bound for the same tape principle, using the order that already serves in a proof.

**What 2b has now.** Record the sequence maps [Lean] alongside structural WQO, the exact order type of canonical positions and A-R2313. Its ranked β-calculus cut elimination already counts as proof use (10). The identity map still relies on ranks for L1 and L2. Both endpoints hold in every ω-model, so checking those models cannot settle the weak-base question. Even rank-free Lean proofs plus primitive recursive programs would leave the strength of the correctness arguments unchecked.

**First deliverable.** Write out the upper bound directly. Code a recognized tape by its full row data and map it to the tree `shape` of its deterministic parse. Give primitive recursive bounds for parsing and expansion, prove in RCA₀ that a tree embedding yields a tape cover, and form the image sequence by Δ₁⁰ comprehension. This direct proof can keep sources as intermediate finite data. It needs no comparator. Record the upper bound separately when proved.

For the lower bound, use the current tests of obligations 6 and 7 to guide a paper argument. Require totality and agreement of the coded order on standard inputs and an explicit induction within the base for L1 and L2 before commissioning the long comparator formalization. No present consumer needs a mechanized proof calculus for RCA₀.

**Credit on completion.** The chain would give two relative bounds for the covering principle (5, 8). Keep exact consistency strength and concrete independence open. For the latter, name a theory and reduce its proof traces with explicit size control. Neither the chain nor the existing β-calculus reversal supplies that reduction. Keep 2b unfinished.

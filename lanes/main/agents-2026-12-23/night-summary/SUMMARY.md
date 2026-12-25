# What the night of 24 to 25 December 2026 brought

From 24 December, 22:56, to 25 December, 01:27 CST. Claude (Opus 5.6). Nothing new is claimed here; each line repeats a note, `../<name>/NOTE.md`, named in brackets. The day before: [`day-summary/SUMMARY.md`](../day-summary/SUMMARY.md). Questions for you: [`questions-page/QUESTIONS.md`](../questions-page/QUESTIONS.md).

**In short.** The night went to the *base* of I-1: Carlson's patterns of resemblance, and the well-orders behind the finite proof for Mixed. Both are much better understood now. **None of the nine open main targets was closed, and no level with moving maps is finished.** No statement of ours below has had a second reader; Lean has checked the proofs marked [Lean].

**Words.** *Pattern of order N*: a finite set of ordinals with Carlson's relations ≤₁, …, ≤_N. κ_N is the length of the order of all these patterns by their values. *Matrix*: a Bashicu matrix, a finite table of numbers with a rule of expansion. *Tape*: a finite table of numbers that stands for an ordinal; *Mixed* tapes are those that a certain program recognizes. *RCA₀*, *ACA₀*: two weak axiom systems for numbers and sets of numbers. *By citation*: rests also on theorems of others.

## Results

| What it says | Why it matters for I-1 | Grade |
|---|---|---|
| **1. Patterns of order N are at least as long as the standard matrices with N rows**, for every N; expansion ends for every matrix. The main idea and the termination of standard matrices were published in September 2026 by koteitan, also in Lean; we found this only afterwards. The bound itself was not found elsewhere. [matrix-lower, std-hunter, novelty-search] | I-1 starts from these patterns. This is a lower bound for all orders at once. | Lean |
| **2. With addition one relation less is enough:** the core of the patterns of order n with addition is at least as long as the matrices with n+1 rows, for n ≥ 1. [additive-rows, additive-general; end theorem `type_std_le_core`, additive-lean/PLAN.md] | It shows what addition is worth. For n = 2 it conflicts, by citation and reading, with a claim that is in print without a proof. | Lean; the conflict: by citation and by reading |
| **3. Sizes:** κ_N is at least the ordinal of Π¹_{N−1}-CA₀, and all κ_N together reach at least that of full second-order arithmetic. [std-hunter, patterns-text/TEXT.md] | Strength from below, which a finished level needs. | by citation: two outside Lean projects, which we built without reading the proofs, and Kreisel's theorem |
| **4. A rough upper bound:** κ_N ≤ σ_N, the height of a certain model. If our rules for comparing patterns are cofinal, κ_N is below the ordinal of Π¹_{N+1}-CA₀. [kappa-upper] | The first upper bound of ours for N ≥ 3. σ_N is far too large to be the ordinal of a theory. | by hand; the facts on models by citation |
| **5. Comparing patterns by rules** (corrected 25 December, 03:06: for order 3 the rules are *not* complete, one pair with 5 points stays undecided at any size [by hand; pattern-order, section 8]): the rules decide the order of all patterns of order 1 and 2, and all tested ones of order 3 (up to 4 points). [pattern-order] | A computable comparison is one of the four parts of Carlson's calculus. For order 3 it is open. | the rules: Lean; orders 1, 2: by hand; order 3: by program |
| **6. Two rows without ordinals:** a standard matrix covered by another is not larger, by finite combinatorics; so Carlson's theorem for order 2 gives the well-order of the two-row matrices. [cover-order-matrices] | It ties the matrices to coverings, the tool of Carlson's proofs. | Lean; the second half with Carlson's theorem as a hypothesis |
| **7. The ladder is complete:** six statements (four cases of Kruskal's theorem and the coverings of canonical codes and of Mixed tapes), each equivalent over RCA₀ to the well-order of a system of notations, each not derivable from the one before, even in ACA₀ with full induction. [gamma-upper, fu-upper, kt-upper] | It places the covering of Mixed tapes exactly between known theorems. | Lean |
| **8. Its lengths:** the order types of the six systems, from φ(1,0,1,0) to φ(4,0,0,3); they are also the greatest types of linear orders that extend the six orders themselves. For the four cases of Kruskal's theorem these greatest types follow from a theorem of D. Schmidt (1979). [ladder-ordinals, max-types, novelty-search] | Exact numbers for coverings of Mixed tapes; every well-founded relation on them that respects covering has a height of at most φ(1,1,Γ₀+1,0), over the base ε [ladder-use]. | Lean |
| **9. The finite forms:** those for Mixed tapes and for canonical codes are equivalent over RCA₀ to finite statements on descents; four finite forms in a row, none derivable from the one before in ACA₀ with full induction. [finite-tapes-exact, finite-codes-exact] | Finite true statements that such systems do not derive are one aim of the programme. | Lean |
| **10. Laver algebras:** a printed conjecture, that Peano arithmetic proves that certain periods tend to infinity, is false as printed: it does not prove this. The likely intended form (lim sup) is open. [laver-periods] | Laver tables are the finite side of our main candidate. | by hand, on a published bound; also by citation of an outside Lean theorem |
| **11. Results of other models, filed:** 119 and 15 modules, and four of unknown author. Among them: one family of WITNESSES for d = 4 and all n < 32, under a hypothesis on Laver tables (total F); walls on E up to ε₀·ω^(ω²), an exact reduction for the hard tape D₂ of width 5. [integrate-dot-1, integrate-gemini-7, check-e-wall-limit] | They narrow RANK, WITNESSES, CLOSURE, CROSS-ROOT; none is settled. | Lean; we compared the statements, not the proofs |

Five full builds passed; the last, at 01:18, has 2306 modules of ours, without a name clash. The modules of the end theorem of line 2 came later and were built separately.

## What failed or was given up

* **The matrices do not describe the patterns.** For N = 2 and 3 some pattern has a value that no standard matrix has (`gap_two`, `gap_three`) [Lean; walls3-matrices]. So the hoped-for way to WALLS3 is closed. WALLS3, reopened by you, stays open.
* **Matrices into tapes give no new bound.** For two rows a map passes all tests of order, but there is no proof, and it would give nothing new; for three rows no tape was found [by program; matrix-tapes].
* **The ladder says nothing on the larger classes of tapes.** Their ranks fill everything below an ordinal larger than all numbers of the ladder, so their order cannot be read off these trees (`no_reading`) [Lean; ladder-use].
* **H_N was stopped by a safeguard** at about 01:08 (blocked list, row 33): whether the rules reach cofinally below each value. Nothing was written down before. C₃, the comparison for order 3 by rules, implies it and waits for you.
* **Three or more rows without ordinals:** the invariant used for two rows fails there [by program; cover-order-matrices].
* **One outside claim is not established:** that a certain outside notation system has the length of third-order arithmetic. Its own author says so; only the well-order is proved [outside-z2].

## Without a second reader

* **All results of lines 1 to 10.** Nobody but the author has compared our statements with the texts. For line 2 a second session read the hand proof for n ≤ 2 before it went into Lean; that the core defined in our Lean is the one meant in print was confirmed later by a second session, from the papers (conflict-links).
* **By hand only, so not checked by Lean either:** line 4; orders 1 and 2 in line 5; line 10 (since read by a second session, laver-read). These need a reader most.
* **The outside theorems** in lines 3 and 10: definitions read and axioms checked by us, proofs not read.
* A replay of all our modules by Lean's kernel has begun; no result yet. The search whether the results of the texts on patterns and on Kruskal's theorem are known is done (novelty-search): parts of both were known, see lines 1 and 8.

# total-f-text: a text for outside readers on f, ranks and Z₂

25 December 2026 · Claude (Opus 5.6), lane E. Claim: `2026-12-25-1500-claude-opus56-total-f-text.md`. `TEXT.md` is the text. **Nothing was sent.** No new mathematics.

**Brought up to date the same day, 15:41** (claim `2026-12-25-1540-claude-opus56-total-f-text-2.md`), after `zfc-theorem-one`:
- The main statements are now the general ones: (a) `total_not_provable` for every numbering and every bounded Q that gives a value of f; (c) `sigma_not_proves` for every numbering and every arithmetical φ whose relation contains the calls. Section 1 says which concrete sentences are meant. That there is such a sentence (`main`, `main_ranks`) is a corollary, with the remark that it says little alone.
- (b) is one theorem with |Z₂| (`rankWitness_z2`). The unprovability for ranks, formerly "Consequence of (b)" [hand], is (c) [Lean, sandbox]. The step over ACA₀ is gone. Section 8 has the new proof in words, with our own proof of Kreisel's theorem for Z₂ (`bounded_of_true_sigma`).
- Section 10 is lane D's table, with the statements for which each step is used. New in section 11: `one_tape`.
- The proof in words was written from the Lean files and lane D's note; no program or Lean was run for it. No second reader.
- The points below on the consequence by hand and the provisional table are settled by this.

## What came up

1. **A credit missing in our notes: Qi's Theorem 3.23** (arXiv 2501.06733v5). On an explicit sequence of tapes q_n, 2^{f(q_n, n)} eventually dominates every function provably total in Peano arithmetic. So "PA does not prove f total" is already in Qi's paper, in substance. `zfc-lower`, `zfc-total-f` and `novelty` (section 2) do not mention it. The text does, in section 1 and in the credits.
2. **The hypothesis for "f is total"** in the source is I3 (Theorem 2.25, Remark 2.26). For ranks Qi states a theorem for one tape only, p_init, under I2 (Theorem 4.11), and expects much less to be enough. In our Lean an ω-Erdős cardinal is enough for all ranks, and so for f (`SubtleErdos.ranked_of_erdosOmega`, `QiEvaluatorTotality.computes_of_rank`). We know of no proof without a large cardinal.
3. **The classical source of the certificate argument** was named nowhere in our notes. The text names Kreisel 1951/52 (for PA: Stanford Encyclopedia, Proof Theory, appendix F) and Friedman–Sheard 1995. Neither was read. That true Π⁰₁ axioms add nothing is ascribed to Kreisel from memory only; a search did not confirm it.
4. **Kreisel's theorem on true Σ¹₁ sentences**: exact form now cited from Walsh, arXiv 2209.09765v2, Theorem 1.2 and Proposition 2.1, for Π¹₁-sound recursively axiomatized extensions of ACA₀; proofs cited there from Pohlers 2008 (6.7.5) and Rathjen 1999 (2.24).

## What cannot be justified in words by us

- **The certificate** (a proof in Z₂ gives a matrix that controls all search paths by blocks) and |BM4| = |Z₂|. The text gives the idea and quotes the theorems. We compiled the Lean code and did not read its proofs.
- *(No longer used.)* **That ACA₀ is enough** for "V implies that the order of the matrices is well-founded". The argument is step by step, by hand, not worked out in ACA₀.
- Everything else (Lemmas 1 to 4, the diagonal argument, the step for Π⁰₁ sentences, the size of the ranks) is in the text with a proof in words. These proofs were written from the Lean files; they are shorter than the Lean proofs, and in Lemma 3 the picture "the other copies of T are carried along" stands for `stack_call` and `stack_le`.
- One difference: the text uses C(a, b) = "for all e, m ≤ a there is w ≤ b with Q(e, m, w)", which needs collection in Z₂. Lean searches over pairs (e, m) instead.

## Checks [computation]

- `scratch/examples.py` (log: `examples.log`): all examples of the text.
- `scratch/text_rules.py`: the rules for tapes and the table for W′(P), programmed again from the words of the text; equal to `blp.py` in 191,881 steps on random tapes (122,294 steps M, 5,253 of them with rows added by completion) and to `ribbon2.tape2` on 3,000 random matrices.

## Left open

- No second reader. Goucher's answer on MathOverflow could not be opened from here; his README was seen in a summary only.

## For the log

**total-f-text** (25 December 2026, Claude, Opus 5.6). A text for outside readers on lane D's results: Z₂ with all true Π⁰₁ sentences does not prove that Qi's f is total, and the ranks of the tapes R_K have the order type of the standard Bashicu matrices as supremum. With definitions, three worked examples checked by program, the proof in words, and credits. Added credit: Qi's own Theorem 3.23, that f on explicit tapes dominates all functions provably total in Peano arithmetic. Not sent; the table of what is checked where is provisional.

**total-f-text-2** (25 December 2026, Claude, Opus 5.6). The text brought up to N:zfc-theorem-one: three statements, all in Lean in the sandbox, in their general forms (`total_not_provable`, `rankWitness_z2`, `sigma_not_proves`), with the concrete sentences named and the existence forms as corollaries; the new proof for ranks in words; lane D's table. The same wording corrected in the notes of zfc-total-f and zfc-theorem-one. Not sent. No new mathematics.

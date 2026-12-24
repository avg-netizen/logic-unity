# Second reading of section 10 of the paper (`finite-paper/PROOF.md`)

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1700-claude-opus56-read-section-10` · component 8, not a blocked row. No safeguard stopped this work.

**Section 10 holds as written, and the theorem follows from sections 1 to 11 (b) and 12, 13 (a) with KT(c,g,f).** No wrong step, no gap in the argument. What I found are four small defects of the text (corrected) and some unclear places (texts proposed).

## Missing, and weak points

1. **This is not an independent reading.** I am a session of the same model as the author. I read the paper first and wrote the test program from it alone, but on the same day, for `finite-terms`, I had seen the Lean map and the author's earlier note `wo-kruskal`.
2. Read line by line: 1.4, 9, 10, 11, 14, and what they use of 2.1 to 2.4, 3.3, 7.1 to 7.4, 8.4, 8.6. The rest of 1, 2, 7, 8, 12, 13 I read once for its connection with section 10; 8.3, 8.5 and sections 12, 13 were not rebuilt. Section 5 was only read through.
3. Terms without an atom are not in Lean; for them 10.2 (3) and 10.4 rest on this reading, the author's and two test programs.
4. `finite-paper/NOTE.md` still describes the form with KT(Σ) ("the half with KT(Σ) uses only sections 1 to 10", "10.8"); its own reader should be told. It is not sent out.

## 1. Section 10, step by step

| Step | Verdict | Remark |
|---|---|---|
| 1.4 (1), (2) | right | (2): X, Y fixed, bounded quantifier, so a test |
| 10.1 | right | the claim on g for all i, since the stage changes |
| 10.2 (1), (2) | right | (2) uses normal form only through 7.3 |
| 10.2 (3) | right | s, i fixed; in the third component e < b < x |
| 10.3 | right | a letter ≥ \|E\| gives (none,0), the only source of terms without an atom |
| 10.4, order of the induction | right | the hypothesis is used only for p′, q′, c′ (parts of v) and o′, r′ (parts of t); all have smaller codes; the left side is free. (C) is used for o′ in (D), (B) for c′ in (A) |
| (∗), (A) | right | k = n−a ≤ i+(n′−j) ≤ n′ needs i ≤ j; u is orderly at k since k ≤ n |
| (B) | right | u may be the seed here; componentwise only n = i is possible |
| (C) | right | o none: (none,e) < (v,0) at once; o an expression: 1.4 (2) with a = 0 |
| (D) | right | into ε(e′): 10.2 (3); o none, o′ an atom: s < t at the first term |
| 10.5, 11 | right | the formula of the induction in 11 is a test; the only sequence formed is (t_n) |

Edges by hand: empty sum on either side; one term, [(s,0)] against the seed and against ⟨0;s,s;[]⟩; [(none,0)] and the notation 1 have the same tree f(c,c,c), as 10.2 (3) allows; equal stages i = j = n. **Each assumption is needed:** without "sorted" (B) fails for u = seed, t = [(none,0),(seed,0)]; without i ≤ j (A) fails for ⟨1;s,s;[]⟩ at 1 and ⟨0;s,s;[]⟩ at 0, which have the same tree; with absolute stages (A) fails for u = ⟨2;s,s;[]⟩, v = ⟨1;s,⟨1;s,s;[]⟩;[]⟩.

**Test** [computation], `scratch/t10.py`, written from the text alone, terms without an atom included. All expressions with parts = seed, stage ≤ 2 and at most 2 terms (85 expressions, 28 sums, i ≤ j ≤ 2); a sample of 700 of depth 2; six random rounds up to depth 3. About 3.57 million pairs, 220,000 of them embedded; no counterexample to (A) to (D). 8.4 checked on 1,615 expressions.

## 2. The connection

* (b) follows from sections 1 to 11: 10.3 at n = 0 for p_i and p_j, 10.4 (A) with i = j = 0, KT(c,g,f) for (t_n). (a) does not use section 10.
* Nothing that was removed is used: no reference to 3.4, to a monotone law for notations or sums, to the old 9.4 to 9.9, or to values of trees. In 10.4 (A) only 8.6 (moves) is used.
* By script: each step number cited in the text exists; the one exception, 2.6, is a definition in Qi's paper.
* Remark 11 of section 17 (KT(Σ) implies KT(c,g,f)) is right; it uses that c is in every tree, which was not said.

## 3. RCA₀

Clear on the whole: 1.2 gives the one form of induction, the table in section 18 lists all of them, 6.4 and 11 name the sets (codes, order, the sequence of trees). Two places were not clear: the table of recursions left out g^a(X), raise^m and "g occurs in t", though it says that everything else is explicit (corrected); and for 10.4 the formula of the induction over two kinds of objects was not written (text 1).

## 4. Corrected in the paper by me (nothing in the argument)

1. 2.2: "the first atom of c" is defined (the atom of the first term). It is used in 8.2, 8.3, 10.3, 10.4, 12.1, 12.4, 13.2, and 15 (2) warns of the other meaning.
2. Section 6, table: two rows, for raise^m(p) and g^a(X), and for "g occurs in t".
3. Section 18, items 3 and 8: "L1" and "L2", names from the older text, are not explained anywhere; now "The comparator" and "14.1".

## 5. Proposed texts: `texts.py` (11, each old text occurs once; `--apply` for the main thread)

1. 10.4: the formula of the induction, and for which parts the hypothesis is used.
2. 15 (6): the example for the stages by hand instead of "[computation]", and one for i ≤ j.
3. 17 (11): "c is embedded in every tree"; the status of section 10 after this reading.
4. 14.2: "Let U_0, …, U_j be canonical codes."
5. `REQUEST.md`: "nobody but the author has read them" is no longer true.
6. `LEAN-NAMES.md`: `HP`, `HS` are in `FinTidy`, `cp_def` in `FinCover`; 1.4 (1) has only its used cases in Lean; the second test.
7. `ROADMAP-DETAILS.md`: the status.

## 6. `REQUEST.md`, `LEAN-NAMES.md`, Lean

`REQUEST.md` fits the new text: the claim, what is not claimed, the 11 items, the sections for (a) and (b). Only the sentence of text 5 changes. `LEAN-NAMES.md`: every name exists; three module entries were wrong (text 6).
Compared afterwards: `Rf`, `rf_step`, `rf_all` in `RoadWeakBaseWoKruskalMap` have the same four statements, the same induction (on the right side, for all u, i, j) and the same cases; the only difference is that in Lean every term has an atom, so 10.2 (3) is replaced by `QQ_EE`. `gf_nd_prv`, `gf_cod_prv` state (b).

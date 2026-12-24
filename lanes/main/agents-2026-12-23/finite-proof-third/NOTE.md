# FINITE PROOF, third reading of `finite-proof-second/PROOF.md`

23 December 2026 · Claude (Opus 5.6), subagent; wrote none of the proof. Grade of the verdicts: **[hand]**; the comparison of definitions: **[Lean]** (`scratch/Third.lean`, single-file check, exit 0, axioms
at most propext, Classical.choice, Quot.sound). No claim on independence, exact strength, consistency strength or tightness. No formal derivation in RCA₀ exists.

## Result

**No step is wrong. Every arrow of the lower part (KT(Σ) ⇒ no descending sequence; strict linear order) was reconstructed on codes, and each has a verdict below.**
The text leaves out lines in five places (G1 to G5). For each I say what is missing; I have not filled it in.
**Decision 9.** Its condition as worded (each arrow reconstructed by an independent reader, a verdict for each) is met. The text itself is not yet complete: G1 to G3 are statements the proof uses and nowhere makes.
Whether they must be added before the row is called complete is for the main thread or the user to decide.

How independent: PROOF.md was read first and alone; the older notes only for step 5. But this reader is the same model as earlier authors, so a shared blind spot is possible.

## Gaps

- **G1 (section 3, used in all of section 7).** val_n(x) is not in the list of p.r. functions. It changes its stage (b₃: n+1), so it is no plain recursion on the tree, and items 1 and 4 do not name it. (V1), (V2), (V4), (C0), (7), (b*)
  are Π⁰₁ only if val is p.r. Missing: the statement, with the lemma that gives it. (ord, app and sk are not listed either. *Corrected in the second round:* ord and sk are plain recursions; app is not, I was wrong there: app x (s;t) = app (app x s) t is nested.)
- **G2 (section 3, items 4 and 5).** Lemma R gives functions with a fuel argument. Item 3 says how the fuel is removed for cmp (agreement for all fuels above the weight). For p⟨n⟩, real_i, R_k this is not said, though section 2 states
  their clauses without fuel. For the stream, S as described does not contain the true argument when xs already has |U| entries; missing: that such arguments are not reached.
- **G3 (section 8, Legality and (8)).** Named is only the induction on the fuel m of D. That the events returned by the *stream* are kids that are values of D, or links l below their own number, needs its own induction, with formula and variable;
  neither is named. (Lean: `readStream_sound`.) The same for "p⟨0⟩ is printable" and "hereditarily sorted": inductions on the source, not named (`toExpr_printable`).
- **G4 (section 2, parser).** The parser is not fully defined: "the search goes on until some choice reads the tape to its end" does not say in which order choices are tried. src(U), tree(U), Cov depend on it. In the library: i increasing, lengths increasing,
  links before kids, links increasing. The proof works for any fixed p.r. order, so this concerns the definition only.
- **G5 ((DIG)).** The step replaces a script inside app x (·) by one with the same skeleton. Stated is that sk(process i x t) depends only on sk x, sk t; the same for app is used and not stated (`S2.sk_app`).

Smaller, no gap: hd(c) "its first atom" has two readings for a sum that starts with none and has an atom later; the library takes seed (`Third.hd_unsorted`). All uses are on sorted sums, or hold for both. "Normal form" is used in section 2
and defined in section 4. In T₀, j−5 is truncated subtraction (j = 4 occurs in the search, for the empty P₁, where the answer is "undefined" anyway). S2, (S2), S, and D, D_j, D(m,k,P) name different things.

## The [2] parts

| item | verdict |
|---|---|
| Lemma R | **right.** Levels: D_j holds arguments of level n−j; S(k,y) ⊆ D_{n−k} for y ∈ D_{n−k−1}. The agreement of two tables is an induction on k with a bounded formula in p.r. functions, so Σ⁰₁-induction is enough, nonstandard n included. No bound on values is used. (Finite functions need one fixed code each, e.g. sorted lists.) |
| process as a fold; read | **right.** The step function has no recursion except sel, live. For read the place d changes with the letter; harmless. |
| cmp by Lemma R | **right.** At most nine pairs in a clause (I count seven); each has smaller total weight; the formula of (E0) is Π⁰₁. |
| p⟨n⟩, real_i, T_k(j), R_k(p) | **right, with G2.** S is computed from the argument alone. T is a function of (k,j); T_{k+1}(j) uses only T_k(j). |
| parser: S independent of values | **right.** The calls are (m,k+1,P) and (m,k,V) with V an initial part or an undone piece; undoing never raises an entry and keeps row lengths and second components, so V ∈ C(P), and C(P) is computed from P alone. |
| stream | **right, with G2.** |
| print | **right.** pw is p.r. although its values are long. |
| lv, Ex, Am, Src | **right**: p.r. by the clauses; (V1) to (V4) as stated; the formulas need G1. |
| (REN), quantifier-free hypothesis | **right**; equivalent to the one in Lean [Lean: `Third.ren_t`]. |

## Section 2 against the library [Lean, `scratch/Third.lean`]

Each clause was written out anew from the text and proved equal to the library: live, cnf, + and ⊙ on notations (`plus_t`, `pm_eq`), sel, process, read; the three scans and all clauses of cmp (`cmp_t`, `cmp_term`, `cmp_note`, `cmp_sum`);
⊕ as "cut and append", ⊙, sum_K, compile; legal; shape with A and E (`shape_t`); tidy; join, pw, dig, digits, real, canon; node, rel, Bl, T_k (`T_t`, for j ≥ 2), L, the rows with their appended pieces (`rows_t`), F, Stem;
the whole parser D, M, stream (`Dp_t`, `parse_t`, with the order of G4); print, canonical code, ≺, src, Cov, val, ord. **All agree.** (For the lemmas on Bl and T_k I reused proof lines of the second reader's `Defs.lean`; the definitions are my own transcription.)
The Lean names cited in PROOF.md exist in the modules (search by name, not a comparison of each statement).

## The other lemmas

"Π" = the induction is named and its formula is "for all codes, a p.r. test".

| part | verdict |
|---|---|
| Π-induction; second induction with M fixed | right |
| (N1)–(N6) | right, Π. The three normal-form hypotheses (a+0, monotone in a, ⊙ with e) are needed and are there |
| (E0), (E1), (P) | right, Π |
| (A) with (D1), (D2) | right, Π. Each use of the hypothesis is at smaller weight; no transitivity is used |
| (Parts), (Mono) | right, no induction |
| (Tr), L1 | right, Π. All three cases use the hypothesis at (u,y,w), (u,v,y) or parts, below M |
| (5a)–(5g), (6) | right, Π on lists or scripts. (6) replaces the claim (C3), which was only tested |
| (C0) | right, Π (second induction on the script, p fixed) |
| (7), (Ord), (b*), (b) | right, Π given G1 |
| (8a) | right, Π |
| (BL), (REN), (PROC), (PROC-N), (APP), (S3), (JOIN), (RAISE), (PW), (S2), (S4), (R0) | right, Π. ((JOIN) for u = [] is outside (S3), and is trivial) |
| (DIG) | right, with G5 |
| (8b) | right, Π: for all i, on the weight. Needs exponents in normal form; the convention of section 2 says so |
| Legality | right as a statement; G3 |
| (8), L2 | right; G3 for printable and sorted |
| tidy reduced, (U), trichotomy | right, Π |
| KT(Σ) ⇒ sources ⇒ tapes | right: one Δ⁰₁-comprehension, no induction |
| Conclusion, finite form | right: induction on m, Δ⁰₁ in the sequence |

## The upper side (UPPER.md section 2; CLOSE.md sections 2, 3)

Read in the source: arXiv 2511.11196v2, Definitions 1.1 to 1.6, Theorem 1.1, Theorem 3.1 with its proof sketch.
- **Is the statement used as printed? Yes.** Theorem 3.1 (RCA₀): for each n, "∀Q [Q wqo → T_n(Q) wqo]" ⇔ "∀X [WO(X) → WO(ϑ(Ωⁿ·X))]". CLOSE.md uses n = 3. Wqo there means "every infinite sequence is good", as in KT(Σ). The clauses reported in CLOSE.md
  are those of Definition 1.5; "branching at most 3" is Definition 1.6. This settles the proviso "provided the reported clauses are the definition".
- **KT_ℓ(3) ⇒ KT(Σ): right.** Q = 8-element antichain; on closed terms the two embeddings coincide. Not written: that this coincidence is an induction (on the two trees, Π⁰₁), and the reason why a finite antichain is wqo in RCA₀.
- **Padding, KT(Σ) ⇒ unlabelled, branching ≤ 3: right**, again with an induction that is not named. PROOF.md does not use this direction.
- Own computation (`scratch/kt.py`): the printed embedding and the test agree on 200 000 random pairs of closed terms (85 739 embedded); padding: 26 244 pairs, 0 failures.
- A doubt about the source, not about the chain: it prints the equivalence for *every* n. For n ≤ 2 the direction (1) ⇒ (2) looks too strong to me [recalled: the known order types of this form assume at least Ω³]. The chain needs only n = 3 and (2) ⇒ (1).

## Not checked

The proof of Theorem 3.1 and the works it cites; the size and running-time bounds (B1), (B2) and those of CLOSE.md section 2 (no arrow uses them); the ordinals in CLOSE.md section 3 (b), (c); completeness of the parser (not used: so the
text does not show in RCA₀ that a printed tape is recognized, and the theorem does not claim it). The Lean proofs of L1, L2, S2 were not read line by line; I compared statements and checked the arguments by hand. No official build was run.

## Second round, 23 December 2026, evening: the additions marked [3] (commit 86e5c82)

**The gaps G1 to G5 are closed, and every added step is right. With this the text of the theorem is complete, and decision 9 is met in full, at the grade [hand].** Verdicts only; I changed nothing in PROOF.md.
The diff has 32 added lines and no removed or changed line. So every earlier line stands as I read it.

| addition | verdict |
|---|---|
| Lemma R′ (section 1) | **right.** Existence: induction on the fuel, for all x and n′, Π⁰₁; |y| < |x| is used where it is needed. Uniqueness is for p.r. functions, as the proof says |
| Order of the choices (section 2) | **right**, and it is the order of the library: i, then lengths, links before kids, each increasing. [Lean: `Third.parse_t` with fuel; `Third.St_free`: the stream without fuel satisfies this clause] |
| Item 7: p⟨n⟩, real_i, R_k, printable | **right.** The first number may go up, the size of the second component goes down in each call |
| Item 8: val_n | **right.** Closes G1; the formulas of section 7 are Π⁰₁ |
| Item 9: the set S of the stream | **right.** *From the argument alone:* yes, only xs and V occur in S(xs,V). *All true arguments:* yes; a link uses one row, a kid at least the rows L(o), and |L(o)| ≥ 4, so V′ is a proper final part of V. This is counting in finite codes, so it holds for nonstandard tapes too. The remark on the older S (|xs| < |V₀| while V ≠ []) is right. [Lean: `Third.clause_local`: a clause depends on the stream only at members of S; `L_pos`] |
| Item 10: app as a fold; sk | **right**, and the author is right against my first note: app feeds a value back as an argument. Corrected in G1 above |
| (SK-APP) | **right**: on Z, for all x, x′, Z′; Π⁰₁. Closes G5 |
| Induction over the stream | **right**: on |V|, for all xs, V; the bound l < |xs|+i goes through the step. Closes the first half of G3 |
| (a) printable, (b) hereditarily sorted | **right**: on the source, for all n, with a second induction on the script. (a) needs legal, (b) does not, as stated. Closes G3 |
| Remark (i) finite antichain; (ii) KT_ℓ(3) ⇒ KT(Σ); (iii) padding | **right**, all three inductions Π⁰₁ |

One difference, without effect on any verdict. The embedding in the Remark is not literally Definition 1.5 of the cited paper: read as written, a leaf p embeds in an inner node with label q as soon as p ≤ q (it has no children to place); in print
a leaf goes below an inner node only through a child. The two agree on closed terms of Σ and for one label, the only cases used; in general the Remark's relation contains the printed one, so its KT_ℓ(3) follows from the printed one. The theorem of PROOF.md does not use the Remark.

Section 11 still says of the additions that nobody has read them; that line is now out of date. Everything under "Not checked" above stays unchecked. Files: `scratch/Third2.lean` (single-file check, exit 0; axioms propext, Quot.sound). No official build.

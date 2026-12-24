# audit-combined-18: second reading of rows-recognized, and of two Lean modules

24 December 2026, Claude (Opus 5.6), subagent. Read: `../rows-recognized/NOTE.md`, sections 1 to 4 (commit 4487539); `RoadMixedRecogNot`, `RoadWeakBaseLgsStd`. Not read: `star.py` and `incl3.cpp` beyond what the checks below use. Line numbers are not given; the points are named by the lemma.

**Result.** Theorem A, Theorem B and both lemmas hold. One step in the proof of Lemma E* is false as written, and Lemma 1 is true only up to equivalence of values, not as an equation. Both have short repairs, and nothing after them changes. Five other places are short. No error in the two Lean modules.

## 1. Errors

1. **Lemma E\*, last case: the bound (S+C)·ω^X is false.** S = 1, first an exponent item 1, then a content item 1: the value is ω+1, the bound (1+1)·ω = ω. *Repair:* the value is ≤ (S+C)·ω^X + C. After the last exponent item come only contents, at most C; up to it, compare leading exponents: ℓ(T+c) = max(ℓ(T),ℓ(c)), ℓ(T·ω^x) = ℓ(T)+x. If X = 0 the value is S+C. Both summands are < S′·ω^γ, which is a power of ω. For Lean it is shorter to keep only the leading exponent: at every step ℓ(T) ≤ max(ℓ(S), C) + X, and this is < ℓ(S′)+γ since C + X < γ and γ is a power of ω. Checked on 100,000 sequences; the lemma itself on 20,927 maps, 14,965 of them in the strict case (`estar.py`, written without A's scripts).
2. **Lemma 1 holds only up to ≡.** Two kids can have equivalent, different values. Then the clause without a can put the other one in front. Smallest found: kids K₀ = raise (move s s [] []), K₁ = move s s [K₀] [0], word [1,2,0,3,3]: the library's sum has the atom of K₀, F* that of K₁ (`equiv.py`; 250 of 24,000 words over such pairs). So the statement has to be cmp = ≡, and Lemma 2 and the main claim are read with ≤ and ≡. The order depends only on classes, so Theorem A is unchanged. For Lean: do not state an equation of `Cnf`.

## 2. Lemma 1: is a + E = E used only where it is true?

Yes, also in nested joins; the text shows it only for one join. Two things are missing: the clause leaves out several loops at once, one inside the other; and after a later join the loop with E may itself be left out. "Later joins only make this exponent larger or leave it" is right for the part with the letter i, which keeps E. The other part loses E and comes under a new exponent.

*An invariant that covers all cases.* For scripts s, t and a notation e let **s ~_e t** ("t is s with some loop marks left out, all absorbed by e"):
 * the same leaf; s₁s₂ ~_e t₁t₂ if s₁ ~_e t₁ and s₂ ~_e t₂;
 * kept: s^a ~_e t^b if cnf a = cnf b and s ~_{cnf a} t;
 * left out: s^a ~_e t if cnf a + e = e and s ~_e t.
Start with e = 0: no live loop is left out there, since cnf a + 0 ≠ 0.
 (i) *s ~_e t and e + e′ = e′ ⇒ s ~_{e′} t*, since x+e = e gives x+e′ = x+e+e′ = e′.
 (ii) *s ~_e t, e ≠ 0 ⇒ cnf s ⊙ e = cnf t ⊙ e, and sum s ⊙ e ≡ sum t ⊙ e;* for e = 0: cnf s = cnf t, sum s ≡ sum t. Both sides depend only on the first term of the sum, the first term of x ⊕ y is the larger of the two first terms, and + e on the right is monotone. A loop left out adds cnf a before e, so nothing.
 (iii) *s ~_e t ⇒ s|i ~_e t|i*, with the same loops empty.
 (iv) *Let s ~_{cnf a} t, s|i not empty, F = cnf((s|i)^a) = cnf(s|i) ⊙ cnf a. Then s∖i (library, all loops kept) ~_F t∖i (note).* For a loop u^d in s with u|i not empty: cnf(s|i) ≥ cnf(u|i) ⊙ cnf d ≥ ω^{cnf d}, or, if this loop lies in further ones, its leading exponent is still ≥ cnf d; so F is a power of ω and > cnf d, hence cnf d + F = F, and it may be left out. What was left out under d goes over to F by (i). What was left out directly under a: cnf a + F = F, (i). Loops without the letter i are kept.
 So i[x,t] keeps ~, and with e = 0 at the end (ii) is Lemma 1. (F is the same on both sides by (ii) and (iii).)

*Also to be said:* the leaves of B₀ outside exponents are kids, those in exponents and below a link are links. Reason: all letters of B_i at the base are < d+i, and an exponent is made of s|i only. So content items of a kid node are kid nodes, and everything else below a kid node, except pads and source, is links. The recursion for the values (start (K,0) or 1) and (T), (E*) need this.

## 3. Lemma 2

Right. "Parts (a)–(c) do not use canonical" is true of the argument; `read_code` in Lean has the hypothesis that the stages of the printed expression do not decrease, so it cannot be cited for all legal sources as it stands. Two points that (c) needs here: a link that closes the section of a kid names a row not before the first row of the piece, so the raw parent of the next kid row is still row 0 of the content, as for that first row; and a link to a kid row can be told from the pads and the source row that name the same row, since these stand before, or are, the row followed by a row with that first entry.

## 4. Theorem A

(L1) to (L3) are 8.4 of the finite paper, for all expressions, so not only "checked".
 * **(M), last step.** "e ≤ e′ ≤ v(f(n))": A′ may lie in a kid block below f(n). Then K ≤ e is needed for each kid named by the word. It follows: (K,0) ≤ ν(block) ≤ Σ ≤ (e,0). (K < e is false here, as the note says.) The same fact is needed at the end, if row 0 goes to the source row of a kid block. If n has no piece, v(n) is the seed.
 * **(R), "what goes to earlier pieces … ≤ (a′,0)".** The earlier pieces are not rows below NC of A′. They are a second copy of the same forest, content(a′) without its first tree. So (R) should be stated for the forest of a source p at a level, not for a row n′ of V, with induction on p. What goes to the earlier pieces and what goes into NC are two sums, each < (e′,0); ⊕ keeps this, since the first term is < (e′,0).
 * **(R), the absorption.** The sum S₃ in the blocks may be < Σ′ and need not absorb what stands before. The bound holds all the same: either S₃ < (e′,0), then all parts are < (e′,0), or S₃ ≡ (e′,0), and it absorbs. The same case distinction for b′ ≡ e′ in "Else (L2)".
 * **(T).** Right in both cases. Used without saying: a source row of a kid block goes to a row N with a row AN in its section, so to a source row of a kid block, never to a pad or a link; and between two exponent items of e that go to one item γ there is no content item of e, since that is a kid row and would go to a link. So X is a sum of neighbours and Lemma E* applies.
 * The order of the induction is right: (M) uses (T) and (M) for smaller targets, (T) uses (R), (M) at r_y and (T) at content items, (R) uses (R) and (T).

## 5. Theorem B

No gap. The order on the trees is a well-quasi-order by the usual minimal bad sequence, with Higman's lemma over (flag, child) and levels from ℕ. For the map I checked: clause (3) in both directions, since different children go into different children; clause (4), since NC, NB and the pads go to the corresponding rows and only the pieces below them go deeper; clause (5), since T_i ⊴ T′_{g(i)} keeps everything inside the item g(i); pads of a level k are a beginning of those of k′ ≥ k.

## 6. Section 1 of the note

Right. "A map from the tape of π to that of σ makes π a pattern of σ": `perm.py` checks this only for maps of events, where links go to links. A link may also go to a pad N with the same label. For maps of all kept rows I found no exception for n ≤ 3, m ≤ 4 (`permrows.py`), and it cannot happen: the pads of both tapes have the same level, so the pads N of a kid of σ are all taken by those of a kid of π (clause (4) for B and C fixes the kid). One sentence would do.

## 7. The Lean modules

 * `RoadMixedRecogNot`: `Rec` is "the parser returns a source", `Less` compares the values of the sources it returns, `source_value` says that this is the value of the source one started from; `same_read` and `no_relation` say what the note and the page say. `no_relation` excludes relations on the lists of depth and label, not on the rows. The two sources are not canonical, as it has to be (`Ctl.lean`). No error.
 * `RoadWeakBaseLgsStd`: `cm_inj` for all sources, `lg_bij` for legal ones; `legal_nat` states value, canonical source, rows at every level, print, order. As its text says, legality is used only in the first line. No error.
 * Axioms of both: the three standard ones. Kernel replay repeated here: both accepted (`scratch/kernel.log`).
 * The daggers on `same_read` and `no_relation` in `lanes/main/mixed/EXPOSITION.md` can go. "(hand, `rows-recognized/NOTE.md`, no second reader)" becomes "(hand, `rows-recognized/NOTE.md`; second reader `audit-combined-18`)".

## 8. Suggested text

**lanes/main/agents-2026-12-23/rows-recognized/NOTE.md**, Lemma E*. Old:

> the new value is ≤ (S+C)·ω^X < S′·ω^γ, since C·ω^X ≤ ω^(C+X) and C+X < γ. ∎

New:

> the new value is ≤ (S+C)·ω^X + C < S′·ω^γ, since C·ω^X ≤ ω^(C+X), C+X < γ and S′·ω^γ is a power of ω. ∎

The same file, Lemma 1. Old:

> **Lemma 1.** *The sum of a word is the sum of the values of its trees*, where

New:

> **Lemma 1.** *The sum of a word is equivalent (≡) to the sum of the values of its trees* (not equal, if two kids have different, equivalent values), where

The same file, Lemma 1, before the sign ∎. Old:

> Later joins only make this exponent larger or leave it. ∎

New:

> For nested joins see `../audit-combined-18/NOTE.md`, section 2. ∎

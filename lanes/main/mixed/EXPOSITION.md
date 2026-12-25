# Mixed: a language of tapes in which ranks can be read, compared and named

For a mathematician who knows ordinals and has heard of elementary embeddings, but not of Qi's tapes. State of 24 December 2026.

A name in brackets is a theorem (or definition) in Lean, in a module of `lean/LogicUnity/CrossRepo/`; *(hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem, a dagger † a theorem whose statement was read only by the session that wrote it. All authors and readers were sessions of one language model; no outside reader has gone through the page (who has read what: Appendix C).

## 0. The question and the answer in short

**Asked.** Qi's *tapes* are finite tables of numbers that describe how elementary embeddings move finitely many critical points. Each tape can have an ordinal, its *rank*. Is there a class of tapes that behaves like a good ordinal notation: a program recognizes the class, compares ranks, finds a standard form? And does it also behave like Carlson's *patterns of resemblance*, where each finite pattern has a least copy among the things it describes *(source)*?

**Proved.** For the class *Mixed* the first question has the answer yes, with no large cardinal hypothesis (section 3). Its ranks lie between two explicit ordinals C (section 2) and H (section 3). The set of its ranks has order type τ, the least fixed point of ξ ↦ φ(1,0,0,ξ). There is also a proof without ranks that the standard forms have no infinite descending sequence. It uses a form of Kruskal's theorem for finite trees and otherwise only the weak theory RCA₀; Lean proves that RCA₀ derives it, for the simplest base and also for every base that meets two simple conditions; all bases of the library meet them (section 5).

**Not proved.** The second question is open. That a Mixed tape has a least copy is known for none; it is known only for the common beginning of all of them, which is itself not Mixed. The question waits for values of critical points that are open in the literature (section 4). And Mixed is not all tapes: there are valid tapes with ranks that no Mixed tape has.

**So** Mixed is a notation system with a well-understood order. It is not yet a finished calculus of embeddings (section 7).

## 1. Tapes and ranks

**Tapes.** A row is a strictly increasing list of numbers with a *step*; we write `(0,1,2,3,4,5)/3`, and leave the step out where the length forces it. A **tape** is a finite list of rows, numbered from 1. It is **valid** if it begins with `(0,1,2)(0,1,2,3)`, row i has at least three entries and ends in i, i+1, and the step fits the length (l for length 2l+1; 1 for length 4; l or l−1 for an even length 2l > 4) [`Plain.valid_iff`]. The notion is due to Qi, "Notes on Laver tables", arXiv 2501.06733 *(source)*.

**What a row means.** Think of an elementary embedding k and of points p₀ < p₁ < p₂ < …, critical points of embeddings. The row (x₀,…,x_m) with step l says: the critical point of k is the point number x₀, and k sends the point number xᵢ to the point number xᵢ₊ₗ.

**Ranks.** Let P be a valid tape and t its last row, with step l. Two operations are needed.

- *Copying.* Let a < b be the entries of t at the places l+2 and l+1 from the end (the last entry has place 1). If a = 0, the last row cannot be copied. Otherwise t is removed, and copies of the rows a, a+1, …, b−1 are appended, with their steps. In a copy an entry x ≥ a is moved up by d − a, where d is the last entry but one of t; an entry smaller than the first entry of t stays; any other x must occur in t and becomes the entry of t that stands l places after x. If it does not occur in t, the last row cannot be copied.
- *Completing* a row i of odd length 2l+1 > 3. Let p be the entry before its middle entry. Start with the middle entry, and go from a number x to the third entry from the end of row x, until a number ≤ p is reached. Let t₁ < … < t_u be the numbers met strictly between; if there are none, nothing changes. Write row i as A, M, i, i+1, where A has l entries; so M has l − 1 entries, and the first of them is the middle entry of the row. Row i is replaced by the rows A, t₁, …, t_r, M, i, …, i+r with step l+r, for r = 1, …, u, and then the row A, t₁, …, t_u, M, i, …, i+u+1 with step l+u. In all later rows the entries above i are moved up by u.

The first rule that applies gives the rank:

1. A tape with two rows has rank 0.
2. If the last row cannot be copied, the rank is that of P without the last row.
3. If the last row begins with 0,1,2 and has five entries, the rank is that of P without the last row, plus 1.
4. If the last row begins with 0,1,2 and has six entries and step 3, let a be its fourth entry; remove the row, and m times append the row (a, n+1, n+2), where n is the present number of rows, and copy; the rank is the supremum over m ≥ 1 of the ranks of these tapes, which must all have one.
5. Otherwise copy, then complete all rows of odd length greater than 3, from the last such row to the first (rows inserted on the way are left as they are), and take the rank of the result.

These definitions, word by word in Lean, are proved equal to those of the library on valid tapes [`Plain.plainRank_iff`]. A tape has at most one rank [`hasRankRaw_unique`].

*Example* (the tapes were computed with the definitions in Lean, `Ex.lean` in `lanes/main/agents-2026-12-23/pages-2/scratch/`). Write S for the tape `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem* of section 2. By the rules 3 and 1 it has rank 1. Take P = S `(0,1,2,3,4,5)/3`. Rule 4 applies, with a = 3:

| m | tape | rank, by the rules 3 and 1 |
|---|---|---|
| 1 | S `(0,1,2,4,5)` | 2 |
| 2 | S `(0,1,2,4,5)(0,1,2,5,6)(0,1,2,6,7)` | 4 |
| 3 | S `(0,1,2,4,5)(0,1,2,5,6)` … `(0,1,2,10,11)`, ten rows | 8 |

For m = 1 the row `(3,4,5)` is appended, and copying replaces it by a copy of row 3. Each further round doubles the number of rows after the second. So P has rank ω [`omega_pointer_rank`]. *For rule 2* take the tape `(0,1,2)(0,1,2,3)(0,3,4)`: here a = 0, so the last row is dropped, and the rank is 0. In S `(1,3,4,5)` the row to be copied is `(0,1,2,3,4)`; its entry 2 is not smaller than 1, not at least a = 3, and does not occur in `(1,3,4,5)`. So the last row is dropped here too, and the rank is that of S, 1. *For rule 5* take S `(2,3,4,5)`. Copying turns row 3 into the new row 4, `(0,1,3,4,5)`. Completing it inserts 2, and gives S `(0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)`.

**Does every valid tape have a rank?** Yes, *if* there is a nontrivial elementary embedding of some V_λ, λ a limit, into itself [`ranks_from_map`]; also *if* there is a normal measure on a well-order [`ranks_from_measure`]. Without such a hypothesis it is not known here. For Mixed tapes no hypothesis is needed.

## 2. The language Mixed

**The start.** All Mixed tapes begin with the three rows `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem*. The shortest Mixed tape is the **seed**, with eight rows:

    (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3

Its rank is **C**, a countable ordinal known from three other places: the ordinals that occur in least copies of finite patterns of order two (with ≤, ≤₁, ≤₂, without 0 and +) are exactly those below C [`core_is_segment`, `core_countable`], and C is the ordinal of a Buchholz notation and a value computed by Wilken [`height_is_buchholz`, `height_is_wilken`].

**Base steps.** Let F be a normal function whose values are ε-numbers. A *family of base steps for F* gives, for every j, a few rows that can be appended to a tape with j − 1 rows, and that change a rank z with ω^z = z into the next value of F above z. For j > 4 these are always the same rows, except that the numbers from j on move with j. Lean calls this hypothesis `Jumps T F`; we write "for every base". It is a condition on tables, not a large cardinal, and it can be met: the two rows

    (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3

do it for F(x) = ε_x [`epsilon_member`]. This is **the base ε**. A reader may think of this base only.

**Terms.** Mixed tapes are written from terms of three kinds.

- *seed*: the tape above.
- *raise t*: write the term t, but with longer base steps: those for the function F⁺ instead of F [`rank_raise`]. The *Veblen function over F* is the usual one with transfinitely many places, started with F instead of ξ ↦ ω^ξ. F⁺ enumerates the ordinals a with F(a) = a such that for every q < a the Veblen function over F, with a at place q and 0 elsewhere, has the value a [`large_mem`]. For F = ε one can take the usual Veblen function (over ω^ξ) and a > 0 instead [`large_range`]; the first value of F⁺ is then the least such a, which the library takes as the definition of the large Veblen ordinal [`large_zero`].
- *move p q (k₁,…,k_d) w*: first write p; let x be its rank and y the rank of q. Consider the Veblen function over F with the coefficient y at place x, and count its values above x, from 0 on. The rank of the new tape is the value number a, where a is computed from the ranks of the kᵢ by the finite word w, whose letters point to the kᵢ or back to earlier letters [`move_eq`]. (Places are counted from 0, without the argument of the function.)

*How the word gives a* [`amount_atom`, `amount_copy`]. The letters 0, …, d−1 stand for k₁, …, k_d. The letter d + i points back to the letter number i of the word, counted from 0; it must stand before the letter that points. The empty word gives 0. If the last letter stands for k, it adds the rank of k on the right. If the last letter points back to the letter number i, let t be the part of the word from there up to the last letter, without it. Replace the last letter and t by 2, 4, 8, … copies of t, where letters that point into t move with their copy; the value is the supremum of the values of these words. Examples with d = 1, where x is the rank of k₁: the words 0, 00, 01, 010, 011, 012 give x, x·2, x·ω, x·ω + x, x·ω², x·ω^ω *(checked in Lean, `Amt.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*.

*Example, over the base ε.* The term *move s s () ()*, with s the seed, no kᵢ and the empty word, has a tape of 24 rows: the eight rows of the seed, and then

    (3,4,9,10)(0,1,2,9,10,11)/3(3,4,9,11,12)(0,1,2,9,12,13)/3(3,4,9,11,13,14)/3(0,1,2,9,14,15)/3
    (0,1,2,13,15,16)/3(13,15,16,17)(13,15,16,17,18)(16,17,18,19)(0,1,2,17,19,20)/3
    (0,1,2,11,20,21)/3(11,20,21,22)(11,20,21,22,23)(21,22,23,24)(0,1,2,22,24,25)/3

*(computed, `Ex.lean`)*. Both p and q have rank C, and the empty word gives a = 0. So the rank is the first value above C of the Veblen function over ε that has the coefficient C at place C [`move_eq`].

*With a word that is not empty.* The term *move s s (s) 0* has 45 rows: the 24 rows above, and then a block of 21 rows for the letter 0,

    (3,4,25,26)(0,1,2,25,26,27)/3(3,4,25,27,28)(0,1,2,25,28,29)/3(3,4,25,27,29,30)/3(0,1,2,25,30,31)/3
    (0,1,2,29,31,32)/3(29,31,32,33)(29,31,32,33,34)(32,33,34,35)(0,1,2,33,35,36)/3
    (0,1,2,27,36,37)/3(27,36,37,38)(27,36,37,38,39)(37,38,39,40)(0,1,2,38,40,41)/3
    (0,1,2,25,41,42)/3(25,41,42,43)(25,41,42,43,44)(42,43,44,45)(0,1,2,43,45,46)/3

Now a = C, so the rank is the value number C of the same function. With the word 01 there is one row more, `(0,1,2,25,46,47)/3`. Its entry 25 is the number of the first row of the block to which the letter 1 points back; now a = C·ω *(both tapes computed, `Word.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*. So a letter that stands for a term costs a block of rows, and a letter that points back costs one row.

A term is *legal* if the letters of each word point to something. The tapes of legal terms are the **Mixed tapes**. The terms p, q, kᵢ can be arbitrary Mixed terms, also with *raise* inside; this nesting without bound is what "mixed" refers to.

## 3. What is proved

Except where a hypothesis is named, the statements hold for every base. None assumes a large cardinal.

**Ranks exist.** Every Mixed tape is valid and has a rank x with ω^x = x and C ≤ x < H [`mixed_ranked`]. H is defined below.

**Recognition.** A program accepts a table if and only if it is a Mixed tape [`tape_recognized`]; for the base ε the class is decidable in the sense of computability theory [`mixedOcc`]. The program reads the table and one of the base steps.  Recognition can be done with a number of steps that is polynomial in the number of rows, for the base ε and for all base steps without a row that begins with 0,1,2,3 (Appendix A).

**Comparison.** A program takes two tables, answers exactly if both are Mixed [`compare_answers`], and its answer (less, equal, greater) is the comparison of the ranks [`compare_right`]. The two tapes may be written over different base steps, but for the *same* function F. For the base ε there is a computable function in the sense of mathlib that decides for two Mixed tapes whether the first rank is at most the second [`mixed_compare`]; about its answers on other tables this theorem says nothing. For the base ε this, too, can be done with a polynomial number of steps (Appendix A). For two different functions F and G the ranks of one term can be different ordinals, but two legal terms compare in the same way over both [`mixed_agree`].

**Canonical representatives.** Every Mixed tape can be rewritten into a *canonical* tape of the same rank [`canonical_exists`], and two canonical tapes of the same rank are equal [`canonical_unique`]. The canonical term has least *depth*: no term whose rank is at least as large has a smaller number of nested *raises* [`canonical_least_depth`]. "Least" does not refer to the number of rows here, and it has nothing to do with least copies. But the canonical tape is also a shortest one: no Mixed tape of the same rank over the same base steps has fewer rows [`canonical_shortest`]; so rewriting never makes a tape longer [`rewrite_len`].

**Change of the base.** Replacing the base steps by those of any other base is an isomorphism between the orders of canonical tapes [`base_change`].

**The order type.** The canonical tapes, ordered by their ranks, have type

> τ = the least ξ with φ(1,0,0,ξ) = ξ

for every base [`positions_type`, `positions_type_all`]. Those of depth at most n form an initial segment of type Gⁿ⁺¹(0), where G(ξ) = φ(1,0,0,ξ) [`depthSegment`, `type_low`]. Here φ is Veblen's function of four arguments, with φ(0,0,0,ξ) = ω^ξ.

**The supremum of the ranks** is another number. Let F₀ = F, Fₙ₊₁ = Fₙ⁺, and let Hₙ be the first value of Fₙ₊₁ above C. Then **H** = supₙ Hₙ. It is the least ordinal above C that all Fₙ fix [`height_least`], and the ranks of Mixed tapes are cofinal in it [`cofinal`]. So τ counts which ranks occur, and H says how far they reach; there are gaps, for example between C and the next ε-number.

**Names.** For the base ε, one partial recursive function takes a table alone, halts exactly on the Mixed tapes, and returns a finite name for the rank [`mixed_named`]. No bound for the running time of this function is proved. (The canonical tape is another name of the rank among Mixed tapes, and it is found with a polynomial number of steps; Appendix A.) For every base:

- There is a name for each Mixed tape and for no other table [`chain_name_domain`]. It is a pair of numbers (n, c): n stands for one of a sequence of fixed tapes, and c for a path through the rules from it to a tape whose rank is a successor x + 1; the pair denotes x. The name denotes the exact rank of the Mixed tape, n is as small as possible, and names are compared by a program [`chain_name_exact`]. Two Mixed tapes have the same name if and only if they have the same rank [`chain_name_equal`].
- An ordinal can have many names. Give each canonical tape the *first* name of its rank (least n, then least c). Then the order of these names is the order of the canonical tapes [`chain_name_order`]. The pairs denote exactly the ordinals below H [`spectrum`], also those that are no Mixed ranks; above each pair that denotes something lies the first name of a canonical tape with the same n [`chain_name_cofinal`].
- A second program returns names as short lists instead of pairs of large numbers. What it returns is right [`runs_right`], and it answers on every Mixed tape if it is given enough time [`runs_total`]; one run is checked inside Lean [`run_example`].

**A well-quasi-order.** Say that U is *covered* by V if the term that the program reads from U embeds, as a labelled finite tree, into the term that it reads from V. In every infinite sequence of Mixed tapes, even over varying bases, some tape is covered by a later one; no hypothesis is needed [`tapes_wqo`]. If U is over F, V over G, F ≤ G everywhere, and U is covered by V, then the rank of U is at most that of V [`tapes_wqo_monotone`]. This relation is about terms: it does not say that the rows of U appear among those of V. For canonical tapes over the base ε a larger relation can be read from the rows alone (section 5); that it is larger is *(hand, `agents-2026-12-23/rows-cover/PROOF.md`, Lemma G, no second reader)*.

**A use.** Carlson's *infinitary propositional calculus with ranks* is a proof system for propositional formulas with infinite conjunctions and disjunctions. (It prepares his ranked β-calculi, which are about first-order formulas and are not treated here.) A step may have infinitely many premises, and each line of a derivation carries an ordinal, its rank; each premise must have a smaller rank than the conclusion. Derivations with infinitely long branches are not excluded beforehand; the ranks exclude them. The canonical tapes can serve as ranks. Only their order is used: a tape is a label that gets smaller from a conclusion to its premises, and what its rows say about embeddings plays no part. The ordinals below the order type of the canonical tapes can be replaced by these tapes: a sequent is derivable with a tape as rank if and only if it is derivable with the position of the tape as rank [`beta_ranks`]. Some sequents need larger ordinals. If a sequent has a derivation with rank u and cuts bounded by v, it has one without cuts whose rank is a tape computed from the depths of u and v [`beta_cut_free`]. The empty sequent has none [`beta_consistent`], and an order on the canonical tapes over the base ε is well-founded if and only if this holds for ranks in that order [`beta_reversal`]; this is true of any relation on any set and comes from the rule that repeats a sequent with a larger rank. These theorems say that derivations exist; there is no program that transforms them.

**Tapes outside Mixed.** Mixed does not exhaust the ranks of valid tapes. The following are ranks of valid tapes and not of Mixed ones:

- C + 1 [`succ_attained`, `missed_succ`]. This is no surprise, since all Mixed ranks are ε-numbers;
- every Hₙ [`heights_attained`, `missed_heights`];
- H itself [`attained`, `peak_outside`], for the base ε with a tape of 17 rows [`peak_rows`].

The supremum of the ranks of valid tapes that have a rank is at least H + ε₀ [`all_room`]. How large it is, is open.

## 4. Mixed tapes and embeddings: what is open

Section 3 speaks about ranks. A calculus in Carlson's sense must also speak about copies, here about points moved by actual embeddings.

**Charts.** Take one embedding j and all embeddings obtained from j by applying one to another, the *words* in j. In terms of the finite Laver tables one can test whether a list of n + 2 numbers places the points of a tape with n rows on critical points of such embeddings so that every row is true. Such a list is a *chart*; the number i stands for the critical point of the 2ⁱ-th left power of j (the left powers are j, j·j, (j·j)·j, …) [`Admitted`, `named`]. *The test.* Row by row: put the numbers of the list for the entries of the row, which gives y₀ < … < y_m, and let l be the step. The row passes if there is a word w in j whose critical point has the number y₀ and which sends the point number yᵢ to the point number yᵢ₊ₗ for all i with i + l ≤ m. It is enough to look at 2ᴺ words, one for each element of the Laver table with 2ᴺ elements, where N is larger than all yᵢ, and to compute in this table [`solve_iff`, `witness_iff`]. Example: for the stem and the list 0, 1, 2, 4, 256, the first two rows ask for a word that sends 0 to 1, 1 to 2 and 2 to 4; j itself does. The third row asks for a word with critical point 0 that sends 0 to 2, 1 to 4 and 2 to 256. The definition is finite. That actual embeddings stand behind it needs an embedding j, that is, a large cardinal.

**Hypothesis T.** Some statements below assume that *Laver's function F is total*. This is a statement about finite tables. *If* there is a nontrivial elementary embedding of some V_λ, λ a limit, into itself, then T holds [`rank_total`] (Laver's theorem). A proof without large cardinals is not known *(from memory)*.

- *If T holds*, every Mixed tape over the base ε has a chart [`mixed_occ`], and a program lists its finitely many minimal charts [`mixed_front`]. (Charts are compared place by place.)
- Without hypothesis: the stem has a *least* chart, [0, 1, 2, 4, 256] [`stem_chart`]. This is one tape with three rows, not itself Mixed.
- *If T holds*, every least chart of a Mixed tape begins with these five numbers [`mixed_fifth`].
- **Open:** if T holds, does every Mixed tape have a least chart? [`MixedLeast`, a definition]. The first case is the seed; it depends on exact critical points that are open in the literature *(source: Dougherty, arXiv math/9503204, §8)*.
- For all valid tapes the answer is no, *if T holds*: one with four rows has no least chart [`no_least`], so also *if* there is a nontrivial elementary embedding of a V_λ, λ a limit, into itself [`rank_no_least`]. That tape is not Mixed [`counter_not_mixed`].
- **A chart does not show its tape.** Each chart of a Mixed tape is also a chart of a valid tape that is not Mixed: the fifth row `(3,4,5,6)` can be replaced by `(0,1,2,4,5,6)/3` [`outside`]. The terms *move s s (s) 012* and *move s s (s) 011*, with s the seed, have tapes with 47 rows that differ in the last row only, `(0,1,2,46,47,48)/3` and `(0,1,2,25,47,48)/3`. The first has the larger rank, and each of its charts is a chart of the second [`fit_rank`, `fit_sub`]. The reason: a row (0,1,2,e,n,n+1)/3 that names an earlier row (0,1,2,c,e,e+1)/3 may as well name c [`link_tape`]. If T holds, such charts exist [`fit_chart`]. *(Lean: `agents-2026-12-23/mixed-sets`; second reader `audit-combined-32`.)*

## 5. The finite proof

That the canonical tapes are well-ordered follows from their ranks, which are ordinals from C on. The finite proof avoids ranks. This section says what it gives for Mixed; the theory RCA₀, all sentences, their readers and the controls are in `lanes/main/weak-base/EXPOSITION.md`, sections 1, 2, 5 and 6.

**What is not proved.**
- *The hypothesis KT(Σ) is not shown to be needed.* For the well-order of the canonical tapes no implication is reversed, and the strength of KT(Σ) is not known here. For another statement, that in every sequence of recognized tapes an earlier one is covered by a later one, the exact case of Kruskal's theorem is known; it is one for a smaller class of terms [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`]. For the same statement on canonical tapes only, that case is enough and a still smaller one is needed (one constant, symbols with one and three places) [`covc_between` in `RoadWeakBaseKcnSen.lean`]; the exact case is open. For the well-order alone the smaller one is enough [`gf_nd_prv` in `RoadWeakBaseWoKruskalSen.lean`]; whether it is needed is open.
- *No derivation in RCA₀ is written down.* Lean proves that one exists.
- *The theorem does not test its own definitions.* Its proof that nothing descends uses of the parser only that it is a function of the model; with a wrong parser this part would still be true, but about other objects. That it speaks about the right tapes rests on reading the definitions, and on proofs that for the ordinary numbers they are those of the library [`nat_main`].
- *No outside reader has gone through the Lean definitions.* The short paper proof (`finite-paper/PROOF.md`) was read once by another model, on 25 December: no wrong step, complete after small repairs; the repairs have not been read by a second reader.

**KT(Σ).** Take terms built from four constants a₀,…,a₃ and four symbols b₀,…,b₃ with three arguments each. Let s ⊴ t mean: s = t is a constant, or s ⊴ an argument of t, or s and t begin with the same symbol and the arguments of s embed into those of t, first into first, second into second, third into third. KT(Σ) says: every infinite sequence of such terms has i < j with tᵢ ⊴ tⱼ. This is a true special case of Kruskal's theorem [`Four.wqo`].

**Theorem (Lean), base ε.** RCA₀ derives: the canonical tapes are linearly ordered; and if KT(Σ) holds, no infinite sequence of them descends [`rca_main`]. For the second part a smaller case is enough, that for the terms over one constant and symbols with one and three places [`gf_cod_prv` in `RoadWeakBaseWoKruskalSen.lean`; no second reader yet]. In other words, both hold in every model of RCA₀ [`cod_lin`, `kt_wo`], also in those with "nonstandard" numbers after 0, 1, 2, …, where a tape can have nonstandard length. "Canonical tape" and "descending" are statements about number codes, and the order is given by the comparison program; no ordinal occurs.

RCA₀ is the usual weak base theory of reverse mathematics: computable sets, and induction for Σ⁰₁ formulas. For the ordinary numbers the theorem is no news, since ranks prove more; there only the proof says something. In other models ranks are not available.

**Every base.** The same holds over every base: the order of the canonical tapes is the order of the values of their terms and does not depend on the base *(hand, `agents-2026-12-23/any-base/PROOF.md`; second reading, by a session of the same model, without an error: `audit-combined-16`)*. It is also in Lean, in every model of RCA₀: over every base the canonical tapes are a set of the model and a linear order, and KT(Σ) makes them a well-order [`Bat.tp_Lin`, `Bat.tp_WO`, `Bat.change`; read by `audit-combined-20`]. "For every base" is one sentence there, with the base as a set variable, and RCA₀ derives it from KT(Σ) [`Uni.kt_stpWO_prv`]. The two conditions on a base are that the number of its rows is constant and not 0, and that its first row begins with 3; every base of the library has both. The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`]. Here too the smaller case is enough; and the well-order over every base is equivalent over RCA₀ to: no sequence of canonical tapes over ε descends [`gf_stp0WO_prv`, `nd_stp0WO_prv` in `RoadWeakBaseGfSen.lean`; no second reader yet].

**The proof** has three steps. (a) Each tape is sent to the tree of its term; so KT(Σ) gives, in a sequence of tapes, one that is covered by a later one [`cov_good`]. (b) A covered tape is not larger than the covering one [`cov_clash`]. (c) The comparison is transitive [`cLt_trans`]; so in a descending sequence each later tape is smaller than each earlier one, against (b). The work is in (b) and (c), which must be proved by induction on finite objects, without ranks, and in checking that all functions, the parser included, are primitive recursive.

**Covering, seen in the rows.** Two terms with the same rows have the same tree, up to raises in front of a seed, so covering is a relation between tapes, whichever term the parser finds [`tree_rows`, `cov_tre`]. For canonical tapes there is also a relation without trees and without a parser. From the rows one reads a list of *kept* rows, each with a label (its shape and that of a row it names) and a depth; the others repeat a part of the tape before them. U ⊑ V means: an increasing map from the kept rows of U to those of V respects labels, nesting, and the parents of certain rows. It compares labels and depths, not the numbers in the rows. If U ⊑ V, then V is not before U [`not_before`]; in every infinite sequence of canonical tapes some U ⊑ a later V [`rcov_wqo`]; a program decides ⊑ [`rcovB_iff`]. All this is for the base ε and the ordinary numbers; over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*.

In every model of RCA₀ there is a relation of the same kind with another map. For tapes that are not canonical ⊑ does not work, but another relation read from the rows does. Both: Appendix B.

**Is KT(Σ) the right hypothesis?** It follows in RCA₀ from Kruskal's theorem for trees with at most three children at each node and labels from a well-quasi-order [`Kru.kt_of_ktl`]. That theorem is equivalent over RCA₀ to "if X is a well-order, so is ϑ(Ω³·X)" *(source: Buriola and Weiermann, arXiv 2511.11196v2, Theorem 3.1; its proof was not checked here)*. So this is an upper bound for KT(Σ). It is not shown here that KT(Σ) follows from the well-ordering of the canonical tapes, nor what KT(Σ) is equivalent to.

## 6. What this cannot show

- **Nothing about embeddings follows from section 3.** The theorems there compare, rewrite and name finite tables and their ordinals. A program that knows only the terms would do the same. The words "least" and "canonical" there refer to terms, not to copies.
- **"Mixed passes the test" would be the wrong summary.** The project has a formal test for a calculus of patterns and copies. If one takes the rank of a tape as its only point, Mixed passes it, and so does every computable list of constants; this shows nothing. With charts as copies, the test is open.
- **Ranks are not all.** Statements about Mixed say nothing about valid tapes in general: neither that they have ranks, nor that these are bounded by H (they are not).
- **The finite proof bounds, it does not measure.** It gives "KT(Σ), and already the case for one constant and symbols with one and three places, is enough for the well-ordering of τ". It gives no exact strength, no independence result, and nothing about the ordinals C and H, since τ is a type of codes.
- **The calculus with ranks is a use of the order,** not of tapes: any presentation of the same well-order would serve.

**What is standard** *(from memory, not looked up)*: Veblen functions with transfinitely many places are Veblen's and Schütte's; Kruskal's theorem, and the passage from a well-quasi-order to a well-order, are classical; Laver tables and critical points of words in j are due to Laver, Dougherty and Jech; RCA₀ is treated in Simpson's book. The tapes are Qi's; the ordinal C is Carlson's and Wilken's. Particular here: the language Mixed, its programs, and that all of this is checked by machine.

## 7. What is missing for "finished"

The project calls a level finished if six requirements are met (`ROADMAP.md`). For Mixed:

1. **A recursive finite calculus with four results** (occurrence, least copies, comparison, agreement): occurrence decidable, *if T holds*; ranks compared, and in the same way over all bases; least copies open (`MIXED-MINIMA`, blocked row 11).
2. **Which embeddings the patterns recover:** open (`RECOVER`, blocked row 12).
3. **Comparison under iteration:** only among critical names, and there for a simple reason. Apply an embedding k to j; the new stage has the generator k·j, and k maps the critical names of j to those of k·j. If each stage uses the embeddings generated by its own generator, then a tuple of names is a copy of a tape at the first stage exactly if its image is one at the second [`MixedItc.copy_app`, `Iteration.copy_iff`], and any two actions on any two well-orders have the same copies [`copies_same`]. This holds for every tape, because being a copy depends only on the numbers of the names. Nothing is assumed about j except the laws of application and composition; that there is such a j is known only from T or from a large cardinal. If the embeddings of the first stage stay the witnesses, a copy whose points are moved to names remains a copy [`copy_keep`] (if T holds, they always are [`copy_keep_F`]), but new copies appear: for the stem the names 0, 1, 2, 4, 5 are no copy, and a suitable k moves them to 0, 1, 2, 4, 256, which are one [`stem_change`]. Whether this happens for Mixed tapes themselves is not shown. *(Lean: `agents-2026-12-23/mixed-iteration`; read by `audit-combined-31`, where the numbers of this example are a theorem of their own, `stem_numbers`.)* Whether this meets the requirement is not decided. The change of the base is not an iteration of embeddings.
4. **Strength from both sides:** the type τ is exact; two relative bounds for the covering principle over the base ε, "in each sequence of canonical tapes one is covered by a later one" (section 5). KT(Σ) implies it [`cov_good`], and it implies that no sequence of canonical tapes, the notation for τ, descends [`no_descent_of_good`]. Lean proves that RCA₀ derives both [`kt_cov_prv`, `cov_nd_prv`]. One implication goes on from there: RCA₀ derives that, if no sequence of canonical tapes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv`; read by `audit-combined-29`], and the same for notations below Γ₀ and below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv`; read by `audit-combined-30`]. No exact strength.
5. **A use in a proof:** the calculus with ranks of section 3; it has not been judged against this requirement.
6. **Few patterns of each size that describe all finite sets of points, or a representation theorem:** the first way fails for charts: there are finitely many tapes of each length [`charts_few`], but no chart contains the names 0, 2 and 3 [`apart`]. For the second way there is a proposal which sets count as closed, for all valid tapes and not yet for Mixed [`Clo`, `closed_iff`], and no representation theorem. For Mixed a description of the charts on points, with a reason of its own, is not known (section 4, last item).

Beyond Mixed: names and comparison for larger classes of tapes, all with ranks below H for the base ε, are described in `lanes/main/cross-root/EXPOSITION.md`; the size of the ranks of all valid tapes is open (`RANK`, blocked row 3).

This page makes no statement about consistency strength. It claims no novelty.

## Appendix A. Bounds on numbers of steps

The programs of section 3 that have a polynomial bound, and what is known without one. ℓ and m are numbers of rows, b is the number of rows of a base step.

| Task | Bound | Name |
|---|---|---|
| Recognition, if no row of the base steps begins with 0,1,2,3 | 20·(2ℓ+b+20)⁶ | [`decodeFast_cost`] |
| Comparison of two terms already read and evaluated | 2·ℓ·m calls | [`calls_cmp`] |
| Comparison of two tables, base ε | 85·(2(ℓ+m)+24)⁶ | [`cmpQi_cost`] |
| Canonical tape, base ε | 54·(2ℓ+22)⁶ | [`canonQi_cost`] |

*Recognition.* If no row of the base steps begins with 0,1,2,3, as for the base ε, there is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`]. A step stands for a pass over a row, up to a fixed factor; that the count covers the work was checked by reading the program, not in Lean. The same recursion without a table seems to be exponential [computation].

*Comparison.* Once two tapes with ℓ and m rows are read as terms and evaluated, comparing them takes at most 2·ℓ·m calls of the functions on terms and sums, comparisons of notations below ε₀ not counted [`calls_cmp`]. The evaluation of the words is exponential if it is run as written [`script_size`]. A program that stores the values of the exponents avoids this: from two tables to the answer it counts at most 85·(2(ℓ+m)+24)⁶ steps for the base ε, comparisons of notations included, and its answer is that of the program above on all inputs [`cmpQi_eq`, `cmpQi_cost`].

*Canonical tape.* The canonical tape is another name of the rank among Mixed tapes; a program with a step counter computes it in at most 54·(2ℓ+22)⁶ steps, and it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq` with `tape_recognized`; `canonQi_cost`].

## Appendix B. Covering in the rows: other models, and tapes that are not canonical

These paragraphs continue "Covering, seen in the rows" in section 5.

*In every model of RCA₀* there is a relation of the same kind but with another map: it sends the first rows of the pieces, the first rows of the *kid blocks* and the *link rows* of U to such rows of V (all three are explained below), and it follows pointers that are found from the names in the rows. If U and V are canonical and U is covered by V in this sense, then V is not before U [`Rcm.rcv_clash`]; and KT(Σ), the case of Kruskal's theorem used in the finite proof, gives a pair U, later V, in every sequence of canonical tapes of the model [`Rcm.rcv_good`].

*Pieces, kid blocks, link rows.* A *piece* is what one `move` adds behind the tape of its first term p; if a term is copied, its pieces are copied with it. A *kid block* is the block of a letter that stands for a kᵢ, and the row of a letter that points back is a *link row* (some other rows that begin with 0 count as link rows, too). In the example `move s s (s) 01` of section 2 there is one piece, the rows 9 to 46; in it the rows 25 to 45 are a kid block, and row 46 is a link row. The tape of `move t s () ()` with t = `move s s () ()` has 56 rows. Its pieces begin in the rows 9, 25 and 36: the piece of the inner term t, that of the outer term, and in this the copy of the first. The definition does not mention terms: the first row of a piece is found from the lengths of the rows and the numbers in them *(definition: `agents-2026-12-23/rows-cover-models/NOTE.md`, "The relation"; the example, and the description by terms on 826 canonical terms, were computed, `pages-shape/scratch/pieces.py`)*.

*Tapes that are not canonical.* For them the rule "if U is covered by V, then V is not before U" fails, and not only for ⊑: two Mixed tapes with 68 rows have the same kept rows, labels and depths, and one is before the other [`same_read`, `no_relation`]. They differ in the last row, which names another earlier row. If the nesting is computed from what the rows name, there is a relation of this kind for all Mixed tapes: if it holds from U to V, then V is not before U [`rs_not_less`]; every infinite sequence has a pair U, later V, for which it holds [`rscov_wqo`]; a program decides it [`rscovB_iff`]. The map keeps the order of the rows in this nesting, not that in the tape; the proof of the first statement uses that the order of values is well-founded, that of the second does not, so the two together are no new proof of it. On canonical tapes the nesting is the one from before [`readS_can`]; there the relation is contained in ⊑ [`rcov_of_rscov`], but not equal to it [`rcov_not_rscov`]. Second reader: `audit-combined-18` (the paper proof for all Mixed tapes, `rows-recognized/NOTE.md`), `audit-combined-23` (its modules), `audit-combined-24` (`Rcm.*`), `audit-combined-27` (the last three names).

## Appendix C. Who has read what

A dagger † marks a theorem whose statement was read only by the session that wrote it; the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit`, `audit-mixed`, `audit-combined-8`, `-9`, `-13`, `-14`, `-16`, `-18`, `mixed-page-2` and others; and `lanes/astra/R-roadmap-2`). All these sessions were of one language model; no outside reader has gone through the page. Two files print the statement and the axioms of every name on this page: `PageM.lean` in `lanes/main/agents-2026-12-23/mixed-page-2/scratch/`, for the names added later `PageN.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`, and for the last ones `PageP.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`. This page replaces the assessment of 19 December 2026 as far as Mixed is concerned.

For section 5:

| Part | Grade | Read by |
|---|---|---|
| The paper proof, base ε: `agents-2026-12-23/finite-proof-second/PROOF.md`; a text for an outside reader: `finite-paper/PROOF.md` | *(hand)* | `finite-proof-audit`, `-second`, `-third`; no wrong step found. The second text: `paper-read`, `read-section-10`, and once another model (`lanes/astra/R-finite-proof-read`), no wrong step, small repairs |
| Steps (a), (b), (c) and linearity for the ordinary numbers, without ranks of tapes [`covers_iff_emb`, `covers_clash_free`, `before_trans_free`, `before_linear`] | Lean | `audit-10`, `audit-mixed` |
| In every model of RCA₀, and as sentences, base ε | Lean | `audit-finite-1`, `audit-finite-2`, `audit-final`; row by row in `weak-base/EXPOSITION.md` |
| Trees of rows [`tree_rows`, `cov_tre`]; ⊑ | Lean | `audit-combined-9`; `audit-combined-13` |
| Every base | *(hand)*, and Lean | `audit-combined-16` (the paper proof, and an earlier version in Lean with one more condition), `audit-combined-20` (the present statements in Lean) |

## Sources

The data are taken from the papers named or from lists of references in papers that the project has as text; they were not looked up again.

- R. Qi, *Notes on Laver tables*, arXiv 2501.06733.
- R. Laver, *The left distributive law and the freeness of an algebra of elementary embeddings*, Adv. Math. 91 (1992), 209–231; *On the algebra of elementary embeddings of a rank into itself*, Adv. Math. 110 (1995), 334–346.
- R. Dougherty and T. Jech, *Finite left-distributive algebras and embedding algebras*, Adv. Math. 130 (1997), 201–241; arXiv math/9209202.
- T. J. Carlson, *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124. *Ranked β-calculi I: Framework*: a draft, cited so by Wilken (2021).
- G. Wilken, *Pure patterns of order 2*, Ann. Pure Appl. Logic 169 (2018), 54–82, arXiv 1608.08421; *Pure Σ₂-elementarity beyond the core*, Ann. Pure Appl. Logic 172 (2021), 1–93, arXiv 1710.01870.
- J. B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*, Trans. Amer. Math. Soc. 95 (1960), 210–225.
- G. Buriola and A. Weiermann, *Ordinal analysis of well-ordering principles, well quasi-orders closure properties, and Σₙ-collection schema*, arXiv 2511.11196v2.
- S. G. Simpson, *Subsystems of second order arithmetic*, 2nd edition, Cambridge University Press, 2009.
- O. Veblen, *Continuous increasing functions of finite and transfinite ordinals*, Trans. Amer. Math. Soc. 9 (1908), 280–292.
- K. Schütte, *Kennzeichnung von Ordnungszahlen durch rekursiv erklärte Funktionen*, Math. Ann. (1954), 15–32.

To be looked up: the title of Dougherty's paper arXiv math/9503204 (section 4); which paper of Buchholz has the notation meant in section 2.

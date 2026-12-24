# Mixed: a language of tapes in which ranks can be read, compared and named

For a mathematician who knows ordinals and has heard of elementary embeddings, but not of Qi's tapes. State of 24 December 2026, morning.

A name in brackets is a theorem (or definition) in Lean, in a module of `lean/LogicUnity/CrossRepo/`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem. A dagger † marks a theorem whose statement was read only by the session that wrote it; the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit`, `audit-mixed` and others; and `lanes/astra/R-roadmap-2`). The file `Names.lean` in `lanes/main/agents-2026-12-23/audit-mixed/scratch/` prints the statement and the axioms of every name on this page. This page replaces the assessment of 19 December 2026 as far as Mixed is concerned.

## 0. The question and the answer in short

**Asked.** Qi's *tapes* are finite tables of numbers that describe how elementary embeddings move finitely many critical points. Each tape can have an ordinal, its *rank*. Is there a class of tapes that behaves like a good ordinal notation: a program recognizes the class, compares ranks, finds a standard form? And does it also behave like Carlson's *patterns of resemblance*, where each finite pattern has a least copy among the things it describes *(source)*?

**Proved.** For the class *Mixed* the first question has the answer yes, with no large cardinal hypothesis (section 3). Its ranks lie between two explicit ordinals C and H. The set of its ranks has order type τ, the least fixed point of ξ ↦ φ(1,0,0,ξ). For the simplest base there is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal's theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀ (section 5).

**Not proved.** The second question is open. That every Mixed tape has a least copy is known for one tape only, the shortest beginning; this waits for values of critical points that are open in the literature (section 4). And Mixed is not all tapes: there are valid tapes with ranks that no Mixed tape has.

**So** Mixed is a notation system with a well-understood order. It is not yet a finished calculus of embeddings (section 7).

## 1. Tapes and ranks

**Tapes.** A row is a strictly increasing list of numbers with a *step*; we write `(0,1,2,3,4,5)/3`, and leave the step out where the length forces it. A **tape** is a finite list of rows, numbered from 1. It is **valid** if it begins with `(0,1,2)(0,1,2,3)`, row i has at least three entries and ends in i, i+1, and the step fits the length (l for length 2l+1; 1 for length 4; l or l−1 for an even length 2l > 4) [`Plain.valid_iff`]. The notion is due to Qi, "Notes on Laver tables", arXiv 2501.06733 *(source)*.

**What a row means.** Think of an elementary embedding k and of points p₀ < p₁ < p₂ < …, critical points of embeddings. The row (x₀,…,x_m) with step l says: the critical point of k is the point number x₀, and k sends the point number xᵢ to the point number xᵢ₊ₗ.

**Ranks.** Rules on finite tables produce from a valid tape nothing, or one other tape, or a sequence of tapes P₀, P₁, … ; accordingly the rank is 0, or the rank of the other tape or one more, or the supremum of the ranks of the Pₙ. The five rules are in `lanes/main/cross-root/EXPOSITION.md`, section 1; the definition there is proved equal to the one of the library on valid tapes [`Plain.plainRank_iff`]. A tape has at most one rank [`hasRankRaw_unique`].

**Does every valid tape have a rank?** Yes, *if* there is a nontrivial elementary embedding of some V_λ, λ a limit, into itself [`ranks_from_map`]; also *if* there is a normal measure on a well-order [`ranks_from_measure`]. Without such a hypothesis it is not known here. For Mixed tapes no hypothesis is needed.

## 2. The language Mixed

**The start.** All Mixed tapes begin with the three rows `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem*. The shortest Mixed tape is the **seed**, with eight rows:

    (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3

Its rank is **C**, a countable ordinal known from three other places: the ordinals that occur in least copies of finite patterns of order two (with ≤, ≤₁, ≤₂, without 0 and +) are exactly those below C [`core_is_segment`, `core_countable`], and C is the ordinal of a Buchholz notation and a value computed by Wilken [`height_is_buchholz`, `height_is_wilken`].

**Base steps.** Let F be a normal function whose values are ε-numbers. A *family of base steps for F* gives, for every j, a few rows that can be appended to a tape with j − 1 rows, and that change a rank z with ω^z = z into the next value of F above z. Lean calls this hypothesis `Jumps T F`; we write "for every base". It is a condition on tables, not a large cardinal, and it can be met: the two rows

    (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3

do it for F(x) = ε_x [`epsilon_member`]. This is **the base ε**. A reader may think of this base only.

**Terms.** Mixed tapes are written from terms of three kinds.

- *seed*: the tape above.
- *raise t*: write the term t, but with longer base steps: those for the function F⁺ instead of F [`rank_raise`]. F⁺ enumerates the ordinals a with F(a) = a such that for every q < a the Veblen function over F, with a at place q and 0 elsewhere, has the value a [`large_mem`]. For F = ε one can take the usual Veblen function (over ω^ξ) and a > 0 instead [`large_range`]; the first value of F⁺ is then the least such a, which the library takes as the definition of the large Veblen ordinal [`large_zero`].
- *move p q (k₁,…,k_d) w*: first write p; let x be its rank and y the rank of q. Consider the Veblen function over F with the coefficient y at place x, and count its values above x, from 0 on. The rank of the new tape is the value number a, where a is computed from the ranks of the kᵢ by the finite word w, whose letters point to the kᵢ or back to earlier letters [`move_eq`]. (Places are counted from 0, without the argument of the function.)

A term is *legal* if the letters of each word point to something. The tapes of legal terms are the **Mixed tapes**. The terms p, q, kᵢ can be arbitrary Mixed terms, also with *raise* inside; this nesting without bound is what "mixed" refers to.

## 3. What is proved

Except where a hypothesis is named, the statements hold for every base. None assumes a large cardinal.

**Ranks exist.** Every Mixed tape is valid and has a rank x with ω^x = x and C ≤ x < H [`mixed_ranked`†]. H is defined below.

**Recognition.** A program accepts a table if and only if it is a Mixed tape [`tape_recognized`]; for the base ε the class is decidable in the sense of computability theory [`mixedOcc`]. The program reads the table and one of the base steps. There is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps, one for each pass over a row: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`]. The same recursion without a table seems to be exponential [computation].

**Comparison.** A program takes two tables, answers exactly if both are Mixed [`compare_answers`], and its answer (less, equal, greater) is the comparison of the ranks [`compare_right`]. The two tapes may be written over different base steps, but for the *same* function F. For the base ε there is a computable function in the sense of mathlib that decides for two Mixed tapes whether the first rank is at most the second [`mixed_compare`]; about its answers on other tables this theorem says nothing. Once two tapes with ℓ and m rows are read as terms and evaluated, comparing them takes at most 2·ℓ·m calls of the functions on terms and sums, comparisons of notations below ε₀ not counted [`calls_cmp`]. The evaluation of the words is exponential if it is run as written [`script_size`]. A program that stores the values of the exponents avoids this: from two tables to the answer it counts at most 85·(2(ℓ+m)+24)⁶ steps for the base ε, comparisons of notations included, and its answer is that of the program above on all inputs [`cmpQi_eq`, `cmpQi_cost`]. For two different functions F and G the ranks of one term can be different ordinals, but two legal terms compare in the same way over both [`mixed_agree`].

**Canonical representatives.** Every Mixed tape can be rewritten into a *canonical* tape of the same rank [`canonical_exists`], and two canonical tapes of the same rank are equal [`canonical_unique`]. The canonical term has least *depth*: no term whose rank is at least as large has a smaller number of nested *raises* [`canonical_least_depth`]. "Least" does not refer to the number of rows here, and it has nothing to do with least copies. But the canonical tape is also a shortest one: no Mixed tape of the same rank over the same base steps has fewer rows [`canonical_shortest`]; so rewriting never makes a tape longer [`rewrite_len`].

**Change of the base.** Replacing the base steps by those of any other base is an isomorphism between the orders of canonical tapes [`base_change`].

**The order type.** The canonical tapes, ordered by their ranks, have type

> τ = the least ξ with φ(1,0,0,ξ) = ξ

for every base [`positions_type`, `positions_type_all`]. Those of depth at most n form an initial segment of type Gⁿ⁺¹(0), where G(ξ) = φ(1,0,0,ξ) [`type_low`]. Here φ is Veblen's function of four arguments, with φ(0,0,0,ξ) = ω^ξ.

**The supremum of the ranks** is another number. Let F₀ = F, Fₙ₊₁ = Fₙ⁺, and let Hₙ be the first value of Fₙ₊₁ above C. Then **H** = supₙ Hₙ. It is the least ordinal above C that all Fₙ fix [`height_least`], and the ranks of Mixed tapes are cofinal in it [`cofinal`]. So τ counts which ranks occur, and H says how far they reach; there are gaps, for example between C and the next ε-number.

**Names.** For the base ε, one partial recursive function takes a table alone, halts exactly on the Mixed tapes, and returns a finite name for the rank [`mixed_named`†]. No bound for the running time of this function is proved. (The canonical tape is another name of the rank among Mixed tapes; a program with a step counter computes it in at most 54·(2ℓ+22)⁶ steps, and it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq`, `canonQi_cost`].) For every base:

- There is a name for each Mixed tape and for no other table [`chain_name_domain`]. It is a pair of numbers (n, c): n stands for one of a sequence of fixed tapes, and c for a path through the rules from it to a tape whose rank is a successor x + 1; the pair denotes x. The name denotes the exact rank of the Mixed tape, n is as small as possible, and names are compared by a program [`chain_name_exact`]. Two Mixed tapes have the same name if and only if they have the same rank [`chain_name_equal`].
- An ordinal can have many names. Give each canonical tape the *first* name of its rank (least n, then least c). Then the order of these names is the order of the canonical tapes [`chain_name_order`]. The pairs denote exactly the ordinals below H [`spectrum`], also those that are no Mixed ranks; above each pair that denotes something lies the first name of a canonical tape with the same n [`chain_name_cofinal`].
- A second program returns names as short lists instead of pairs of large numbers. What it returns is right [`runs_right`], and it answers on every Mixed tape if it is given enough time [`runs_total`]; one run is checked inside Lean [`run_example`].

**A well-quasi-order.** Say that U is *covered* by V if the term that the program reads from U embeds, as a labelled finite tree, into the term that it reads from V. In every infinite sequence of Mixed tapes, even over varying bases, some tape is covered by a later one; no hypothesis is needed [`tapes_wqo`]. If U is over F, V over G, F ≤ G everywhere, and U is covered by V, then the rank of U is at most that of V [`tapes_wqo_monotone`]. This relation is about terms: it does not say that the rows of U appear among those of V.

**A use.** Carlson's ranked β-calculus is an infinitary proof system whose derivations carry ordinals. The ordinals can be replaced by canonical tapes: the same sequents are derivable [`beta_ranks`]. If a sequent has a derivation with rank u and cuts bounded by v, it has one without cuts whose rank is a tape computed from u and v [`beta_cut_free`]. The empty sequent has none [`beta_consistent`], and an order on canonical tapes is well-founded if and only if this holds for ranks in that order [`beta_reversal`]. These theorems say that derivations exist; there is no program that transforms them.

**Tapes outside Mixed.** Mixed does not exhaust the ranks of valid tapes. The following are ranks of valid tapes and not of Mixed ones:

- C + 1 [`succ_attained`, `missed_succ`]. This is no surprise, since all Mixed ranks are ε-numbers;
- every Hₙ [`heights_attained`, `missed_heights`];
- H itself [`attained`, `peak_outside`], for the base ε with a tape of 17 rows [`peak_rows`].

The supremum of the ranks of valid tapes that have a rank is at least H + ε₀ [`all_room`]. How large it is, is open.

## 4. Mixed tapes and embeddings: what is open

Section 3 speaks about ranks. A calculus in Carlson's sense must also speak about copies, here about points moved by actual embeddings.

**Charts.** Take one embedding j and all embeddings obtained from j by applying one to another. In terms of the finite Laver tables one can test whether a list of n + 2 numbers places the points of a tape with n rows on critical points of such embeddings so that every row is true. Such a list is a *chart*; the number i stands for the critical point of the 2ⁱ-th left power of j [`Admitted`, `named`]. The definition is finite. That actual embeddings stand behind it needs an embedding j, that is, a large cardinal.

**Hypothesis T.** Some statements below assume that *Laver's function F is total*. This is a statement about finite tables. *If* there is a nontrivial elementary embedding of some V_λ, λ a limit, into itself, then T holds [`rank_total`] (Laver's theorem). A proof without large cardinals is not known *(from memory)*.

- *If T holds*, every Mixed tape over the base ε has a chart [`mixed_occ`], and a program lists its finitely many minimal charts [`mixed_front`]. (Charts are compared place by place.)
- Without hypothesis: the stem has a *least* chart, [0, 1, 2, 4, 256] [`stem_chart`]. This is one tape with three rows, not itself Mixed.
- *If T holds*, every least chart of a Mixed tape begins with these five numbers [`mixed_fifth`].
- **Open:** if T holds, does every Mixed tape have a least chart? [`MixedLeast`, a definition]. The first case is the seed; it depends on exact critical points that are open in the literature *(source: Dougherty, arXiv math/9503204, §8)*.
- For all valid tapes the answer is no, *if T holds*: one with four rows has no least chart [`no_least`], so also *if* there is a nontrivial elementary embedding of a V_λ, λ a limit, into itself [`rank_no_least`]. That tape is not Mixed [`counter_not_mixed`].

## 5. The finite proof

That the canonical tapes over the base ε are well-ordered follows from their ranks, which are ordinals from C on. The finite proof avoids ranks.

**KT(Σ).** Take terms built from four constants a₀,…,a₃ and four symbols b₀,…,b₃ with three arguments each. Let s ⊴ t mean: s = t is a constant, or s ⊴ an argument of t, or s and t begin with the same symbol and the arguments of s embed into those of t, first into first, second into second, third into third. KT(Σ) says: every infinite sequence of such terms has i < j with tᵢ ⊴ tⱼ. This is a true special case of Kruskal's theorem [`Four.wqo`].

**Theorem *(hand)*.** RCA₀ proves: KT(Σ) implies that there is no infinite descending sequence of canonical tapes (base ε). RCA₀ proves without KT(Σ) that their order is a strict linear order.

**Theorem (Lean).** In every model of RCA₀: the canonical tapes are linearly ordered [`cod_lin`]; and if KT(Σ) holds in the model, no sequence of the model descends in them [`no_descent_codes`, `kt_wo`].

RCA₀ is the usual weak base theory of reverse mathematics: computable sets, and induction for Σ⁰₁ formulas. "Canonical tapes" and "descending" are statements about number codes, and the order is given by the comparison program; no ordinal occurs.

**"In every model of RCA₀"** means: in every world of numbers and sets of numbers in which the axioms of RCA₀ hold, also in those that have, after 0, 1, 2, …, further "nonstandard" numbers larger than all of these; what holds in all of them follows from the axioms alone and not from some other knowledge about the ordinary numbers. Nonstandard numbers are the real test here. In such a world there are tapes whose length is a nonstandard number, and for them "the program stops after finitely many steps" or "by induction" is worth only what the axioms give.

**The proof** has three steps. (a) Each tape is sent to the tree of its term; so KT(Σ) gives, in a sequence of tapes, one that is covered by a later one. (b) A covered tape is not larger than the covering one. (c) The comparison is transitive; so in a descending sequence each later tape is smaller than each earlier one, against (b). The work is in (b) and (c), which must be proved by induction on finite objects, without ranks, and in checking that all functions, the parser included, are primitive recursive.

**What is where.**

| Part | Grade | Read by |
|---|---|---|
| The whole proof over RCA₀: `agents-2026-12-23/finite-proof-second/PROOF.md` | *(hand)* | three readings, `finite-proof-audit`, `-second`, `-third`; the last one reconstructed every arrow; no reader found a wrong step. All readers were sessions of one model |
| Steps (a), (b), (c) and linearity as theorems about the standard numbers [`covers_iff_emb`, `covers_clash_free`, `before_trans_free`, `before_linear`, `wo_of_tree_wqo_free`]; if the trees of two members i < j of a sequence embed, the sequence does not descend at some place from i to j [`break_of_tree_pair`]. The proofs use no ranks of tapes; ordinals occur in them only for laws of arithmetic of notations below ε₀ | Lean | audit 10 and `audit-mixed`; the definitions agree with section 2 of the paper proof |
| In every model of RCA₀: if (a), (b), (c) hold for coded objects, there is no descending sequence [`no_descent`] | Lean | audited |
| In every model of RCA₀, for the actual codes: parser, printing, comparison and trees are functions of the model; (c) [`cLt_trans`]; no descent from KT(Σ) [`no_descent_codes`]. Notes: `agents-2026-12-23/finite-models`, `finite-tapes` | Lean | the definitions and the statement: `audit-finite-1`, no error found; a session of the same model |
| The same: (b) [`cov_clash`], linearity [`cod_lin`], both together with KT(Σ) [`kt_wo`]. Notes: `finite-models`, `finite-scripts` | Lean | statements, definitions and the lemmas below them: `audit-finite-2`, no error found; a session of the same model |
| The same: from KT(Σ), in each sequence of recognized tapes one is covered by a later one [`cov_good`], which is (a); if the trees of two members i < j embed, the sequence does not descend at some place from i to j [`break_src`]. Note: `finite-rest` | Lean | no second reader yet |
| The same: each printed tape is canonical, and there are no others [`cod_iff`]; sources with the same rows have the same value [`unique_reading`]. The theorems above do not need this. Note: `unique-reading/NOTE-tapes.md`, proof: `unique-reading/PROOF.md` | Lean | proof and statements: `audit-unique`, no error found; a session of the same model |
| The same: the tree of a source, without the raises in front of a seed, depends only on the rows [`tree_rows`]; so covering is a relation between the rows of two recognized tapes [`cov_tre`]. Control: with the order reversed, the statement that no sequence of canonical codes descends is refuted in RCA₀ [`rcdSent_not`]. Note: `rows-cover/NOTE.md` | Lean | no second reader yet |
| For canonical tapes: a covering relation that is a map of row positions, without trees; it excludes the order in the other direction [`not_before`], and it is a well-quasi-order [`rcov_wqo`]; a program decides it [`rcovB_iff`]. All on ℕ. `rows-cover-2/NOTE.md` | Lean | no second reader yet |
| The same relation over RCA₀, with good pairs from KT(Σ); and it fails for tapes that are not canonical (a pair with 83 rows each). `rows-cover/PROOF.md` | *(hand)*; the pair by computation | no second reader yet |

**What the theorem on models does not give.**
- *It does not test its own definitions.* The proof of `no_descent_codes` uses about canonical form, parser and printing only that they are functions of the model. With a wrong parser the theorem would still be true, but about other objects. That it speaks about the right tapes rests on reading the definitions, and on proofs that for the ordinary numbers they are those of the library [`cod_std`, `clt_std`, `cov_std`].
- *No derivation in RCA₀ is written down.* That one exists is proved in Lean: the theorem is one sentence of the language of RCA₀, true in every model, so derivable by the completeness theorem [`rca_main`, which joins `kt_cod_prv` and `lin_prv`].
- *KT(Σ) is a hypothesis*, and nothing is reversed (below).

Two warnings. The Lean theorem `wo_of_tree_wqo_free`, about the ordinary numbers, does not mention RCA₀, and as a statement it is empty of news: its conclusion is a theorem anyway, by ranks. Only its proof says something. For the theorem on models this is different, since ranks are not available there. And nobody has written the proof out in a formal system RCA₀, in Lean or elsewhere. By a decision of the project the paper proof may be used, with its grade, but counts as complete only after an independent reader has gone through every arrow. All readers so far were sessions of the model that wrote it, so whether this condition is met is open. A proof in Lean remains the aim.

**Is KT(Σ) the right hypothesis?** It follows from Kruskal's theorem for trees with at most three children at each node and labels from a well-quasi-order, in every model of RCA₀ [`Kru.kt_of_ktl`]. That theorem is equivalent over RCA₀ to "if X is a well-order, so is ϑ(Ω³·X)" *(source: Buriola and Weiermann, arXiv 2511.11196v2, Theorem 3.1; its proof was not checked here)*. This is an upper bound, and probably a generous one. No implication was reversed: nobody has shown that KT(Σ) follows from the well-ordering of τ, nor what KT(Σ) is equivalent to.

## 6. What this cannot show

- **Nothing about embeddings follows from section 3.** The theorems there compare, rewrite and name finite tables and their ordinals. A program that knows only the terms would do the same. The words "least" and "canonical" there refer to terms, not to copies.
- **"Mixed passes the test" would be the wrong summary.** The project has a formal test for a calculus of patterns and copies. If one takes the rank of a tape as its only point, Mixed passes it, and so does every computable list of constants; this shows nothing. With charts as copies, the test is open.
- **Ranks are not all.** Statements about Mixed say nothing about valid tapes in general: neither that they have ranks, nor that these are bounded by H (they are not).
- **The finite proof bounds, it does not measure.** It gives "KT(Σ) is enough for the well-ordering of τ". It gives no exact strength, no independence result, and nothing about the ordinals C and H, since τ is a type of codes.
- **The β-calculus is a use of the order,** not of tapes: any presentation of the same well-order would serve.

**What is standard** *(from memory, not looked up)*: Veblen functions with transfinitely many places are Veblen's and Schütte's; Kruskal's theorem, and the passage from a well-quasi-order to a well-order, are classical; Laver tables and critical points of words in j are due to Laver, Dougherty and Jech; RCA₀ is treated in Simpson's book. The tapes are Qi's; the ordinal C is Carlson's and Wilken's. Particular here: the language Mixed, its programs, and that all of this is checked by machine.

## 7. What is missing for "finished"

The project calls a level finished if six requirements are met (`ROADMAP.md`). For Mixed:

1. **A recursive finite calculus with four results** (occurrence, least copies, comparison, agreement): occurrence decidable, *if T holds*; ranks compared, and in the same way over all bases; least copies open (`MIXED-MINIMA`, blocked row 11).
2. **Which embeddings the patterns recover:** open (`RECOVER`, blocked row 12).
3. **Comparison under iteration:** nothing. The change of the base is not an iteration of embeddings.
4. **Strength from both sides:** the type τ is exact; two relative bounds for the covering principle over the base ε, "in each sequence of canonical tapes one is covered by a later one" (section 5). KT(Σ) implies it [`cov_good`†], and it implies that no sequence of canonical tapes, the notation for τ, descends (`no_descent_of_good`†). Both hold on paper over RCA₀ and in Lean in every model of RCA₀; a derivation in RCA₀ itself is in work. No exact strength.
5. **A use in a proof:** the β-calculus of section 3; it has not been judged against this requirement.
6. **Few patterns of each size that describe all finite sets of points, or a representation theorem:** not examined for charts, and no theorem.

Beyond Mixed: names and comparison for larger classes of tapes, all with ranks below H for the base ε, are described in `lanes/main/cross-root/EXPOSITION.md`; the size of the ranks of all valid tapes is open (`RANK`, blocked row 3).

This page makes no statement about consistency strength. It claims no novelty.

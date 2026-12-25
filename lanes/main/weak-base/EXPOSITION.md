# What the weak theory RCA₀ proves about tapes, trees and names

For a mathematician who has heard of Kruskal's theorem and of Gödel's completeness theorem. State of 24 December 2026.

A name in brackets is a theorem in Lean, in a module `lean/LogicUnity/CrossRepo/RoadWeakBase*.lean`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem, *(standard)* a textbook fact quoted from memory. A dagger † marks a theorem whose statement has had no second reader. At present there is none on this page. All authors and all readers were sessions of one language model, Claude Opus 5.6, except that the removal of the condition on the first row of a base (section 2) is by Gemini; no outside reader has gone through any of this. The statement and the axioms of every theorem named on this page, printed by Lean, are in `lanes/main/agents-2026-12-23/weak-base-page/scratch/Names.log` (without the two in section 4 for which another file is named).

## 0. In short

The project has a language of finite tables (*Mixed*), and calculi of finite sets of ordinals. Theorems about them are usually proved with ordinals. The question here is how little is needed.

**What is not proved.**

- How strong the hypothesis of the answer for Mixed is, exactly. It is a case of Kruskal's theorem for finite trees. One cannot do without a hypothesis: ACA₀ does not derive the well-order of the canonical tapes, Π¹₁-CA₀ does (table at the end of section 2).
- That RCA₀ does *not* prove the principles to which some statements below are equivalent. This is standard; it is quoted here, not proved.
- Anything about measures, embeddings or large cardinals: the objects here are finite tables and names for ordinals.
- No derivation in RCA₀ is written down; it is proved that derivations exist (section 5).

Section 6 says this in more detail.

**Answer for Mixed.** Let KT(Σ) be Kruskal's theorem for one fixed finite list of symbols. The weak theory RCA₀ proves: if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered. A smaller case is enough: that for one constant and symbols with one and three places; and RCA₀ proves that this case is equivalent to the well-order. It proves without KT(Σ) that they are linearly ordered. The same holds when the tapes are written over any other base with two simple properties (section 2).

**Two consequences.** RCA₀ proves: if no sequence of canonical tapes descends, the usual Peano arithmetic derives no contradiction; nor does its extension by variables for sets, with comprehension for formulas without quantifiers over sets. And there is a finite form of the covering of tapes, a true statement about numbers only; RCA₀ proves that it, too, implies that Peano arithmetic derives no contradiction (section 2).

**Answer for the calculus of closed sets.** The theorems that make it a calculus (representation, occurrence, least copies, comparison, agreement, recovery) are provable in RCA₀, for names. Four statements beside it are each equivalent to a stronger principle (section 3).

**Answer for the calculi with one named map.** Representation and recovery are provable in RCA₀. Of the other theorems some are, and each of the rest is equivalent to a stronger principle (section 4).

## 1. What the words mean

**RCA₀** is the usual weak base theory of *reverse mathematics*. It speaks about natural numbers and sets of natural numbers. Its axioms are the elementary rules for 0, 1, +, · and <; induction for statements "there is a number x with θ", where θ has bounded quantifiers only; and the existence of those sets that can be defined both by a statement "there is x with …" and by one "for all x …". Roughly: sets given by a program, relative to given sets, and simple induction. In Lean this is a list of sentences, `RCA`.

**Stronger principles.** Each is taken over RCA₀:

- **BΣ⁰₂**: if for each x < a there is a y with φ(x, y), then one bound serves for all these y; φ is of the form "for all z, …".
- **IΣ⁰₂**: induction for statements "there is y such that for all z …". It implies BΣ⁰₂ *(standard)*.
- **ACA₀**: every set defined by quantifiers over numbers exists. It implies both *(standard)*.
- **Π¹₁-CA₀**: for each formula θ(a, X) without quantifiers over sets, in which further numbers and sets may be named, the set of all a with "for all sets X, θ(a, X)" exists. It implies ACA₀ [`Kpi.pi1_aca`]. No equivalence below is about it; it is only a system in which something is derived.

"Equivalent to ACA₀" means: RCA₀ proves that the statement and the principle imply each other. So whatever proves the statement over RCA₀ also proves ACA₀; the same for BΣ⁰₂ and IΣ⁰₂. In such an equivalence the principle stands as one sentence, not as a list of axioms; over RCA₀ this is the same [`Syn.aca_range`, `Syn.is2_isig`, `Syn.bs2_coll`].

**Models.** A model of RCA₀ is a world of "numbers" and "sets of numbers" in which these axioms hold. The usual numbers with all sets are one model. In others there are, after 0, 1, 2, …, further "nonstandard" numbers, larger than all of these, and few sets. So there are tapes of nonstandard length there, and an argument by induction is allowed only as far as the axioms give it. An *ordinary number* below is one of 0, 1, 2, …. *In every model of RCA₀* means: in all these worlds, with all notions read inside the world. "Sequence" then means a sequence that is a set of the world, and "well-order" means a linear order in which no such sequence descends.

**From models to derivations.** By the completeness theorem a sentence that is true in every model of RCA₀ has a derivation from the axioms. This theorem is proved in Lean for the language of RCA₀ and a calculus of twelve rules [`Syn.prv_iff`], and the models of the list `RCA` are the models of RCA₀ in the sense above [`Syn.rca_iff`]. So a proof has three steps: prove the statement in an arbitrary model; write it as one sentence of the language, with a proof that in each model the sentence says what it should; apply the theorem. Below, *derivable* always means: Lean proves that such a derivation exists. **No derivation is written down**, and the proof that one exists uses much more than RCA₀.

## 2. Mixed and Kruskal's theorem

**The objects.** A *source* is a term of the language Mixed; it has a value, a finite expression, and values are compared by a program. *Printing* a source gives a *tape*, a finite table of numbers: the source is first brought into a canonical form, then written out. A program, the *parser*, reads tapes; a tape is *recognized* if the parser finds a source for it. A *canonical tape* is one that the parser recognizes and that is printed again unchanged. The canonical tapes are ordered by the values of their sources. (What Mixed is for: `lanes/main/mixed/EXPOSITION.md`. Tapes are written over a *base*, a choice of a few fixed rows. Everything here is for the simplest base, ε, except the last four rows of the table below.) Sources are always *legal* here: the numbers that are no terms of the language are left out.

**KT(Σ).** Terms are built from four constants and four symbols with three arguments each. A term embeds in t if it embeds in an argument of t, or if both begin with the same symbol and the arguments embed one by one; a constant embeds in itself. KT(Σ) says: each infinite sequence of terms has i < j such that the term number i embeds in the term number j. This is a case of Kruskal's theorem, so it is true. Each source has such a term, its *tree*. A tape *covers* another one if the tree of the second embeds in the tree of the first.

**KT_ℓ(3)** is a general form: if in a quasi-order Q each sequence has i < j with qᵢ ≤ qⱼ (Q is a *wqo*), the same holds for finite ordered trees with labels in Q and at most three children at each node *(statement and definitions from G. Buriola and A. Weiermann, arXiv 2511.11196v2, Theorem 1.1 and Definitions 1.1 to 1.6)*.

| In words | Lean, in every model | As one sentence, derivable in RCA₀ | Read by |
|---|---|---|---|
| The canonical tapes are linearly ordered; no hypothesis | `cod_lin` | yes, `Uni.lin_prv` | `audit-finite-2`, `audit-final` |
| **KT(Σ) implies that the canonical tapes are a well-order** | `kt_wo` | yes, `Uni.kt_cod_prv` | `audit-finite-2`, `audit-final` |
| **So does Kruskal's theorem for the terms over one constant c, g (one place) and f (three places), a case that KT(Σ) implies** | `Uni.no_descent_of_gf` | yes, `Uni.gf_cod_prv`, `Uni.kt_gf_prv` | no second reader yet |
| **Conversely, if no sequence of canonical tapes descends, Kruskal's theorem holds for the terms over c, g, f; so the two are equivalent** | `Wob.nd_good_tgf`, `Uni.gf_nd_model` | yes, `Uni.nd_gf_prv`, `Uni.gf_nd_iff_prv` | no second reader yet |
| The two above in one theorem, with the meaning of the sentences written out | | `Uni.rca_main` | `kruskal-sentence` |
| KT(Σ) implies that no sequence of sources descends in value | `no_descent_src` | yes, `Uni.kt_src_prv` | `audit-method` |
| KT(Σ) implies: in each sequence of recognized tapes a later one covers an earlier one | `cov_good` | yes, `Uni.kt_cov_prv` | sentence: `audit-final`; definitions: `kruskal-link` |
| If in each sequence of canonical tapes a later one covers an earlier one, no sequence of them descends; KT(Σ) is not used | `no_descent_of_good` | yes, `Uni.cov_nd_prv` | `audit-combined-9`; the sentence: `audit-combined-11` |
| The two statements above for canonical tapes, with "covers" replaced by a coded map of row positions that is defined without sources and trees | `Rcm.rcv_good`, `Rcm.no_descent_of_rcv` | no | `audit-combined-24` |
| KT_ℓ(3) implies KT(Σ), and so the well-order | `Kru.kt_of_ktl`, `Kru.wo_of_ktl` | yes, `Uni.ktl_main` | `audit-kruskal`; the sentences: `audit-combined-7` |
| KT(Σ) implies KT_ℓ(3) for one label | `Kru.one_of_kt` | yes, `Uni.kt_one_prv` | `audit-kruskal`; the sentence: `audit-combined-7` |
| Two sources with the same printed rows have the same value | `Urd.unique_reading` | yes, `Uni.urd_prv` | `audit-unique`; the sentence: `audit-combined-11` |
| Each printed tape is canonical, and there are no other canonical tapes | `Urd.cod_print`, `Urd.cod_iff` | yes, `Uni.prt_prv` | `audit-unique`; the sentence: `audit-combined-11` |
| Of two sources, one is before the other in value iff its tape is before the other tape; two sources have the same tape iff neither is before the other | `Urd.cLt_print`, `Uni.prt_eq` | yes, `Uni.ord_prv` | the first half: `audit-unique`; the rest: `audit-combined-11` |
| No sequence of sources descends iff no sequence of canonical tapes descends | `Uni.src_code` | yes, `Uni.src_code_prv` | `audit-combined-11` |
| Two sources with the same printed rows have the same tree; so covering does not depend on which source the parser finds | `Rco.tree_rows`, `Rco.cov_tre` | yes, `Uni.tree_prv`, `Uni.ctr_prv` | `audit-combined-9`; the sentences: `audit-combined-11` |
| For every base of the model*: the canonical tapes are a set and a linear order | `Bat.tp_set`, `Bat.tp_Lin` | yes, `Uni.stpLin_prv` | `audit-combined-20` |
| **For every base of the model\*: KT(Σ) implies that the canonical tapes are a well-order** | `Bat.tp_WO` | yes, `Uni.kt_stpWO_prv` | `audit-combined-20` |
| The smaller case (c, g, f) is enough for every base; and the well-order over every base is equivalent to: no sequence of canonical tapes over ε descends | `Uni.tp_WO_of_nd`, `Uni.nd_of_tp_WO` | yes, `Uni.gf_stp0WO_prv`, `Uni.nd_stp0WO_prv` | no second reader yet |
| For every base of the model*: two sources have the same tape iff neither is before the other in value; the order of the tapes of two sources is the same over all bases | `Bat.prt_iff`, `Bat.change` | yes, `Uni.stpUni_prv`, `Uni.stpChg_prv` | `audit-combined-20` |
| For every base of the model*: two sources with the same rows have the same tree; whether one tape covers another is the same over all bases; a tape that is covered by another is not after it; KT(Σ) implies that in each sequence of tapes a later one covers an earlier one | `Cvb.tree_rows`, `Cvb.cvr_change`, `Cvb.cvr_clash`, `Cvb.cvr_good` | yes, `Uni.stpTree_prv`, `Uni.stpCvr_prv`, `Uni.stpClash_prv`, `Uni.kt_stpGood_prv` | `audit-combined-27` |

\* A base is given by the rows T(j) for each place j. The rows T(j) are given by a function of the model, that is, by a set. Two conditions: their number is the same for all j and not 0, and the first row begins with 3. The second condition is not needed: everything that the table says about every base of the model holds without it, also as sentences [`AnyStep.unique_reading`, `AnyStep.tp_WO`, `AnyStep.Cvb.cvr_good`; `Uni.kt_stp0WO_prv`, `Uni.kt_stp0Good_prv` and seven more; by Gemini, read by `integrate-gemini-1`]. Whether the number of rows may change with j was not looked at. Tapes over a base are ordered by the values of their sources. Covering over a base is also defined by sources, not read from the rows: U is covered by V if they are the tapes of two legal sources, canonical or not, and the tree of the first embeds in that of the second; which sources are taken does not matter [`Cvb.cvr_tap`; read by `audit-combined-27`]. In the sentences the base is a set variable, and `Uni.tru_stpWO` says what the sentence means in a model. The proof for all these bases is that of `any-base/PROOF.md`, sections 3 and 4 *(read by `audit-combined-16`)*. A canonical tape is the tape of a legal source; which numbers are tapes is decided by a search below a bound [`Bat.tp_iff`], not by the parser of that proof. Over ε these are the tapes of the rows above [`Bat.tp_eps`]. On the usual numbers each `Segment` of the library gives such a base, with the tapes of the library [`Bat.Lib.prt_stB`, `Bat.Lib.ofSeg_T`].

RCA₀ proves each row of the table; where a row has a hypothesis, it proves the implication. In KT_ℓ(3) a tree with one node goes by its root only to a tree with one node; without this clause the statement is equivalent to it [`Kru.ktl_iff`, `Uni.ktl_remark_prv`; read by `audit-combined-11`].

**Controls.** That a sentence is derivable is of interest only if it says the right thing. In the usual numbers KT(Σ), the terms, the embedding, the canonical tapes and their order are the ones of the library, which was built before and without RCA₀ [`Std.kt_std`, `Std.nat_main`]. Neighbouring sentences are refuted by RCA₀: "no sequence of sources ascends" [`Uni.revSent_not`], "no sequence of canonical tapes F has F(n+1) ≤ F(n) for all n" [`Uni.eqSent_not`], KT_ℓ(3) without the hypothesis that Q is a wqo [`Uni.allSent_not`], and "two sources with the same rows are equal" [`Uni.idSent_not`].

**Where the hypothesis can be derived.** Π¹₁-CA₀ derives KT(Σ), and with it, now without a hypothesis, that the canonical tapes are a well-order, and the *covering principle*: in each sequence of recognized tapes a later one covers an earlier one [`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. So it derives the smaller case too [`pi1_gf` in `RoadWeakBaseGfSen.lean`]. The proof is the usual one for Kruskal's theorem: if there is a sequence without such a pair, take a least one, place by place, and get a smaller one from its branches. Comprehension with "for all sets" is used once, to find the least sequence; the rest uses ACA₀ only. It is not shown that so much is needed. A covering is also known for a larger class of tapes, `OrdA`, which contains all tapes reached by calls from the bases of the chain. The principle for it says more: on those tapes the covering is a linear order, and their ranks are all ordinals below an ordinal H > ϑ(Ω^ω) [`long_chain`, `bad_iff`, `svo_lt` in `RoadWeakBaseOrdACov.lean`, no second reader yet]. So it contains a well-order of type at least H, which ACA₀ does not prove from the principle for recognized tapes *(by hand, from two facts quoted from memory)*. It is not written here as a sentence of the language of RCA₀.

**On paper.** The same argument is written out as an ordinary proof over RCA₀ *(hand)*: a short text for an outside reader in `lanes/main/agents-2026-12-23/finite-paper/PROOF.md`, with the smaller case (c, g, f) as the hypothesis, not read by an outside reader yet; the fact on reading in `unique-reading/PROOF.md`.

### From the well-order to a system of arithmetic

The well-order of the canonical tapes is used here once more, as a hypothesis. RCA₀ derives: if no sequence of canonical tapes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv`]. This part goes one step further, from the normal forms to a system of arithmetic, **PAT**.

| In words | Lean, in every model | As one sentence, derivable in RCA₀ | Read by |
|---|---|---|---|
| **If no sequence of normal forms below ε₀ descends, PAT has no derivation of the empty sequent** | `pat_of_eps` | yes, `eps_pat_prv` | PAT and the reduction: `gentzen-read`; the sentence: `gentzen-page` |
| **The same if no sequence of canonical tapes descends** | | yes, `nd_pat_prv` | `gentzen-page` |
| What the usual Peano arithmetic derives, PAT derives | `Std.pa_pat` | no | `gentzen-page` |
| The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | `reader-1` |
| Conversely, what PAT derives, the usual system derives on codes; so "PAT has no derivation of the empty sequent" and "the usual system does not derive ⊥" are equivalent | `Hil.der_hv`, `Hil.pat_iff` | the equivalence: yes, `Unprov.pa_pat_iff_prv` in `RoadWeakBaseUnprovPaCon.lean` | no second reader yet |
| If no sequence of Cantor normal forms below ε₀ descends, or if no sequence of canonical tapes descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv`, `Hil.nd_pa_prv` | `reader-1` |
| **If no sequence of canonical tapes descends, the usual system with variables for sets, and comprehension for formulas without quantifiers over sets, does not derive ⊥** | | yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |
| Both follow from Kruskal's theorem for the terms over one constant and symbols with one and three places | | yes, `Uni.gf_pa_prv`, `Uni.gf_u2_prv` in `RoadWeakBaseGfSen.lean` | no second reader yet |

(Names of this part are in the namespace `Gtz`, modules `RoadWeakBaseGtz*.lean`; `nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`. Names that begin with `Gts` are in `RoadWeakBaseGts*.lean`.) The empty sequent stands for a contradiction, as is explained now.

**The system PAT.** *Language:* 0, S (successor), +, ·, free variables a, bound variables x; formulas are built from s = t and s ≠ t with ∧, ∨, ∀, ∃. ¬A is not a sign but an operation: it exchanges = and ≠, ∧ and ∨, ∀ and ∃. A *sequent* is a finite set of formulas and is read as "one of these is true". So the empty sequent says something false.

*The twelve axioms*, for all terms s, t, u, v:

| | | |
|---|---|---|
| s = t, s ≠ t | t = t | s ≠ t, s ≠ u, t = u |
| s ≠ t, Ss = St | s ≠ t, u ≠ v, s + u = t + v | s ≠ t, u ≠ v, s · u = t · v |
| Ss ≠ 0 | Ss ≠ St, s = t | t + 0 = t |
| t + Su = S(t + u) | t · 0 = 0 | t · Su = t · u + t |

*The rules.* Beside the formulas named, other formulas may stand in the premises; they are kept.

| Rule | from | to |
|---|---|---|
| ∨ | A, or B | A ∨ B |
| ∧ | A, and B | A ∧ B |
| ∃ | A(t), for a term t | ∃x A(x) |
| ∀ | A(a) | ∀x A(x) |
| induction | A(0); and ¬A(a), A(Sa) | A(t), for a term t |
| cut | C; and ¬C | nothing new |

In ∀ and in the induction the variable a must not occur in A(x) or in the other formulas that are kept (for the induction: those of the second premise). Induction is allowed for every formula A.

*No sequents are stored.* A derivation d is a finite tree, coded by a number. Each node carries its rule, its formulas and terms, but not its sequent. The *end sequent* need(d) is computed from the leaves down: at an axiom it is the axiom; at a rule it is the new formula together with the end sequents of the premises, without the formulas that the rule uses up. Der(d) says that each node has the right form and that the condition on a holds [`need_or` to `need_cut`, `der_ax` to `der_cut`]. "d derives Γ" means Der(d) and need(d) ⊆ Γ, so formulas may be added to Γ at no cost. The sentence `patSent` says: there is no d with Der(d) and need(d) = ∅ [`tru_patSent`]. Written out, it speaks of sets that hold the values of recursions. RCA₀ derives that it is equivalent to a sentence that speaks of numbers only [`pat_ar_prv`, `ar_pat`].

**The idea.** Suppose d derives the empty sequent. From d one computes a second object of the same kind, from this a third, and so on without end, and each gets a normal form below ε₀ that is smaller than the one before. This is excluded by the hypothesis. The objects are *closed trees*:

- ⟨d⟩, a derivation d, together with numbers for its free variables;
- Cut[C](T ; U), a cut on a formula C without free variables, in which each closed term is replaced by its value;
- R(T): "lower the ranks of the cuts in T by one". The *rank* of a formula counts the signs ∧, ∨, ∀, ∃ that lie inside one another; the rank of an equation is 0. The *rank bound* of a tree is the largest rank of a formula in a cut or an induction, less one for each R outside.

The end sequent of ⟨d⟩ is that of d with the values put in, **without the false equations and inequations between numbers**. It is a different way to say the same, as a false formula adds nothing to "one of these is true".

*Notations.* Write α # β for the natural sum, in which the terms of two normal forms are merged and nothing is swallowed, so 1 # ω = ω + 1.

| Derivation or tree | Notation |
|---|---|
| axiom | 1 |
| ∨, ∃, ∀ | α # 1, with α for the premise |
| ∧, cut in a derivation | α # β # 1 |
| induction | ω^(α # β) |
| Cut[C](T ; U) | α # β |
| R(T) | ω^α |

**The step.** From a tree one reads its last rule, without changing the tree:

- *Leaf ⟨d⟩:* the last rule of d. A cut in d becomes a tree Cut[C]. An induction with conclusion A(t), where t has the value n, becomes n cuts, from A(0) to A(1) to … to A(n); for the cut number m the variable a gets the value m.
- *Cut[C](T ; U):* if the last rule of T does not produce C, it is done first and the cut goes up into the premises of T; in the same way for U and ¬C. If T is an axiom with C as its true equation, ¬C is false and so not in the end sequent of U: the tree is replaced by U. If C and ¬C are both produced by the last rules, one side names a part of C: a witness n for ∃x, or one half of a disjunction. The last rule is then a cut on this part, which has a smaller rank; its two premises are Cut[C](T′ ; U) and Cut[C](T ; U′), with the premises T′ and U′ that belong to the part.
- *R(T):* if the last rule of T is a cut on D, the next tree is Cut[D](R(…) ; R(…)). Otherwise R goes up.

If the end sequent is empty and the rank bound is 0, the last rule cannot be an axiom or a rule for a sign, because then a formula would be in the end sequent, and it cannot be a cut, because its formula would have a rank below 0. So there is always a next tree, and again it has the empty end sequent and rank bound 0 [`step`, `step_empty`]. At the start one puts as many R before ⟨d⟩ as the rank bound of d says.

**An example.** Let d be this derivation of the sequent S0 = S0:

| Part of d | End sequent | Notation |
|---|---|---|
| induction for x = x, with t = a, from the axioms 0 = 0 and Sa = Sa | a = a | ω² |
| ∀ | ∀x x = x | ω² + 1 |
| axiom S0 = S0, S0 ≠ S0, then ∃ with the term S0 | S0 = S0, ∃x x ≠ x | 2 |
| cut on ∀x x = x | S0 = S0 | ω² + 4 |

The rank bound is 1, so there is one R. In the trees below "∀", "∃", "ind" and "ax" stand for the leaves with these parts of d; the values are written behind them.

| | Tree | Notation | What happens next |
|---|---|---|---|
| 0 | R(⟨d⟩) | ω^(ω² + 4) | the cut in d becomes a cut of the tree |
| 1 | R(Cut[∀x x = x](∀ ; ∃)) | ω^(ω² + 3) | both sides produce the cut formula; the ∃ side names the number 1; the new cut formula is 1 = 1, and each side gets its own R |
| 2 | Cut[1 = 1]( R(Cut[∀x x = x](ind, a := 1 ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) · 2 | the induction up to 1 becomes one cut, on 0 = 0 |
| 3 | Cut[1 = 1]( R(Cut[∀x x = x](Cut[0 = 0](0 = 0 ; Sa = Sa, a := 0) ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) + ω⁴ | 0 = 0 is true and is cut: the right side of this cut remains |
| 4 | Cut[1 = 1]( R(Cut[∀x x = x](Sa = Sa, a := 0 ; ∃)) ; R(Cut[∀x x = x](∀ ; ax)) ) | ω^(ω² + 2) + ω³ | the left side is now an axiom with the true equation 1 = 1, which is cut: the right side remains |
| 5 | R(Cut[∀x x = x](∀ ; ax)) | ω^(ω² + 2) | the last rule is the axiom with the true equation 1 = 1 |

The end sequent is {1 = 1} in each row, the value of S0 = S0. In row 5 the process stops: it has found a true equation *in the end sequent*. This is the difference to the empty sequent, where no such equation can be found and the notations would descend for ever. (For other end sequents the last rule may also be one for ∧, ∨, ∀ or ∃; then there may be several next trees, one for each premise.) *(Computed by `gentzen-page/scratch/example.py`, with the functions that were written as a model for those in Lean.)*

**Why the notations fall.** The natural sum grows strictly in each argument; so a cut gets smaller when one of its sides does. For R the two new trees have notations ω^α and ω^β with α, β < γ, and ω^α # ω^β < ω^γ. For an induction with the notation ω^γ, γ = α # β, both α and β are below ω^γ, and so is the natural sum of finitely many such numbers, whatever n is. For the other rules at least a 1 is dropped.

**What replaces the truth of formulas.** One would like to argue: the axioms are true, the rules keep truth, so nothing false is derived. But the truth of arbitrary formulas, with quantifiers inside one another, is not a set that RCA₀ has. The proof uses only the truth of equations and inequations between numbers, which can be computed. That an axiom, with values put in, contains a true one is checked in twelve cases [`ax_true`]; that no end sequent contains a false one is proved by induction [`in_nfls`].

**Which induction RCA₀ needs.** For the reduction only induction over numbers, for statements "for all m and X, …" in which the part after the quantifiers can be decided by a program of the model. RCA₀ has this induction; it is the other form of its induction for "there is x with …". It is used at four places: for the laws of terms, formulas and derivations; for the n cuts that replace an induction, where n may be nonstandard; for the step, over the code of the tree; and to see that *all* trees of the sequence have the empty end sequent and rank bound 0. The functions exist by recursion. Nowhere is an induction along the ordinals used: that they do not descend is the hypothesis, and it is used once, at the end. The translation of the usual system into PAT (next paragraph) uses the other form, for "there is a derivation e with …", and with it that finitely many such e have a common bound; RCA₀ proves this from the same induction [`Hil.ex_ind`, `bounding`].

**Is PAT the usual arithmetic?** The usual system here is that of Kleene's textbook, *written from memory, not compared with the book*, with the language, the formulas and the truth of the library mathlib [`UsualPa.PA`]: classical logic, induction for every formula with any further free variables, and the equations for S, + and ·. If it derives φ, some d with Der(d) has at most the translation of φ in its end sequent [`Std.pa_pat`]. The translation writes A → B as ¬A ∨ B and ⊥ as 0 ≠ 0; on the usual numbers the translation of φ is true if and only if φ is [`Std.tr_co`], and whatever PAT derives is true there [`Std.der_true`]. This theorem is about derivations of the usual system as objects of Lean. The usual system can also be defined on codes, in every model of RCA₀ [`Hil.HDer`]; on the usual numbers it derives the code of φ if and only if the usual system derives φ [`Hil.pa_iff`]. What a coded derivation derives, PAT derives, inside the model and also for derivations of nonstandard length [`Hil.hder_der`]. So RCA₀ derives: if no sequence of Cantor normal forms below ε₀ descends, no coded derivation of the usual system ends with ⊥ [`Hil.eps_pa_prv`]. It is not claimed that PAT derives no more than the usual system.

**Controls.** Without the condition on the variable a the same construction gives a sentence that RCA₀ refutes [`looseSent_not`]: from the axiom a = 0, a ≠ 0 one would get ∀x x = 0, ∀x x ≠ 0, and two cuts remove both. On the usual numbers `patSent` is true [`patSent_nat`].

**What is not proved.** There is no converse: it is not shown that from "PAT has no derivation of the empty sequent" anything follows about normal forms or tapes. Without the hypothesis RCA₀ does not derive that PAT has no derivation of the empty sequent, nor does ACA₀ [`Unprov.between`; no second reader yet]. In a model with nonstandard numbers d ranges over all its numbers, so also over derivations of nonstandard size.

**With variables for sets.** The last row of the table is about a larger system: RCA₀ derives that, if no sequence of canonical tapes descends, it does not derive ⊥ [`Gts.Hil.nd_u2_prv`]. Its formulas also have variables X for sets of numbers, with t ∈ X and ∀X. The axioms and rules of the usual arithmetic hold for all these formulas; so induction is allowed also with ∀X. New are: if s = t and s ∈ Y, then t ∈ Y; ∀X F(X) implies F(Y); generalization for X; and *comprehension*: for each formula A(x) in which no ∀X occurs there is a set whose members are exactly the x with A(x). Such an A may contain further variables for numbers and for sets [`Gts.Hil.HDer`].

The proof has two steps as before. First, what this system derives is derived in a system S, which has terms {x : A} for sets, A without ∀X, and rules like those of PAT; comprehension is not an axiom there, but has a derivation [`Gts.Hil.hder_der`]. Second, if no sequence of canonical tapes descends, S has no derivation of the empty sequent [`Gts.nd_s_prv`]. Again trees with falling notations are computed. One thing is new: when a tree gets its notation, it is not yet known which set will be put for X, nor how large its formula is. So the axiom s ≠ t, s ∉ X, t ∈ X has the notation ω and not 1. The operation R first removes the cuts on formulas with ∀X; then one more operation takes the notation α to an ε-number above α, and below it there is room for all cuts that remain. So the notations go beyond ε₀; that they do not descend also follows from the hypothesis on the tapes [`nd_gam_prv`].

*What is shown beside this:* on the usual numbers all that the larger system derives is true, with X for any set of numbers [`Gts.Std.hder_true`]; and if in S the rule for ∀X loses its condition on the variable, the same construction gives a sentence that RCA₀ refutes [`Gts.looseSSent_not`]. Conversely, the usual system derives, on codes, what S derives: t ∈ {x : A} is written as ∀x(x = t → A(x)), and where a rule of S puts {x : A} for X, comprehension gives a set with the same members [`Gts.Hil.der_hv`]. So RCA₀ derives that S has no derivation of the empty sequent if and only if the usual system does not derive ⊥ [`Gts.Unp.u2_s_iff_prv`], and ACA₀ with induction for all formulas derives neither [`Gts.Unp.sox_u2`; no second reader yet for this and the two names before]. *What is not shown:* the system is given on codes only; there is no comparison with a system written down apart from them, as `Hil.pa_iff` is for the arithmetic without sets. Nothing is proved for comprehension with ∀X in A. There is no converse, and nothing is said without the hypothesis. [All names with `Gts` read by `read-gentzen-sets`; the proof on paper by `gentzen-sets-read`.]

### A finite form of covering

Two statements above speak about infinite sequences: "in each sequence of tapes a later one covers an earlier one" and "no sequence descends". There is a finite form, which speaks about numbers only.

> **For every number k there is a number n such that among any n recognized tapes s₀, …, sₙ₋₁, where sᵢ has at most k + i rows, an earlier one is covered by a later one.**

So the first tape may have k rows, and each further tape one row more than the one before was allowed. How the tapes are chosen does not matter; n depends on k only.

**Example.** Take two terms of Mixed, the seed s and *move s s () ()*, and their tapes over the base ε. The *small* tape, for s, has eight rows (`/m` after a row is its step; the first two rows have step 1):

`(0,1,2) (0,1,2,3) (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2 (5,6,7,8)/1 (0,1,2,6,8,9)/3`

The *large* tape has 24 rows: these eight and then sixteen more, from `(3,4,9,10)/1` to `(0,1,2,22,24,25)/3`. The tree of s is a single constant, and it is one of the arguments in the tree of the other term. So the small tape is covered by the large one, but not conversely [`ex_rows`, `ex_cov`]. The sequence small, large has what the statement asks for. The sequence large, small has not; it is allowed for k = 24, so for k = 24 two tapes are not enough [`ex_two`].

| In words | Lean, in every model | As one sentence, derivable in RCA₀ | Read by |
|---|---|---|---|
| **The finite form implies that PAT has no derivation of the empty sequent** | `pat_of_flm` | yes, `flmAr_patAr_prv` | `reader-1` |
| **The finite form implies that the usual Peano arithmetic, on codes, does not derive ⊥** | | yes, `flmAr_paAr_prv` | `reader-1` |
| **The finite form implies that the usual system with variables for sets, and comprehension for formulas without quantifiers over sets, does not derive ⊥** | | yes, `Gts.Fns.flmAr_u2_prv` | |
| **Neither Peano arithmetic nor ACA₀, also with induction for all formulas, derives the finite form**, with the bound k + i or 2^(k^(i+1)) | | (a statement about derivations) `Unprov.finite_unprov`, `Gts.Unp.sox_finite` | `read-unprovable` |
| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i | `flm_of_ffm` | yes, `ffmAr_flmAr_prv` | `reader-1` |
| The finite form with the bound 2^(k^(i+1)) implies that PAT has no derivation of the empty sequent | `pat_of_ffm` | yes, `ffmAr_patAr_prv` | `reader-1` |
| Without a bound on the rows the statement is false | `unbounded_not` | no | `reader-1` |

(Names are in the namespaces `Fnf` and `Fnl`, modules `RoadWeakBaseFnf*.lean` and `RoadWeakBaseFnl*.lean`.) The row on the system with sets is in `RoadWeakBaseFiniteSets*.lean`. In the finite form no variable for a set occurs, and in the other rows none in the conclusion either: they are statements about numbers [`ar_flm`, `ar_impFl`; what the finite form says in a model: `tru_flmArSent`]. The conclusion about the system with sets is written there with variables for sets; RCA₀ derives that it is equivalent to a sentence ∀x θ, θ bounded, without them [`u2_pi1_prv` in `RoadWeakBaseUnpSetPi.lean`; no second reader yet]. In a model a finite sequence is one number, and a tape is a number that is the code of a proper list and that the parser accepts.

**The form of the sentences.** The parser and covering are written out here with further quantifiers over numbers. RCA₀ derives that the finite form is equivalent to a sentence "for every k there is w with θ(k, w)" in which θ has bounded quantifiers only [`Pit.flm_pi2_prv`, `Pit.flmPi2_shape`]; the same with the bound 2^(k^(i+1)) [`Pit.ffm_pi2_prv`]. Here w is not n: it bounds n together with a witness for the computations. In the same way "PAT has no derivation of the empty sequent" and "the usual Peano arithmetic, on codes, does not derive ⊥" are equivalent to sentences "for every x, θ(x)" with θ of this kind [`Pit.pat_pi1_prv`, `Pit.pa_pi1_prv`; that θ is bounded: `Pit.ffmPi2_shape`, `Pit.patPi1_shape`, `Pit.paPi1_shape`; all of this paragraph read by `read-3`]. Whether simpler forms exist is not said.

**It is true.** On the usual numbers the finite form holds, with no hypothesis left [`flm_true` in `RoadWeakBaseKpiNat.lean`]. Π¹₁-CA₀ derives it [`pi1_flm`], and already ACA₀ derives that the covering principle implies it [`cov_flm_aca`; all three in `RoadWeakBaseKpi*`, read by `kruskal-above-read`]. The argument is *compactness*. Suppose that for some k no n is enough. Then for each n there is a bad sequence of n tapes, one in which no earlier tape is covered by a later one. There are only finitely many tapes with at most k + i rows [`rcg_finite`]. So one can choose a first tape with which arbitrarily long bad sequences begin, then a second one in the same way, and so on. This gives an infinite sequence in which no tape is covered by a later one, against the covering principle, which holds by Kruskal's theorem. The argument is indirect: it gives **no bound for n**. It works in the same way for any other bound on the rows that depends on k and i only.

**Why it excludes a contradiction.** Suppose there is a derivation of the empty sequent in PAT. The step of the part above gives trees with falling notations a₀ > a₁ > a₂ > …. One step can make the tree longer, but not by much: for some k the notation aᵢ has at most 2^(k^(i+1)) letters [`small_desc`]. Each notation has a tape with a fixed number of rows and one more for each letter. This is the implication from the larger bound.

For k + i the descent is made slower [`slow`]. In place of the one notation aᵢ one takes many, all of the form ω²·aᵢ + ω·p + q with numbers p and q. Each of them is larger than each one that belongs to aᵢ₊₁, and ω²·aᵢ has at most three times as many letters as aᵢ. Inside the block for aᵢ one goes down like this: q falls by 1; when q is used up, p falls by 1 and q becomes as large as the number of letters allows, which is one more at each step. If p starts at 2^(k^(i+1)), with k at least 6 as one may assume, this takes so long that aᵢ₊₁ fits when its turn comes. The new sequence has at most K + t letters at the place t, for one K. Take the finite form for this K plus the fixed number of rows, and its n: among the first n tapes an earlier one is covered by a later one. But a covered tape is not after the one that covers it, and these tapes descend. All this is done inside a model of RCA₀, also for nonstandard k and n.

*With variables for sets* the same bound is enough, though the notations are larger. A formula put in for a set variable can make the formulas in a derivation larger, but at a leaf of a tree this happens only inside a part of the given derivation; so the exponent in the bound for the values does not change with i. The new step replaces a part of the tree by two parts and adds as many nodes as the rank of the new cut formula. This rank is at most the weight of the tree plus such a value, if the ranks of the cut formulas are counted in the weight. So again the tree at the place i has a weight of at most 2^(k^(i+1)) [`Gts.Fns.seq_wg`], and the tape of its notation has at most a fixed number of rows for each unit of weight [`Gts.Fns.leng_fT`, `Gts.Fns.lo_tO`].

**The same without tapes.** *For every k there is n such that among any n terms t₀, …, tₙ₋₁ over a constant c, a symbol g with one place and a symbol f with three places, where tᵢ has at most k + i symbols, an earlier one is embedded in a later one.* RCA₀ derives that this, too, implies that the system with variables for sets does not derive ⊥ [`Ftm.ftm_u2_prv`]; for the usual Peano arithmetic the terms over c and f are enough [`Ftm.ftc_pa_prv`]. This last implication has no variables for sets, and Peano arithmetic derives it, too [`Unprov.ftc_pa_pax`], because whatever RCA₀ derives without variables for sets is derivable there [`Unprov.cons_rca`]. But neither Peano arithmetic nor ACA₀ derives the finite statement, for the terms over c and f or over c, g and f [`Unprov.finite_unprov`; read by `read-unprovable`]. Here Peano arithmetic is a list of sentences in 0, 1, +, · and <: the eight elementary axioms of RCA₀, and induction for every formula without variables for sets [`Unprov.PAx`]; and "does not derive" means that no derivation from finitely many axioms exists. The reason is Gödel's second theorem: Peano arithmetic does not derive that the coded system PAT has no derivation of the empty sequent [`Unprov.pax_pat`], and the finite statement implies this. For ACA₀ it follows, because what ACA₀ derives without variables for sets, Peano arithmetic derives [`Unprov.cons_aca`]. ACA₀ with induction for all formulas, also those with ∀X, does not derive the finite statement for the terms over c, g and f either [`Gts.Unp.sox_finite`; read by `read-unprovable`]. The proof is the same with the system S from the part on variables for sets in place of PAT: ACA₀ with this induction does not derive that S has no derivation of the empty sequent [`Gts.Unp.sox_s`]. For the terms over c and f alone nothing is said about this larger system. The finite statement is true [`Ftm.ftm_nat`], and it is a special case of a finite form of Kruskal's theorem due to Friedman (Theorem 5.1 in Gallier's survey); what is added here is the proof in RCA₀ for these few symbols, checked by machine. [Modules `RoadWeakBaseFiniteTerms*.lean`.]

**The two finite forms compared.** *For every k there is n such that no sequence of n canonical codes descends in which the code number i has at most k + i rows.* RCA₀ derives that this is equivalent to the finite form for terms [`Feq.ftm_fnd_iff_prv`], and that both follow from the finite form for tapes [`Feq.flm_fnd_prv`, `Feq.flm_ftm_prv`]. The codes that belong to a bad sequence of terms grow faster than k + i, but a descent of that speed can be slowed down to k + i. Whether the form for terms implies the one for tapes is open. That finite forms of this kind for a well-partial-order and for its ordinal notations are equivalent over ACA₀ is a theorem of Friedman and Smith (Theorem 2.1 in Lee, J. Korean Math. Soc. 51, 2014); here the proof is direct, in RCA₀, for these terms and codes. [Modules `RoadWeakBaseFiniteEq*.lean`; no second reader yet.]

**One more symbol makes the finite form stronger.** Add a symbol h with two places: *for every k there is n such that among any n terms over c, g, h, f, the i-th with at most k + i symbols, an earlier one is embedded in a later one.* This is true, and it implies the form without h, over RCA₀ and in Peano arithmetic. The converse is not derivable in ACA₀, also with induction for all formulas, nor in Peano arithmetic [`FinSep.finite_sep`, `FinSep.finite_sep_pa`]. In ACA₀ with this induction it does not even follow from Kruskal's theorem for the terms without h on infinite sequences [`FinSep.infinite_sep`]. The reason is Gödel's second theorem for the system T of ACA₀ with induction and transfinite induction along the canonical codes, for all formulas. T derives the form without h; RCA₀ derives from the form with h that the coded T has no contradiction [`FinSep.tco_ftm`, `FinSep.fou_tc_prv`]. The finite form of covering for tapes, `flmArSent`, implies the form with h over RCA₀ and in Peano arithmetic, and ACA₀ with induction for all formulas does not derive it from the form without h [`flm_fou_prv`, `tape_sep`, `tape_sep_pa` in `RoadWeakBaseFinTap*.lean`; N:finite-tapes-h; no second reader yet]. Nor does it derive `flmArSent` from the form with h, and neither does Peano arithmetic [`flm_sep`, `flm_sep_pa`]; in ACA₀ with this induction it does not even follow from Kruskal's theorem for the terms with h on infinite sequences [`flm_sep_inf`]. The reason is the same, with transfinite induction along the longer system M: that system derives the form with h, and RCA₀ derives from `flmArSent` that it has no contradiction in its coded form, through the finite statement on descents in M_ℓ [`tmo_fou`, `sml_tc_prv`, `flm_sml_prv`]. This finite statement on M_ℓ, `smlSent`, does not give `flmArSent` back: ACA₀ with induction for all formulas and Peano arithmetic do not derive that implication, and in the first system it does not even follow from the infinite statement for M_ℓ or from the covering of the canonical codes [`sml_flm`, `sml_flm_pa`, `sml_flm_inf`]. The system that belongs to `flmArSent` is M_Γ, as for the infinite form: RCA₀ derives that `flmArSent` is equivalent to the finite statement on descents in M_Γ, `smgSent`: for every k there is n such that no sequence of n members of M_Γ descends in which the i-th has at most k + i symbols [`flm_iff_smg`; N:finite-tapes-strength, N:finite-tapes-exact; modules `RoadWeakBaseFinGam*.lean`, `RoadWeakBaseFinNmLab.lean`; no second reader yet]. [Modules `RoadWeakBaseFinSep*.lean`; N:finite-separation; no second reader yet.]

**More than freedom from contradiction.** Let θ be a formula with bounded quantifiers only and without set variables. RCA₀ derives from the finite statement on terms, or on codes: if ∃x θ has a derivation in the coded Peano arithmetic PAT, then ∃x θ is true [`Sound.fnd_sound`, `Sound.ftm_sound`]. The same holds for ∀y ∃x θ [`Sound.fnd_sound_all`], and with a parameter: for all y, if ∃x θ(x, y) with the numeral of y has a derivation, then ∃x θ(x, y) [`Sound.fnd_rfn`]. This is one theorem for each θ, not one sentence for all θ. The proof is the old reduction: if ∃x θ is false, each step has a premise that again consists of false formulas, so the notations descend for ever. [Modules `RoadWeakBaseSound*.lean`; no second reader yet.]

**The exact strength.** The same property (1-consistency) of a much stronger system is equivalent to the finite statement. Let T₀ be ACA₀ together with, for each canonical code c, the axiom "no sequence of canonical codes below c descends". For each θ(x, y) with bounded quantifiers only and without set variables take the sentence: for every y, if ∃x θ(x, y), with the numeral of y, is derivable in T₀, then it is true. RCA₀ together with all these sentences derives the same theorems as RCA₀ together with the finite statement, on codes or on terms [`Rac.Tib.strength`]. It makes no difference if T₀ also has induction for all formulas. This is a scheme, one sentence for each θ, not one sentence for all θ. T₀ is a calculus on codes, defined inside RCA₀: RCA₀ knows that it derives what ACA₀ derives [`Gts.Unp.dv_of_prv₀`]; that it derives nothing beyond ACA₀ and the new axioms is read off its rules, not proved. From the scheme to the finite statement: T₀ derives the existence of n for each single k, by König's lemma below a code c that is above all codes with at most k rows. From the finite statement to the scheme: if T₀ derives a false ∃x θ, the reduction of the derivation gives notations that descend for ever, and their size is bounded as the finite statement needs it. T₀ itself does not derive the finite statement, by Gödel's second theorem, also with induction for all formulas; here its axioms are taken for the canonical codes c of ℕ [`Exact.ndx_finite`, `Exact.aca_nd_finite`]. That such an equivalence holds is not a new kind of result; it follows the pattern of the theorem of Friedman and Smith quoted above. [Modules `RoadWeakBaseExact*.lean`, `RoadWeakBaseTibC*.lean`; N:exact-converse; no second reader yet.]

**What is not claimed.**

- No bound for n, and nothing about how fast n grows with k.
- No converse: it is not shown that the finite form follows from "PAT has no derivation of the empty sequent", nor that the form with k + i implies the one with 2^(k^(i+1)).
- The exact strength of the finite form for tapes, or with the bound 2^(k^(i+1)): ACA₀ does not derive them, Π¹₁-CA₀ does (next table). For the forms on terms over c, g, f and on codes see "The exact strength" above.
- The number of rows is bounded, not the size of the code of a tape.

### Which system derives what

For a statement φ, "no" means: it is proved in Lean that no derivation of φ from the axioms of the system exists; "yes": that one exists. Whatever RCA₀ derives, the two others derive; whatever ACA₀ derives, Π¹₁-CA₀ derives.

| Statement | Equivalent over RCA₀: no sequence descends in … | RCA₀ | ACA₀ | Π¹₁-CA₀ | Lean |
|---|---|---|---|---|---|
| The canonical tapes are linearly ordered | | yes | yes | yes | `Uni.lin_prv` |
| For every well-order X, N(X) is a well-order (section 3) | equivalent to ACA₀ | no *(standard)* | yes | yes | `Syn.wo_prv`, `Syn.wo_prv_aca` |
| Kruskal's theorem for the terms over c, g, f; the well-order of the tapes over every base | the canonical tapes | no | no | yes | `gf_nd_iff_prv`, `nd_stp0WO_prv` |
| Kruskal's theorem for the terms over c, g, h, f, also with exchange in h | the system M; its order type on ℕ is φ(1,1,1,0) [`Std.Mt.mo_type`; no second reader yet; N:m-type] | no | no | yes | `fo_mo_iff_prv`, `sw_mo_iff_prv` |
| Covering for canonical tapes | a system M_ℓ, longer than M [no second reader yet; N:cover-lower, N:cover-upper] | no | no | yes | `covc_iff_ml` |
| Covering for recognized tapes; Kruskal's theorem for a class of terms over c, g, h, k, f | a system M_Γ, longer than M_ℓ [no second reader yet; N:nt-order, N:gamma-upper]. ACA₀ with induction for all formulas does not derive this covering from the well-order of M_ℓ, nor from the covering for canonical tapes [`Gts.SepKG.full`, `Gts.SepKG.full_covc'`] | no | no | yes | `cov_nt_prv`, `cov_iff_mg` |
| KT(Σ) | a system K⁺, longer than M_Γ: KT(Σ) is equivalent over RCA₀ to "no sequence in K⁺ descends" [`kt_iff_kp`; no second reader yet; N:kt-upper]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of K, which is K⁺ without its three members of stage 4 [`Gts.OrdCG.full`; no second reader yet; N:kt-upper]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of M_Γ, nor from that of a system F between M_Γ and K [`Gts.OrdAG.full`, `Gts.OrdBG.full`; no second reader yet]. It does not derive KT(Σ) from the covering for recognized tapes either, nor from Kruskal's theorem for all terms over c, g, h, k, f, which is equivalent over RCA₀ to the well-order of F [`Gts.OrdBG.full_cov`, `Gts.OrdBG.full_fu`, `fu_iff_ft`; no second reader yet; N:fu-upper] | no | no | yes | `pi1_kt` |
| No sequence of notations descends below ε₀; below Γ₀; below φ(1,0,0,0) | these notations | no | no | yes | `epsSent`, `gamSent`, `phiSent` |
| The finite form for terms over c, g, f; for descents of canonical tapes; the two are equivalent | | no | no | yes | `Feq.ftm_fnd_iff_prv` |
| The finite form for terms over c, f; for tapes with the bound k + i; with 2^(k^(i+1)) | | no | no | yes | `ftcSent`, `flmArSent`, `ffmArSent` |
| PAT has no derivation of the empty sequent; the usual Peano arithmetic, on codes, does not derive ⊥; the two are equivalent | | no | no | yes | `Unprov.pa_pat_iff_prv`, `Unprov.pa_con_unprov` |
| S has no derivation of the empty sequent; the usual system with variables for sets, on codes, does not derive ⊥; the two are equivalent | | no | no | yes | `Gts.Unp.u2_s_iff_prv`, `Gts.Unp.u2_between` |

"No" and "yes" for ACA₀ and Π¹₁-CA₀ in the rows from the third on are one theorem about a list of 21 sentences [`Unprov.between` in `RoadWeakBaseUnprovRest.lean`], for the usual Peano arithmetic on codes `Unprov.pa_con_unprov`, for the usual system with variables for sets `Gts.Unp.u2_between`. The reason for every "no" is the same: RCA₀ derives from the statement that PAT has no derivation of the empty sequent, and by Gödel's second theorem ACA₀ does not derive this. It is not shown that Π¹₁-CA₀ is needed for any row, and nothing is said about systems between the two, except that ACA₀ with induction for all formulas does not derive the well-order of the canonical tapes or the finite form for tapes, nor the last row [`Gts.Unp.sox_nd`, `Gts.Unp.sox_finite`, `Gts.Unp.sox_u2`], and what the next paragraph says. The sentences without variables for sets are not all listed for Peano arithmetic: for it "no" is proved for the finite forms for terms and for tapes, and for the last row but one [`Unprov.finite_unprov`, `Unprov.pa_con_unprov`]. [No second reader yet for this table.]

**Longer induction does not help.** Take ACA₀ with induction for all formulas, and add transfinite induction for all formulas along each fixed notation below φ(1,0,0,0). This system derives, for each fixed notation N, that every set with a notation below N has a smallest element [`Ram.Unp.tix_each`]. It does not derive that no sequence of notations below φ(1,0,0,0) descends, nor that no sequence of canonical tapes descends, nor Kruskal's theorem for the terms over c, g, f [`Ram.Unp.tix_nd`]. The reason is again Gödel's second theorem, now for a coded system with this transfinite induction. Nor does it derive the finite forms: for terms over c, g, f with at most k + i symbols, for descents of canonical tapes and for tapes with at most k + i rows [`Ram.Tib.tix_finite`], because RCA₀ derives from each of them that the coded system has no contradiction [`Ram.Tib.ftm_ti_prv`]. From the first two RCA₀ derives more: a sentence ∃x θ, θ with bounded quantifiers only and without set variables, is true if the coded system derives it [`Ram.Tib.fnd_sound`, `Ram.Tib.fnd_rfn`; N:ti-bounds]. The system says more about induction than ACA₀, but it has no axioms for further sets, so it does not contain ATR₀. For ATR₀ the same follows from a theorem in the literature: Rüede (2003) gives the ordinal φ(ε₀,0,0) for a theory that contains ATR₀, Σ¹₁ transfinite dependent choice with induction for all formulas, and this is smaller than φ(1,0,0,0) [quoted; the step from there to the notations is by hand, N:godel-ti]. [Modules `RoadWeakBaseUnpTi*.lean`; no second reader yet.]

**Nor does induction along each fixed code.** Now take ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code, with no bound φ(1,0,0,0). For each fixed canonical code this system derives that no sequence of codes below it descends. It does not derive that no sequence of canonical codes descends, nor Kruskal's theorem for the terms over c, g, f [`Ras.Unp.tdx_all`]. Nor does it derive the finite forms: for terms over c, g, f, for descents of canonical tapes and for tapes [`Ras.Tib.tdx_finite`; N:ti-bounds]. So each initial piece of the order is derivable, and the whole is not. The coded system behind this has transfinite induction up to each fixed sum of the comparator; the canonical codes embed in these sums, with their order [`Ras.cx_lt`]. RCA₀ derives: if no sequence of canonical codes descends, then this coded system has no contradiction, also in its usual form with axiom schemes [`Ras.nd_tc_prv`, `Ras.Hil.nd_uc_prv`]. The order enters by finitely many clauses. A function of a model of RCA₀ that satisfies them has the value 1 exactly for "x and y are sums and x is before y" [`Ras.sat_iff_lt`]. Not shown: the passage from the sums to the code strings inside the coded system for all its formulas and codes at once; for each fixed code and formula it is derivable there [`Ras.Unp.dv_code_ti`]. [Modules `RoadWeakBaseRas*.lean`, `RoadWeakBaseUnpTc*.lean`; no second reader yet; N:ti-codes.]

## 3. Closed sets of points of one measure

**The objects.** Iterating one normal measure along a linear order X gives points, one for each x in X, and one takes finite sums of these and of powers of ω. Each sum has a *name*: a finite sum of terms x·ω^β and ω^β, with x in X and β < ω^ω. Only the names occur here; no measure does. N(X) is the set of the names with its order. A finite set of names is *closed* if it contains 0 and 1 and, with each name, certain parts of it. A *table* is a number n with a list of facts about n places, such as "the third is the sum of the first two"; its *copies* over X are the increasing n-tuples of names for which exactly these facts are right. A *pattern* is a table that satisfies a certain finite list of conditions; by the representation theorem below, the copies of the patterns are the closed sets. A copy is *least* if no other copy has a smaller name at any place, and *minimal* if no other copy is smaller or equal at every place; in the same way for the minimal elements of a set of copies. The *seeds* of a pattern are its places for points x of X. (Definitions and purpose: `lanes/main/stage-3/EXPOSITION.md`, section 2.)

**The calculus itself needs only RCA₀.** Four sentences are derivable; `Mif.every_prv` is all four in one.

*The level, seven parts* [`Syn.level_prv`; read by `audit-sentences`, the notions by `audit-models`]. For names over linear orders:

- each finite set of names lies in a copy of a pattern [`hull`, `rep_names`];
- a finite set of names is a copy of at most one pattern [`uniq_names`];
- a pattern has a copy over X if and only if X has an increasing tuple as long as the number of its seeds [`occ_names`];
- over a well-order each pattern with a copy has a least one [`leaD_ex`];
- one set compares the points of all least copies, for all orders at once [`cmp_names`];
- two orders agree on these comparisons [`agree_names`];
- a function from names to names, given as a set, takes copies to copies for all patterns if and only if it comes from an increasing function of the orders [`rec_names`].

*The longer sentence* [`Syn.full_prv`; read by `audit-sentences-2`] has these seven parts and eight more, among them: a tuple of names is closed if and only if it is a copy of a pattern (the *representation theorem*, `rep_names`); every pattern with a copy has a least copy over X exactly if X is good, that is, for each m, if X has an increasing tuple of m elements, it has a least one [`good_iff_least`]; the patterns that occur form a set.

*The rest* [`Clr.rest_prv`; read by `audit-combined-8`]: a pattern has a least copy among those with given seeds [`Clr.seed_least`]; for a table that need not be a pattern, below each copy over a well-order there is a minimal one [`Clr.min_ex`]; and N(X) is described by recursion on X: N(∅) is ω^(ω^ω), a new greatest element of X multiplies by N(∅), and if X is not empty and has no greatest element, N(X) is the union of its initial parts [`Clr.ord_zero`, `Clr.ord_succ`, `Clr.ord_lim`]. That these clauses fix the order type is proved for ordinals, not in the models. In the models N(X) is given directly: it is ω^(ω^ω·(1 + X)), the same set with the same order [`Nty.nm_eq`; read by `audit-combined-26`].

*Finiteness* [`Mif.finX_prv`; read by `audit-combined-9`]: over a well-order each table has only finitely many minimal copies, at most b(n) for n places [`Mif.min_list`].

**Some statements beside the calculus need more.** Each row is an equivalence, proved in every model and derivable in RCA₀ as one sentence [read by `audit-models` and `audit-sentences`, the last row by `audit-combined-8`].

| Statement | Equivalent to | In every model | Derivable |
|---|---|---|---|
| For every well-order X, N(X) is a well-order | ACA₀ | `wo_iff` | `Syn.wo_prv` |
| Over every well-order one function gives the least copies of all patterns | ACA₀ | `ca_iff_clos`, `More.ca_iff_closD` | `Syn.clos_prv` |
| Over every well-order, for every pattern, each nonempty set of copies has a minimal element | BΣ⁰₂ | `min_iff` | `Syn.min_prv` |
| The same for every table | ACA₀ | `Clr.any_iff` | `Clr.any_prv` |

So this calculus is weak: it says something about notations, not about measures.

## 4. The calculi with one named map

**The objects.** The names are now finite sums of powers ω^e, e from a linear order X; the *world* is the set ω^X of these names. There is one map S on the names, S(ξ) = β + ξ for a name β, or S(ξ) = ω·ξ. A finite set of names is *closed* if it contains 0; if it contains, for each two members x and x + d with d ≠ 0, also the sum of x and the first term of d; and if it contains with a value S(x) also x. A *closed tuple* is a closed set in increasing order. Its *table* lists the facts about its places: which member is 0; which of two steps between members is at most as long as the other; which steps are a single power; where y = S(x); which members are values of S. A *copy* of it is an increasing tuple with the same table; least and minimal copies are defined as in section 3.

The maps are given by arithmetic on names. That closed tuples and copies are those of the definition with maps on ordinals is proved for the usual numbers only [for β + ξ `Std.closedB_true`, `Std.copB_true`; for ω·ξ `Omr.closedM_true`, `Omr.copM_true`; for least copies `Lst.leastB_true`, `Lst.leastM_true`; for functions on names `Omr.keepB_emb`, `Omr.keepM_emb`]. The worlds there are ω^κ for β + ξ, with β < ω^κ, and ω^(ω + κ) for ω·ξ, for every countable ordinal κ; the definition with maps has a world for every ordinal.

*The worlds, and both maps.*

| Statement | Needs | In every model | Derivable | Read by |
|---|---|---|---|---|
| For every well-order X, ω^X is a well-order | equivalent to ACA₀ | `Hnd.pw_iff` | yes, `Hnd.pw_prv` | `audit-combined-10` |
| Over linear orders: two closed tuples, also in two worlds, have the same table iff there is an isomorphism between them; an increasing tuple is closed iff its table belongs to one class of tables, the same for all worlds | RCA₀ | `Omr.isoM_iff`, `Omr.isoB_iff`, `Omr.rep_mul`, `Omr.rep_add` | yes, `Omr.isoM_prv`, `Omr.isoB_prv`, `Omr.repM_prv`, `Omr.repB_prv` | `audit-combined-19` |
| For β + ξ this class is a set of the model, the same for all β | RCA₀ | `Lsn.rep_all` | yes, `Lsn.repS_prv` | `audit-combined-21` |
| Over linear orders: for each n one finite list contains the tables of all closed n-tuples, for all worlds and all β | RCA₀ | `Lsn.few_mul`, `Lsn.few_add` | yes, `Lsn.fewM_prv`, `Lsn.fewB_prv` | `audit-combined-21` |
| Over linear orders: each finite list of names lies in a closed tuple, and two closed tuples with the same table have closed parts with the same tables at the same places, also in two worlds | RCA₀ | `Lsn.lies_mul`, `Lsn.lies_add` | yes, `Lsn.liesM_prv`, `Lsn.liesB_prv` | `audit-combined-21` |
| Over linear orders: a function from names to names, given as a set, sends each closed tuple to an increasing tuple with the same table iff it comes from an increasing function from Y to Y′ (for ω·ξ the names are those over ω + Y and ω + Y′; for β + ξ those over Y and Y′, and β must go to the β′ of the second world) | RCA₀ | `Omc.rec_mul`, `Omc.rec_add` | yes, `Omc.recM_prv`, `Omc.recB_prv` | `audit-combined-15` |

*The map β + ξ.*

| Statement | Needs | In every model | Derivable | Read by |
|---|---|---|---|---|
| Over every linear order each finite list of names lies in a least closed set | RCA₀ | `least_sup` | yes, `Syn.supB_prv` | `audit-combined-7` |
| Over every well-order, for every β, each closed tuple has a least copy | equivalent to BΣ⁰₂ | `lea_iff` | yes, `Syn.lea_prv` | `sentences-2`, `audit-sentences-2` |
| For each well-order and each β one set compares the names in all least copies of closed tuples | equivalent to IΣ⁰₂ | `cmp_iff` | yes, `Syn.cmp_prv` | `sentences-2`, `audit-sentences-2` |
| For each well-order and each β one set decides which tables have closed copies | equivalent to IΣ⁰₂ | `occ_iff` | yes, `Syn.occB_prv` | `audit-combined-7` |
| For each well-order and each β one set compares the names in the least copies of all tables that have closed copies | equivalent to IΣ⁰₂ | `cmpP_iff` | yes, `Syn.cmpP_prv` | `audit-combined-7` |
| Over every well-order, for every β, each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Hnd.minB_iff` | yes, `Hnd.minB_prv` | `audit-combined-10` |
| For every well-order and every β one function gives the least copies of all closed tuples | equivalent to ACA₀ | `Hnd.leaFB_iff` | yes, `Hnd.leaF_prv` | `audit-combined-10` |

In the rows on least copies, comparison and tables, BΣ⁰₂ and IΣ⁰₂ are needed because β may have a nonstandard number of terms: for β with a fixed ordinary number of terms RCA₀ is enough for all four [`Hnd.all_fix`]. For minimal elements the reason is the number of members of the closed set, not β: β = 0 is enough for IΣ⁰₂ [`Hnd.min0_iff`], and for a fixed ordinary number of members RCA₀ is enough [`Hnd.minB_fix`]. In section 3 the same statement was equivalent to BΣ⁰₂. The difference: here the members are partial sums, and when a sum goes down, its later terms may go up.

*The map ω·ξ.* Except in the first row the worlds are ω^(ω + Y), Y a linear order, so that the map exists on the names.

| Statement | Needs | In every model | Derivable | Read by |
|---|---|---|---|---|
| For every infinite well-order X the map ω·ξ exists on the names over X | equivalent to ACA₀ | `ca_iff_mul` | yes, `Syn.mul_prv` | `sentences-2`, `audit-sentences-2` |
| Over every order ω + Y, Y linear, each finite list of names lies in a least closed set | RCA₀ | `Omc.sup_ex` | yes, `Omc.supM_prv` | `audit-combined-15` |
| Over every well-order ω + Y each closed tuple has a least copy; one set compares the names in all of them; one set decides which tables have closed copies | RCA₀ | `Omc.all_mul` | yes, `Omc.leaM_prv`, `Omc.cmpPM_prv`, `Omc.occM_prv` | `audit-combined-15` |
| Over every well-order ω + Y each nonempty set of copies of a closed tuple has a minimal element | equivalent to IΣ⁰₂ | `Omc.minM_iff` | yes, `Omc.minM_prv` | `audit-combined-15` |
| Over every well-order ω + Y one function gives the least copies of all closed tuples | equivalent to ACA₀ | `Omr.leaFM_iff` | yes, `Omr.leaFM_prv` | `audit-combined-19` |

With this choice of the worlds ω·ξ adds nothing to the case without a map: the finite exponents of a closed set are fixed by its table, and the others are moved as if there were no map. So one set compares all least copies for all well-orders Y at once [`Omc.cmp_all`]. One function to all least copies needs ACA₀ also here: over an infinite Y it shows the first m elements of Y for all m [`Omr.first_of_leaFM`].

### The restriction theorem

It reduces other properties to closed sets. Let m ≥ 1 be a number of points. The *type* of an m-tuple of names is the table of the least closed set around it, with the places of the m points in it. Take a property of m-tuples that depends only on the type. The theorem says: there is a finite list of types such that the minimal tuples with the property are exactly the least tuples of these types, and each tuple with the property lies above one of them, place by place. In a model a property is given by a *set* of types.

Without a map, that is, for S(ξ) = ξ, and for ω·ξ over ω + Y one list serves for all well-orders. The strength is that of a well-order [first and third row read by `audit-combined-9`, second row by `audit-combined-22`]:

| Number m of points | Equivalent to | In every model | Derivable |
|---|---|---|---|
| one ordinary number m ≥ 1, each by itself | ω^ω is a well-order | `Res.res_iff`, `Res.resM_iff` | one sentence for each m: `Syn.res_prv`, `Syn.resM_prv` |
| one number m, also a nonstandard one | ω^(ω·m) is a well-order | `Ret.ret_iff`, `Ret.retM_iff` | one sentence, m a variable: `Syn.ret_prv`, `Syn.retM_prv` |
| all m at once, nonstandard ones included | ω^(ω²) is a well-order | `Rea.rea_iff`, `Rea.reaM_iff` | `Syn.rea_prv`, `Syn.reaM_prv` |

RCA₀ proves neither that ω^ω nor that ω^(ω²) is a well-order *(standard)*. The second row contains the other two: for an ordinary m ≥ 1, ω^(ω·m) is a well-order if and only if ω^ω is one [`Ret.wom_std`], and ω^(ω·m) is one for all m if and only if ω^(ω²) is one [`Ret.wom_all`; both read by `audit-combined-22`].

For the closed sets of section 3, where the names are those of N(X), the theorem has the same form, and again one list serves for all well-orders. Here ω·m and ω² are the orders of the pairs (u, s) of numbers, u first, with u < m or with any u [`Ret.*` read by `audit-combined-22`]. For every X the names N(X) are ω^(ω^ω·(1 + X)), as the same set with the same order [`Nty.nm_eq`]; for X = ω, ω·m (m ≥ 1) and ω² this is isomorphic to ω^(ω^(ω+1)), ω^(ω^(ω+1)·m) and ω^(ω^(ω+1)·ω), by functions of the model [`Nty.nm_nat`, `Nty.nm_om`, `Nty.nm_sq`; all `Nty.*` read by `audit-combined-26`]. So the conditions are those of the first table with ω^(ω+1) in the place of ω:

| Number m ≥ 1 of points | Equivalent to | In every model | Derivable |
|---|---|---|---|
| one ordinary number m, each by itself | ω^(ω^(ω+1)) is a well-order; the same for N(ω) | `Nty.resC_std`; `Ret.retC_std` | not written as a sentence of its own |
| one number m, also a nonstandard one | ω^(ω^(ω+1)·m) is a well-order; the same for N(ω·m) | `Nty.resC_iff`; `Ret.retC_iff` | one sentence, m a variable: `Nty.resC_prv`; `Syn.retC_prv` |
| all m at once | ω^(ω^(ω+1)·ω) is a well-order; the same for N(ω²) | `Nty.resC_all`; `Ret.retC_all` | `Nty.resC_all_prv` |

The case m = 0 has to be left out in the second row: for the empty tuple the theorem holds in every model, but N(∅), the names without seeds, is ω^(ω^ω) [Lean, `resC_zero` and `woc_zero` in `lanes/main/agents-2026-12-23/audit-combined-22/scratch/AudRet.lean`].

For the usual numbers the theorem of this table is the one on ordinals: for every m, 0 included, and every set of types there is one finite list for all well-orders, countable or not [`MainBench.Cln.clos_list`], and the statement of the table, read in the usual numbers, is the same [`Cln.resC_iff`, `Cln.resC_nat`]. A list that serves along ω serves along every well-order [`MainBench.Cln.srv_all`, `Cln.resC_exact`]. The property has to be given by types. It is not enough that the maps between the well-orders keep and reflect it, because they fix every name in which no point of X occurs, while a type does not always tell two such names apart [`MainBench.Cln.shifts_no`; these names read by `audit-combined-28`].

For β + ξ the list may depend on the well-order and on β. In general it cannot be the same for all well-orders, even for one name β and one point [`Ref.no_common`; read by `audit-combined-17`]; in the example the name stands for two different ordinals. Nor can it be the same for all β, even over the one well-order ω and for one point: there are two β, each of one term, without a common list [`Ret.no_common_base`; read by `audit-combined-22`]; in the proof they are 1 and ω. What counts is the number of terms of β, which of them are equal, and how many elements the well-order has below the least exponent of β and between neighbouring ones. If the theorem holds in the model and these agree, there is one list for both, for every number of points [`Onl.one_list_all`]. Conversely, if the theorem holds in the model, β, β′ ≠ 0, both well-orders go on above the largest exponent, and for *two* points and each set of types there is one list for both, these agree [`Onl.one_list_iff`]. RCA₀ derives this from BΣ⁰₂ and "ω^(ω²) is a well-order" [`Onl.iff_prv`; read by `audit-combined-25`]. For one point it is not necessary: a gap between two exponents of β may have one element in the one well-order and two in the other *(hand, `one-list`)*. For the usual numbers one list serves for all well-orders in which β names the same ordinal, and the three theorems follow there from the one on ordinals [`Lsn.rebB_lists`, `Lsn.rebB_nat`, `Lsn.resM_nat`, `Lsn.resB_nat`; read by `audit-combined-21`]. The strength is:

| Number m of points, and β | Equivalent to | In every model | Derivable | Read by |
|---|---|---|---|---|
| all m at once, all β | BΣ⁰₂ and "ω^(ω²) is a well-order" | `Reb.reb_iff` | `Syn.reb_prv` | `audit-combined-12` |
| one m ≥ 2, each by itself, all β | the same | `Ref.rebM_iff` | one sentence for each ordinary m: `Syn.rf_prv` | `audit-combined-17` |
| m = 1, all β | ω^ω is a well-order | `Ref.rebM_one` | `Syn.rf_one_prv` | `audit-combined-17` |
| one ordinary m ≥ 1, all β with at most n terms, n one ordinary number | ω^ω is a well-order | `Ref.rebF_iff` | one sentence for each m and n: `Syn.rfF_prv` | `audit-combined-17` |
| one number m, also a nonstandard one, the same β | ω^(ω·m) is a well-order | `Ret.retF_iff` | one sentence for each n, m a variable: `Syn.retF_prv` | `audit-combined-22` |
| all m at once, the same β | ω^(ω²) is a well-order | `Ret.retF_all` | not written as a sentence of its own | `audit-combined-22` |

## 5. How far "derivable" goes

- For each sentence called derivable a derivation exists; none has been written down, and no bound for its length has been given. The proof of existence is a proof in Lean with classical logic and choice (axioms propext, Classical.choice, Quot.sound; no large cardinal).
- That a sentence says the right thing is a theorem about each model, but what it should say is given by definitions, and these a reader has to read. For `Uni.rca_main` the list is in `lanes/main/agents-2026-12-23/audit-final/NOTE.md`, section 4: 241 declarations, 545 lines. The comparison with the usual numbers does not replace this reading: two definitions can agree on all usual numbers and differ at a nonstandard one.
- The sentences are written in a readable language with pairs and lists, and translated by a function that is proved correct in every model. KT(Σ) has 252 atomic formulas, connectives and quantifiers before the translation and 4057 after it, KT_ℓ(3) 322 and 9362; the first sentence of section 3 has more than eight million symbols after it, terms included *(computation)*.

## 6. What is not claimed

- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀ derives it (section 2). It is not claimed that so much is needed. From below there are only implications that start from the conclusion: RCA₀ derives that, if no sequence of canonical tapes descends, then no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`], nor of notations with the Veblen function below Γ₀ or below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]; what follows for systems of arithmetic is in section 2. In a model with nonstandard numbers the forms and notations include nonstandard ones.
- **The strength of KT_ℓ(3)** is quoted, not checked: over RCA₀ it is equivalent to "if X is a well-order, so is ϑ(Ω³·X)" *(source: Theorem 3.1 of the paper named above)*.
- **No reverse direction** in section 2: it is not shown that the well-order of the canonical tapes implies KT(Σ), nor that KT(Σ) implies KT_ℓ(3). For the covering of all recognized tapes, canonical or not, both directions are known: RCA₀ derives that it is equivalent to Kruskal's theorem for the terms over a constant c and symbols g, h, k, f with 1, 2, 2, 3 places in which the second place of k contains neither g nor f [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`; read by `reader-1`]. RCA₀ derives that this principle is equivalent to the well-order of a system of notations, M_Γ [`cov_iff_mg` in `RoadWeakBaseGamUpFin.lean`; no second reader yet]. ACA₀ with induction for all formulas derives from it neither Kruskal's theorem for all terms over these symbols nor KT(Σ) [`Gts.OrdAG.full_cov'` in the same module; no second reader yet]. For the covering of the canonical tapes alone the same class is enough, and at least the terms over c, g, f are needed: RCA₀ derives that, if in every sequence of canonical tapes an earlier one is covered by a later one, then Kruskal's theorem holds for the terms over one constant and symbols with one and three places [`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; read by `reader-1`]. The same holds with one more symbol with two places [`covc_fo_prv` in `RoadWeakBaseSwapOrdSen.lean`]. This larger case is equivalent to the same case with an embedding that may exchange these two places, and to the well-order of a system of notations that uses the comparator of the canonical codes on more expressions [`fo_sw_iff_prv`, `fo_mo_iff_prv`; no second reader yet]. For the covering itself no such class of terms with finitely many symbols is known. It is larger than the case for the well-order (next point), and by the same argument larger than the case with one more symbol with two places: ACA₀ derives neither the covering nor KT(Σ) from that case [`MSepG.msep`, `MSepG.msep_kt` in `RoadWeakBaseSepMSep.lean`; no theorem is quoted; no second reader yet]. The same holds for ACA₀ with induction for all formulas [`Gts.SepHG.full` in `RoadWeakBaseSepHSep.lean`; no second reader yet]. RCA₀ derives that the covering of the canonical tapes is equivalent to the well-order of a somewhat longer system of notations [`covc_iff_ml` in `RoadWeakBaseCovUpEndFin.lean`; no second reader yet]. ACA₀ with induction for all formulas derives neither the covering of all recognized tapes nor KT(Σ) from it [`Gts.SepKG.full_covc'` in `RoadWeakBaseCovUpEndSep.lean`; no second reader yet]. For the well-order of the canonical tapes alone the terms over one constant and symbols with one and three places are enough [`gf_nd_prv` in `RoadWeakBaseWoKruskalSen.lean`; no second reader yet]; they are also needed: RCA₀ derives that, if no sequence of canonical tapes descends, then Kruskal's theorem holds for these terms [`nd_gf_prv` in `RoadWeakBaseWoBackSen.lean`; no second reader yet]. So the two statements are equivalent over RCA₀ [`gf_nd_iff_prv` in `RoadWeakBaseWoBackIff.lean`].
- **Covering says more than the well-order.** Let W be "no sequence of canonical tapes descends" and C "in every sequence of canonical tapes an earlier one is covered by a later one". RCA₀ derives C ⟹ W. Even ACA₀ does not derive W ⟹ C [Lean: `SepG.sep` in `RoadWeakBaseSepGSep.lean`]. No theorem is quoted for this. The steps, all in Lean:
  1. Two orders of notations. N₀: nested Cantor normal forms, built from 0, one ε-number for each canonical tape, in the order of the tapes, and sums of powers of ω. N: the same with one more ε-number K above these. RCA₀ derives that N is linearly ordered; N₀ is the part of N below K [Lean: `next_lin_prv`, `NxE.n0_iff`].
  2. RCA₀ derives: if C, then no sequence in N descends [Lean: `covc_next_prv`]; and if no sequence in N₀ descends, then W [Lean: `nzer_nd_prv`]. So if ACA₀ derived W ⟹ C, then ACA₀ with "N₀ is a well-order" would derive "N is a well-order" [Lean: `next_of_arrow`, `sep_of`].
  3. Let P* be PAT, the coded Peano arithmetic of section 2, with a rule for transfinite induction along N₀ for all its formulas. RCA₀ derives: if no sequence in N descends, then P* has no derivation of the empty sequent. This is Gentzen's reduction with notations in N [Lean: `Sep.con_of_next`].
  4. What ACA₀ with "N₀ is a well-order" derives without variables for sets, Peano arithmetic with transfinite induction along N₀ derives too [Lean: `SepG.cons_tl`]. By Gödel's second theorem, proved in Lean for this system, it does not derive the conclusion of 3 [Lean: `SepG.tlx_con`]. So ACA₀ with "N₀ is a well-order" does not derive "N is a well-order" [Lean: `SepG.next_not`].

  In all, ACA₀ derives none of the implications from W, from "the canonical tapes are a well-order" or from Kruskal's theorem for the terms over c, g, f to C, to Kruskal's theorem for the terms with one more symbol with two places (with or without exchange of these), to the case of the previous point that belongs to all recognized tapes [`SepG.sep`], or to KT(Σ) [`SepG.sep_kt`]. The same holds for ACA₀ with induction for all formulas [`Gts.SepFG.full` in `RoadWeakBaseSepFGEnd.lean`]. The steps above do not carry over, since there "N is a well-order" follows from "N₀ is a well-order" *(hand)*. In their place: let T be this system with transfinite induction along the canonical codes for all formulas, also those with set variables. T derives that no sequence of canonical codes descends. The coded form of T has no derivation of the empty sequent if no sequence in M descends [`Gts.SepF.con_of_mo`, in RCA₀], and T does not derive the former, by Gödel's second theorem [`Gts.SepFG.tco_con`]. So T does not derive that no sequence in M descends [`Gts.SepFG.tco_mo`]. Another way to step 4 for ACA₀, with quoted theorems: J. Walsh, "Reflection ranks via infinitary derivations", arXiv 2107.03521, Theorem 3.1 *(source; that it applies: hand)*, and Gödel's second theorem for ACA₀ with "N₀ is a well-order". Modules: `RoadWeakBaseNextEpsNot.lean`, `RoadWeakBaseNextEpsMap.lean`, `RoadWeakBaseNextEpsSen.lean`, `RoadWeakBaseSep*.lean`; no second reader yet.
- **Independence** is shown only where Gödel's second theorem gives it: neither RCA₀ nor ACA₀, also with induction for all formulas, derives that no sequence of canonical tapes descends [`Unprov.eps_unprov`, `Gts.Unp.sox_nd`; read by `read-unprovable`], and neither RCA₀ nor ACA₀ derives the finite forms in section 2; nor does ACA₀ derive the finite form for terms with h from the one without h [`FinSep.finite_sep`; no second reader yet]. The last point is a further case; it uses this theorem for Peano arithmetic with transfinite induction. For 21 principles together: table at the end of section 2. An exact strength over RCA₀ is shown only for the finite statement on terms over c, g, f and on codes [`Rac.Tib.strength`; no second reader yet], and between ACA₀ with this induction and Π¹₁-CA₀ two further systems are treated in Lean. One has transfinite induction along each fixed notation below φ(1,0,0,0); it derives neither this nor the finite forms [`Ram.Unp.tix_nd`, `Ram.Tib.tix_finite`; no second reader yet]. The other has transfinite induction along each fixed canonical code; it derives neither that no sequence of canonical tapes descends nor the finite forms [`Ras.Unp.tdx_all`, `Ras.Tib.tdx_finite`; no second reader yet].
- **Moving maps:** for the calculi whose patterns speak about maps that move points, nothing is proved over RCA₀, except for the arithmetical form of the one named map in section 4.
- **Nothing about measures, embeddings or large cardinals** follows. The objects are finite tables and names.

## 7. Where to start

1. *To see what is proved for Mixed:* `RoadWeakBaseMain.lean`, about 90 lines, `rca_main` and `nat_main`. Two additions to its head: the number `sig4` in the statement is 4 = 1+1+1+1, so `Tr sig4 sig4` means the terms of Σ; and `nat_true` compares two of the three sentences with the library (KT(Σ) and the well-order), while for the linear order it says only that the sentence is true.
2. *To see one sentence:* `ktX` in `RoadWeakBaseLinKt.lean`, a formula of a few lines. Then `ktlX` in `RoadWeakBaseKrsSent.lean`.
3. *The base:* `RoadWeakBaseModel.lean` (models), `RoadWeakBaseSynDef.lean` (formulas, axioms), `RoadWeakBaseDrvDef.lean` (the calculus).
4. *The argument for Mixed in ordinary mathematics:* `finite-paper/PROOF.md`; its section 18 has instructions for an independent reader. Such a reading is what is missing most. For other bases than ε: `any-base/PROOF.md` and `RoadWeakBaseBatRead.lean`.
5. *Closed sets:* `RoadWeakBaseSynLevel.lean`, `RoadWeakBaseSenClo.lean`, `RoadWeakBaseClrSen.lean`, `RoadWeakBaseMifSen.lean`; notes `clos-models-2`, `formal-sentence`, `completeness`, `clos-rest`, `min-finite`.
6. *One named map:* `RoadWeakBaseSenNam.lean`, `RoadWeakBaseOccSen.lean`; for ω·ξ `RoadWeakBaseOmcSen.lean`, `RoadWeakBaseOmrSen.lean`; for the restriction theorem `RoadWeakBaseResUp.lean`, `RoadWeakBaseReaSen.lean`, `RoadWeakBaseRebSen.lean`, `RoadWeakBaseRefSen.lean`, `RoadWeakBaseRetSen.lean`, `RoadWeakBaseRetCse.lean`; notes `named-strength`, `named-models`, `sentences-2`, `nam-occurrence`, `omega-column`, `omega-rest`; for the restriction theorem `restriction-models`, `restriction-all`, `restriction-beta`, `restriction-fixed`, `restriction-table`.
7. *Arithmetic and the finite form:* `RoadWeakBaseGtzDrv.lean` (PAT), `RoadWeakBaseGtzHilDrv.lean` and `RoadWeakBaseGtsHilDrv.lean` (the usual systems), `RoadWeakBaseGtsHilSen.lean`, `RoadWeakBaseFnlSen.lean`; Π¹₁-CA₀: `RoadWeakBaseKpiAx.lean`, `RoadWeakBaseKpiMain.lean`; notes `gentzen-page`, `gentzen-coded`, `gentzen-sets`, `finite-form`, `finite-form-pi2`, `kruskal-above`.

A note named `x` is the folder `lanes/main/agents-2026-12-23/x`.

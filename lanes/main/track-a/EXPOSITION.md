# Track A: four families, one set of laws, and what is not unified

For a reader who knows Laver tables, or patterns of resemblance, or dilators, and nothing about this project. State of 24 December 2026.

A name in brackets is a theorem or definition in Lean, in a module of `lean/LogicUnity/CrossRepo/` (with a star: in the file `Extra.lean` named in Appendix B); *(known)* marks a fact from the literature that is not proved here. All authors and readers were sessions of one language model; no outside reader has gone through the page (Appendix B). The page makes no statement about consistency strength and claims no novelty.

## 1. The question

The charter of the project asks for "the single algebraic or categorical object" of which these are special cases:

- Carlson's patterns of resemblance;
- dilators, and ptykes, their analogue in higher types;
- Laver tables and free left-distributive algebras;
- idempotent ultrafilters.

**The short answer.** There is no such object so far. There is one list of laws. Four families have it, but they are not quite the four of the charter. There is a largest family with these laws. It contains the others; it does not produce them. Patterns of resemblance do not fit.

## 2. The laws

**Total F.** Let j generate the free left-distributive algebra on one generator. The *n-th Laver table* is the left-distributive operation on {1, …, 2ⁿ} with a·1 = a+1 for a < 2ⁿ and 2ⁿ·1 = 1. A word in j has a value in each table. Its *number* is the largest n such that its value in the n-th table is the last element 2ⁿ, if there is a largest n. If j is an embedding, this is the number of critical points of words in j that lie below that of the word. Laver's function F gives the numbers of the words u₀ = j, uₙ₊₁ = j·uₙ: F(n) is the number of uₙ. F(0), …, F(3) are 0, 1, 2, 4, and F(4) ≥ 256 [`kappa_root_0`, …, `kappa_root_3`, `kappa_root_4_ge_256`]; Dougherty's bound is far larger, F(4) > Ack(9, Ack(8, Ack(8, 254))) with the Ackermann function Ack *(known, as quoted in the introduction of Qi's paper)*. It is total if and only if every word in j differs from the last element 2ⁿ in some table *(known: Dougherty and Jech)*. The second form is the hypothesis [`Leveled`]. It follows from the large cardinal axiom I3 *(known: Laver)*; no proof without large cardinals is known. **It is assumed in every statement below in which words occur.**

**Words and critical points.** A *word* is built from j with application and composition. Under total F every word has a number, and we speak of *critical points* 0, 1, 2, …: the critical point of a word is its number [`index`, `zero_iff`]. A word c sends the critical point n to the critical point of c·w, where w is any word with critical point n [`point_eq`, `index_app`]. This map is strictly increasing [`point_mono`], and it fixes n if and only if n is smaller than the number of c [`point_fixed`].

*Example.* The generator sends 0, 1, 2 to 1, 2, 4 [`omit_zero`\*]. The word j·j sends 0, 1 to 0, 2 [`omit_one`\*].

**Positions.** Let κᵢ be the critical point of uᵢ; so its number is F(i). The word uᵢ fixes κₖ for k < i and sends κₖ to κₖ₊₁ for k ≥ i [`slot_kappa`]. So, by the example, κ₀, κ₁, κ₂, κ₃ are the numbers 0, 1, 2, 4. We read i as a *position*, and the action of uᵢ as "leave out position i".

**A family** [`Family`] consists of names, with equality, an order, an *arrow* (a map from names to names) for every word, an arrow "omission of i" for every position i, a name called *mark n* for every number n, a *support* (a set of positions) for every name, and a relation "z names the product of independent copies of x and y". Each family says for itself what this product is; for words it is composition. The laws ask only for law 7. The laws [`Laws`] are:

1. *Order.* Names are linearly ordered up to equality, and arrows respect equality. The omissions also respect the order.
2. *Marks.* Marks are ordered like numbers, and arrows move them like critical points. Example: the omission of 0 sends mark 2 to mark 4.
3. *Two omissions.* For i ≤ k, omitting i and then k+1 is the same as omitting k and then i. Example, i = k = 0 on mark 0: both ways give mark 2 [`two_ways`\*].
4. *Reuse.* Omitting i in "c applied to x" is the same as applying uᵢ·c to x with i omitted: one arrow acts on the actor and on the name. Example, i = 0, c = j, x = mark 0: both sides are mark 2 [`two_ways`\*].
5. *Every name becomes a mark* after finitely many omissions.
6. *Support.* The position i is in the support of x if and only if the omissions of i and of i+1 differ on x. Example: the omissions of 1, 2, 3 send mark 3 to 6, 5, 3 [`omit_three`\*]. The support of mark 3 is {0, 1, 2}, that of mark 0 is {0} [`supp_three`\*].
7. *Product.* The product of two independent copies is the lower of the two names. Example: marks 2 and 5 give mark 2. In particular every name is idempotent.

The laws are not neutral: laws 2 and 4 contain the words and their action on critical points.

## 3. Four families over ℕ

| Family | Names and order | Stands for | Does not stand for |
|---|---|---|---|
| [`pins`] | all words, compared by their critical points; the product is composition | positions as this project writes them in its own finite patterns of embeddings | patterns of resemblance; a name is a word, no pattern occurs in it |
| [`tables`] | the idempotents other than the identity in the inverse limit of the Laver tables; p ≤ q means p∘q = p | the Laver tables | the tables themselves, or the free algebra |
| [`idempotents`] | free idempotent ultrafilters on finite nonempty lists of terms in j, compared by their *profiles* | idempotent ultrafilters | ultrafilters as such: two are equal here if they have the same profile, and those whose profile is the identity are left out |
| [`critical`] | terms (n; A): a finite set A of positions, put into a critical point n that lies below κ_k, where k is the number of elements of A; A may also contain auxiliary places between the positions, if n does not depend on them; two terms are equal if they agree after places are added | dilators | dilators in general: it is one predilator, given by the critical points, at the order ℕ |

The profile of an ultrafilter is the limit of the products of its lists in the inverse limit of the tables.

*How two critical names are compared.* To add a place a to the term (n; A), let i be the number of elements of A below a. The result is (uᵢ(n); A ∪ {a}), where uᵢ(n) is the critical point to which uᵢ sends n [`Limit.add`]. To compare two terms, add to each the places of the other, and compare the two numbers [`Limit.Less`]; if they are equal, the two terms are the same name. Let a be a position in A, and let i be the number of elements of A below a. Then a is in the support if and only if uᵢ and uᵢ₊₁ send n to different points [`Limit.active`].

Mark n is the term (n; {0, …, n}). For example, (0; {1}) and mark 1, which is (1; {0, 1}), are the same name: adding the place 0 to the first gives (u₀(0); {0, 1}), and u₀(0) = 1.

*The arrow of a word on a critical name.* On marks the arrow of the word c is known: it sends mark n to mark c(n), where c(n) is the point to which c sends n. For any other name x, first make omissions until x has become a mark, say mark m; this is always possible (law 5). Let c′ be the word that comes from c by the same omissions, where the omission of i turns a word c into uᵢ·c. The arrow of c sends x to the one name that these omissions turn into mark c′(m). There is exactly one such name, and it does not depend on the omissions chosen [`Respects.exists_unique`, `Respects.value`]. So here law 4 is made into the definition.

*Example.* The mark 1 of `tables` is the sequence with the entries 2, 2, 6, 14 in the tables with 2, 4, 8, 16 elements [`edge_one`\*].

**All four families have the laws** [`four_laws`]. How much this says depends on the family. In the first three, omission and support are *defined* by the words uᵢ, and the product is a theorem. For `critical` it is the other way round: the product is defined as the minimum, and the support is a theorem.

With literal equality of ultrafilters the laws fail, whatever the marks are [`literal_fails`].

## 4. What is proved between them

**One largest family.** A *map* of families preserves all the data, and reflects equality, order, support and product [`IsMap`]. A family has the laws if and only if there is exactly one map from it into the critical names [`laws_iff`]. So each of the four embeds in `critical` in exactly one way [`four_unique`], and there is one object with the laws into which all four map [`four_common`].

This is weaker than it sounds. The statement for all four holds if and only if it holds for each one alone [`common_single`\*]. All these maps go *into* the critical names. Every family with the laws also contains the critical points, as its marks [`marks_in`\*]; so it lies between the critical points and the critical names.

**Three of the four are equal.** In `pins`, `tables` and `idempotents` every name is a mark [`pins_marks`, `tables_marks`, `idempotents_marks`]. So these three are the same family up to equality of names [`three_same`]: the critical points, written in three ways. Take any algebra of nontrivial embeddings of a well-order, with application and composition, that satisfies Laver's laws, and one element j of it. The critical points of the words in this j give the same family [`movers_same`].

**The way back is one open question.** Is every critical name over ℕ a critical point? In words that need no names: suppose that uᵢ and uᵢ₊₁ send the critical point n to the same place. Must n be a value of uᵢ on the critical points? [`Limit.Exact`, `exact_iff`] We do not know. What is proved covers very little: the answer is yes for n ≤ 6 and n = 8 at every i, and for n = 7 at every i except 0 [`counterexample_lower_bound`]; further for i = 0 at n = 9, 10, 12 and for i = 2 at n = 12, 16 and one more n below κ₄ [`GeminiTrackAExactTransfer`, by Gemini, under total F, second reader N:integrate-gemini-1]. If it is yes for n at every i, it is yes for every uⱼ(n) [`good_step`]; so only those n matter that are not uⱼ(m) for any j and any m < n [`exact_iff_primitive_care`]. From 4 up to κ₄, which is at least 256, these are all numbers except 4, 5, 6 and 8 [`band`\*\*]. For n ≥ 4 and i ≤ 2 both places are κ₄ or later, so no table with 2^κ₄ or fewer elements shows whether they are the same. The following are equivalent to the answer yes:

- the four families are the same [`four_same_iff`];
- there is a map from the critical names to `pins`, or to `tables`, or to `idempotents` [`back_iff`\*].

**All linear orders.** A dilator acts on all well-orders, not only on ℕ. The laws can be stated for a family that gives names over every linear order X, with an arrow for every order embedding; words and marks remain over ℕ [`OrdFamily`, `OrdLaws`].

- Again the laws hold if and only if there is exactly one natural map into the critical names [`ordLaws_iff`].
- The part over ℕ of such a family has the laws of section 2, and every family over ℕ with these laws arises in this way [`hasForm_iff`]. The proof takes the new names from the critical names; it gives no ultrafilters over X. The form over all orders is not unique [`forms_not_unique`].
- A predilator has a further property: a name whose support lies in a suborder comes from this suborder [`OrdFamily.Whole`]. `critical` has a form with it [`dilators_whole`]. Each of the other three has one if and only if the open question has the answer yes [`four_whole_iff`].
- Arrows of words do not commute with order embeddings; law 4 is what holds instead [`plain_words_fail`].

Whether the critical predilator is a dilator, that is, gives a well-order over every well-order, is not settled here; the answer is the same for all families with the laws [`OrdLaws.wf_iff`].

## 5. Patterns of resemblance

We mean Carlson's pure patterns of order 2, with the relations ≤₁ and ≤₂.

**The two relations** hold between ordinals. They are defined together, by recursion on the larger ordinal.

- a ≤₁ b means: a ≤ b, and every finite set of ordinals below b has a *copy below a*. That is a strictly increasing map from the set to ordinals below a which leaves the elements below a where they are and preserves ≤₁ and ≤₂, that is, sends related points to related points [`R1_iff`].
- a ≤₂ b means: a ≤ b, and two conditions hold. First, every finite set of ordinals below b has a copy below a that also sends each element z ≥ a with z ≤₁ b to an ordinal z′ ≤₁ a. Second, let X be a finite set of ordinals below a, and P a list of relations that n points, in increasing order, shall have. If above each ordinal below a there is a finite set Y of ordinals below a such that X ∪ Y has n elements with these relations, then the same is true with b in place of a [`R2_iff`].

*Example.* If a ≤₁ b and a < b, then a ≥ ω; and ω ≤₁ ω+1, but not ω ≤₂ ω+1 *(checked in Lean, `Two.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`)*.

**Patterns and least copies.** A pattern is a finite linear order with two relations that have the simple properties of ≤₁ and ≤₂: both are reflexive and transitive, the second is contained in the first, and the first in the order; if x ≤ y ≤ z, then x ≤₁ z gives x ≤₁ y, and x ≤₂ z with y ≤₁ z gives x ≤₂ y [`Str.IsPattern`]. A *copy* in the ordinals is a strictly increasing map from its points to ordinals such that two points are related if and only if their values are, for both relations. A copy is *least* if no other copy has a smaller value at any point. So the pattern of two points x < y with x ≤₁ y has the least copy ω, ω+1; without the relation it has 0, 1.

Every such pattern has a least copy [`patterns_occur`]. The ordinals in these copies are exactly those below a countable ordinal C [`core_is_segment`, `core_countable`]. A pattern with a chosen point names an ordinal below C, and each such ordinal has a name; two names are equal if they name the same ordinal.

**Length, also for more relations.** Patterns of order N have N relations ≤₁, …, ≤_N. The *value* of a pattern is the smallest possible greatest point of an increasing map into the ordinals that preserves these relations. Let κ_N be the order type of all values. For N = 2 it is C [`HeightWilkenTrace.A_eq_C`]. For every N it is at least the order type of the standard Bashicu matrices with N rows, a notation system of finite tables of numbers [`PatMat.type_std_le`]. The map from matrices to patterns, and the proof that expansion ends by labels in Carlson's structure, were published before by koteitan (github.com/koteitan/bms-elem-pattern, September 2026). The matrices do not describe the patterns: for N = 2 and N = 3 some pattern has a value that no such matrix has [`PatMat.gap_two`, `PatMat.gap_three`]. By results of others, which we have not checked in full, κ_N is at least the ordinal of Π¹_{N−1}-comprehension. A text on this: `lanes/main/agents-2026-12-23/patterns-text/TEXT.md`.

**What cannot hold.** Such a family never has all the laws, if its arrows preserve ≤₁ [`core_no_laws`]. The reason is short. If every name becomes a mark, some pair a ≤₁ b with a < b becomes a pair of marks m < n. A word with critical point n fixes mark m and moves mark n up, again and again. So mark m is ≤₁ all later marks [`related_marks`], and these pass every ordinal below C. But no ordinal below C is ≤₁ all larger ordinals below C [`core_wall`].

Whether the condition on ≤₁ is needed is open; it is not needed if the question of section 4 has the answer yes, since then all names would be marks, and some name below C is not [`exact_iff`, `core_marks_stay`]. Relabelling the points of a pattern does not help: it never changes the ordinal that is named [`value_map`].

**Four actions.** We now drop law 5 and add that the arrows of words respect the order, too [`Frame`]. Then the words can act on the names of patterns so that all arrows preserve and reflect ≤₁ and ≤₂.

1. *Single points.* The marks are β, β+1, β+2, … for a suitable β, and all other points stay [`moved_frame`, `moved_keeps`]. For some β, a fixed point is ≤₁ all marks [`moved_related`].
2. *A chain in ≤₁.* The marks are δ, δ·2, δ·3, … for one ordinal δ, and any two are related by ≤₁. The points behind a mark move with it [`chained_action`, `chained_keeps`]. This action has a rule on finite diagrams that does not mention ordinals [`rule_action`]; it is written out below.
3. *Pairs in ≤₂.* Now the marks are the multiples of another ordinal, chosen for a number n. Below the first mark there are chains of n+1 points in the relation ≤₂ [`block_chain`], and behind each mark there is a copy of the points below the first one, without 0 [`move_iff`, `post_wall`]. For n > 0 some pair in ≤₂ moves [`towered_action`, `towered_keeps`]. This action, too, has a rule on finite diagrams that does not mention ordinals [`tower_rule`]: behind each mark stands a finite pattern without a chain of n+2 points in the relation ≤₂, and it moves with the mark. These are exactly the patterns whose least copy lies below the first mark [`low_iff`]. A program decides whether some increasing map of the marks moves a given name, and if so finds the diagram (Appendix A).
4. *Only the upper points of some pairs in ≤₂.* There are ordinals x < a < C such that the ordinals y < a with x ≤₂ y have no bound below a. Take the least such x [`foot`]. The marks are the first ordinals y > x with x ≤₂ y [`rung`]. No arrow moves x, and the omission of 0 moves every mark [`rising_action`]. The points behind a mark move with it [`rising_act`, `go_at`]. The ordinal x and the marks are only defined as least ordinals; no rule on finite diagrams is given here.

*The rule on finite diagrams for the second action.* A diagram consists of finite patterns in which no two different points are in the relation ≤₂: one, called *low*, and one, called the *block* of k, for each mark k; any of them can be empty [`Diag`]. From the diagram and finitely many marks one builds one pattern [`full`]. Its points are, in this order: the points of low; then for each mark k a point for the mark, followed by the points of its block; and two last points. A mark is ≤₁ all points after it. Two points of low, or of the same block, are related as there. The two last points are in both relations. No other two different points are related. The rule for a strictly increasing map h of the numbers makes the block of k the block of h(k), and gives every other mark the empty block [`Diag.map`]. In the least copy of the new pattern the old points have the values to which the action moves their old values [`rule_action`]. For the third action the same holds with two changes: low and the blocks can have pairs in ≤₂, but no chain of n+2 points; and at the end stands a chain of n+2 points in ≤₂ in place of the two last points [`Tower`, `pict`, `tower_rule`].

Infinitely many marks cannot be pairwise related by ≤₂, since chains in ≤₂ below C are finite [`two_chain`].

**How a pair in ≤₂ moves.** Let x ≤₂ y and x < y, and let f be a strictly increasing map of a set of ordinals below C into itself that preserves ≤₂.

| x | y | Possible? |
|---|---|---|
| stays | stays | yes |
| moves | moves | yes, for example in the third action; then always y < f(x) [`lower_moves`] |
| stays | moves | yes, in the fourth action [`rising_action`] |
| moves | stays | no [`upper_follows`] |

The two points cannot move by different marks, if the arrows are least (Appendix A). In detail: let the names be the ordinals below C, with the laws just described and with arrows of words that preserve ≤₂; and let each arrow be least for its values on the marks [`Least`]. If x is a mark or lies between two marks, then y lies before the next mark, and every word moves both by the same mark [`one_mark`, `one_mark_moves`]. Without this it can fail: in the third action, put the marks at the upper points of pairs instead [`one_mark_least`]. In the third action itself both points stay under all moves, or both lie behind the same mark [`towered_pairs`].

**What the actions do not give.** They give no link between words and patterns.

- In the second action, *every* strictly increasing map of the numbers of the marks preserves both relations [`slide_rel`]. The words enter only as examples of such maps.
- Since the arrows preserve and reflect both relations, a finite set of points keeps its diagram. Its place among the ordinals below C changes.
- Law 5 fails in all four [`core_some_unreached`]. In the second, a name strictly between two marks never becomes a mark [`inner_unreached`].
- Without law 5 the laws say nothing about names that no arrow moves: any two linear orders can be put below and above the critical names [`any_ends`].

**More on the actions** (Appendix A). In place of law 5 there is a law that holds in all four families and in the second, third and fourth action: each arrow is the least strictly increasing map with its values on the names that become marks [`LeastR`]. It does not single out patterns. And the second and the third action can be made over every linear order; the versions that we have there do not have this law.

## 6. What is open, and what is not covered

**Is there one construction?** Not so far. What exists is a list of laws and a largest family with these laws. Three of the four families are one family in three notations. Whether the fourth is the same is the open question. Nothing here produces words, ultrafilters and predilators from one object. Patterns of resemblance cannot have all the laws with arrows that preserve ≤₁, and the four actions do not tie words to patterns. That one construction is impossible is not shown either.

Open:

- Is every critical name over ℕ a critical point (section 4)?
- Can patterns of resemblance have all the laws with arrows that do not preserve ≤₁?
- Is there a rule on finite diagrams for the fourth action, or a version of it over all orders?
- Is there an action in which words and patterns determine each other?

Not covered:

- **Ptykes.** No statement here mentions them.
- **Ultrafilters themselves.** Only profiles are compared, and the profile "identity" is left out. That leaves out much: for a sequence of words with strictly increasing critical points there are free idempotent ultrafilters on its finite products, and none of them is a name in `idempotents` [`tail_no_name`].
- **Laver tables as finite objects**, and the free algebra apart from its critical points.
- **Dilators in general**, and patterns of resemblance with addition or of higher order.

## Appendix A. More on the actions of section 5

*A program for the third action.* A program decides for a given pattern with a chosen point whether some increasing map of the marks moves its name, and if so finds the diagram [`locate_iff`, `locate_some`]. The diagram is cut out of the pattern without search; to decide whether the name moves, two names are compared, by a search that ends but for which no bound is computed.

**A law in place of law 5.** *Each arrow is the least strictly increasing map with its values on the names that become marks* [`LeastR`]. The four families and the second action all have it [`five_new`], and so have the third and the fourth [`towered_new`, `rising_laws`, `Least.weaken`]. If "become marks" is replaced by "are marks", the law [`Least`] fixes the arrows, once order and marks are given [`arrows_unique`].

This is a common form, not a common theory.

- For a family with law 5 the new law is empty [`Laws.leastR`].
- Put a copy of one well-order behind every name of a family with the laws. The result has the new law [`any_blocks`]. So it does not single out patterns.
- Over all linear orders, the versions of the second and the third action that we have do not have the law [`ord_least_fails`, `towerOrd_least_fails`].

**Over all linear orders.** The rules of the second and the third action make sense over every linear order X. The names are then diagrams with a chosen point, whose marks are the critical names over X [`chainOrd`, `towerOrd`]. For the third action it is proved that finitely many names always lie in one diagram, and that their order, ≤₁ and ≤₂ are read from it [`Twr.common`]. All laws over all orders hold except law 5, and so does the property of predilators from section 4 [`chainOrd_frame`, `chainOrd_whole`, `towerOrd_frame`, `towerOrd_whole`]. For the third action, only the marks become marks [`towerOrd_reached`], and the names over X are well-ordered if and only if the critical names over X are [`towerOrd_wf`]. This brings patterns and critical names into one family, but only side by side: the critical names say where a finite pattern stands, and the pattern says nothing about them.

## Appendix B. Files and readers

Two files print the type and the axioms of every name in brackets: `Names.lean` in `lanes/main/agents-2026-12-23/tower-orders/scratch/page/`, for the names added later `PageA.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`, and for the last ones `PageP.lean` in `lanes/main/agents-2026-12-23/pages-3/scratch/`. The definitions of ≤₁, ≤₂ and patterns (`R1_iff`, `R2_iff`, `Str.IsPattern`) are in the library `Alexander313` of a neighbouring project, `Carlson/Semantics.lean` and beside it. Names with a star are in `Extra.lean` beside the first: the numbers in the examples, and three small theorems. The name with two stars is in `Check.lean` in `lanes/main/agents-2026-12-23/check-limit-exact/scratch/`. The partial results on the open question in section 4 and the values of F are in `GeminiTrackALimitExact` and `GeminiTrackALimitExact2`, written by Gemini; second reader N:check-limit-exact. The sentences were compared with the statements in Lean by two sessions that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-combined-2`, an earlier version of the page, and `pages-read`), both of one language model; no outside reader has gone through the page.

## Sources

The data are taken from the papers named or from lists of references in papers that the project has as text; they were not looked up again.

- R. Laver, *The left distributive law and the freeness of an algebra of elementary embeddings*, Adv. Math. 91 (1992), 209–231; *On the algebra of elementary embeddings of a rank into itself*, Adv. Math. 110 (1995), 334–346.
- R. Dougherty, *Critical points in an algebra of elementary embeddings*, Ann. Pure Appl. Logic 65 (1993), 211–241.
- R. Dougherty and T. Jech, *Finite left-distributive algebras and embedding algebras*, Adv. Math. 130 (1997), 201–241; arXiv math/9209202.
- R. Qi, *Notes on Laver tables*, arXiv 2501.06733.
- J.-Y. Girard, *Π¹₂-logic, Part 1: Dilators*, Ann. Math. Logic 21 (1981), 75–219.
- T. J. Carlson, *Elementary patterns of resemblance*, Ann. Pure Appl. Logic 108 (2001), 19–77; *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124.
- G. Wilken, *Pure patterns of order 2*, Ann. Pure Appl. Logic 169 (2018), 54–82, arXiv 1608.08421.

To be looked up: a source for ptykes, and one for idempotent ultrafilters.

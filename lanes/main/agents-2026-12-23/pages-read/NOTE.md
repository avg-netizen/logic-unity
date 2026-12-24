# pages-read: the Mixed page and the Track A page, compared with Lean

24 December 2026, Claude (Opus 5.6), subagent. Read: `lanes/main/mixed/EXPOSITION.md` and `lanes/main/track-a/EXPOSITION.md`, every name in brackets (111 and 104) against its statement and, where the sentence needs it, the definitions behind it. Not read: proofs. No new theorem. Passages on blocked rows are unchanged, and the discussions behind them were not read.

**I am not independent.** On the Mixed page I am the author of the modules `RoadWeakBase{Fin,Kru,Krs,Soc,Bas,Bat,Lst}*`: `cod_lin`, `kt_wo`, `cov_clash`, `Bat.*`, `Uni.kt_stpWO_prv`, `Kru.kt_of_ktl`, `cov_nd_prv`. For these this is no second reading. Of the modules behind the Track A page I wrote none.

## 1. Result

No theorem is quoted wrongly in a way that makes a sentence false, and no name is missing in the library. Wrong or misleading were:

1. **Mixed, answer in short: out of date.** "for every base it is proved on paper, and in Lean with one more condition". Since `Uni.kt_stpWO_prv` RCA₀ derives it for every base with the two conditions of section 5.
2. **Mixed, section 5: "With a wrong parser it would still be true"** holds only for the part "nothing descends". Linearity uses that the parser and the printer fit together.
3. **Mixed, section 5: an opinion as a fact.** "probably a generous one. Nobody has shown …" is a guess on strength and a statement about the literature.
4. **Mixed, section 3, a claim without grade.** That the relation read from the rows is *larger* than covering is in Lean only for the trees of the finite proof (`rcov_of_tree`); the step from the trees of the library is by hand (`audit-combined-13`, item 4).
5. **Mixed, section 3: `beta_reversal` is for the base ε only,** in a section that speaks about every base unless it says otherwise.
6. **Mixed, base steps:** the condition that the rows for different j are shifts of each other (`Segment.shift`) was not said.
7. **Track A, section 4: `movers_same`** speaks about the critical points of the words in *one* element j, not of the whole algebra, and needs composition.
8. **Both pages: "one file prints every name"** was not true for Mixed (14 names missing).

**Not repaired, because the passage belongs to blocked row 11:** Mixed, answer in short: "That every Mixed tape has a least copy is known for one tape only, the shortest beginning". That tape is the stem, and section 4 says rightly that it is *not itself Mixed*. So the sentence should say that it is known for no Mixed tape, only for the common beginning of all. The coordinator should decide.

## 2. Repairs made

Mixed (1def9e3): items 1 to 6 and 8; `depthSegment` named for "form an initial segment" (`type_low` gives only the type; `depthSegment` embeds the canonical tapes of depth ≤ n over any base as an initial segment in those over the base ε, and `base_change` carries this to the other bases); `tape_recognized` named for "gives `none` exactly on …" (`canonQi_eq` alone says only that two programs agree); the paragraph "Covering, seen in the rows" cut into three; its last sentence now says *which* paper proof `audit-combined-18` read, since the paragraph also cites one without a second reader.

Track A (f9ea4ad, 0c3d436): items 7 and 8; `index_app` (the critical point of c·w depends only on that of w), `locate_some` (the diagram found is the right one), `rising_act` and `go_at` (the points behind a mark move with it) named for claims that had no name; the values of κ₀, …, κ₃ now come after the theorem they follow from; "each such ordinal has a name" added, which `core_no_laws` needs; "audit 19" taken out; one sentence on who compared the page with Lean, and that no outside reader has.

Section 5 of the Mixed page agrees with `ROADMAP-DETAILS.md` after items 1 to 3.

## 3. Would a mathematician from outside understand the pages without our files?

**Mixed: the results yes, the objects no.** Places where not:

1. *Ranks* (section 1). The five rules are only cited from another page. Without them no rank can be computed, and "path through the rules" in the names (n, c) has no meaning. The largest gap.
2. *The term `move`* (section 2). No example: a word, the tape it gives, its rank.
3. *Charts* (section 4). The test on a list of numbers is not given; "left power" is not defined.
4. *β-calculus* (section 3). Sequents, cuts and "bounded by v" are not explained, and no paper is named.
5. *Kept rows, pieces, kid blocks, link rows, nesting* (section 5). Used, not defined. The paragraph can only be followed with `rows-cover/PROOF.md`.
6. *Section 7.* "Occurrence" and "agreement", and "the project has a formal test", refer to our plan.
7. *Sources.* Carlson, Wilken and Buchholz are named without a paper.

**Track A: sections 1 to 4 nearly, section 5 no.**

1. *The critical names* (table in section 3). This is the central object, and the row does not say how two terms are compared or what the arrows do. Text 1 below.
2. *F* (section 2). "Counts critical points" does not define F(n).
3. *Profile.* The limit is along the ultrafilter; the page does not say so, nor how profiles are ordered.
4. *`pins`:* "its own finite patterns of embeddings" refers to our files.
5. *Patterns of resemblance* (section 5). ≤₁, ≤₂ and "least copy" are not defined and no paper is named.
6. *The rules on finite diagrams* of the second and the third action are said to exist, but never shown. The ordinals δ and "another ordinal, chosen for a number n" are not described (`first`: the least ordinal that starts an infinite chain in ≤₁; `block n`: the least ordinal ≤₁ a certain point).
7. *Sources.* Laver, Dougherty and Jech, Carlson and Girard without papers.

## 4. Larger changes proposed

**Text 1, Track A, after the table of section 3.** New paragraph (from `Limit.add`, `Limit.Less`, `Limit.active`):

> *How critical names are compared.* To add a place a to the term (n; F), let i be the number of elements of F below a; the result is (uᵢ(n); F ∪ {a}), where uᵢ(n) is the critical point to which uᵢ sends n. To compare two terms, add to each the places of the other, and compare the two numbers; if they are equal, the two terms are the same name. The place number i of F, counted from 0, is in the support if uᵢ and uᵢ₊₁ send n to different points.

**Text 2, Track A, section 2.** F(4) ≥ 22 is right, but a reader who knows the subject will miss the known bound.
- Old: "and F(4) ≥ 22 *(computed from the tables with up to 2²² elements: `lanes/main/agents-2026-12-23/audit-combined-2/scratch/laver2.c`)*."
- New: "and F(4) is so large that it cannot be found by computing tables *(Dougherty; from memory)*. Our own computation gives only F(4) ≥ 22."

**Text 3, Mixed, section 1.** The five rules in five sentences with one computed example, taken from `lanes/main/cross-root/EXPOSITION.md`, section 1. To be written by someone who computes the example with the program; I have not.

**Text 4, both pages.** A list of sources at the end, with exact titles; needs somebody who may look them up.

## 5. Checks

`scratch/PageN.lean` (Mixed, 15 names) and `scratch/PageA.lean` (Track A, 4 names) print the statements and axioms of the names that the older files `PageM.lean` and `Names.lean` do not contain: exit 0 for both; all 19 with propext, Classical.choice, Quot.sound. The older files were not run again.

# One call into the recursive class: second reading

24 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-24-1437-claude-opus56-read-third-call`.
Read: `RoadCrossRootThirdCall`, `RoadCrossRootThirdCallRows` (commit 9756147), `third-one-call/NOTE.md`. **No error in the Lean statements.** The remarks below are about texts.

## 1. Remarks
1. **EXPOSITION B.8 does not say which P is meant.** The sentence stands after the list and has lost its conditions: P is valid, has the rank ε_f of that paragraph, and the one call falls under rule 2, 3 or 5. New text in section 5.
2. **The same passage lists too little as open.** "For tapes that need two or more calls and lead only to tapes that are not flat nothing is proved" leaves out the valid tapes that do not get into the class by such calls at all, for example because rule 4 comes first.
3. **`third_of_narrow`: the hypothesis is about the one tape Q** (no row of Q has more than 6 entries). The header of the module says so. The comment at the theorem says "under the hypothesis that the class has no row of 7 entries at these ranks", which is more than is used. The note is right:
   Q has the rank of P, so the statement on the class gives the hypothesis.
4. **Note, "for 14 ≤ L ≤ 21 it gives only L ≤ 2p-3":** L = 20 is also done [Lean, `narrow_20`]. Left are 14 to 19 and 21.
5. **The factor 3 is an upper bound and is not reached for small p.** For p ≤ 7 a call into the class has at most p+1 rows (computed, section 4). The longest calls known for larger p have 2p-6 rows (`one_exact`).
6. **The exception for rows of 7 may be empty.** No class tape with such a row is known to me, at any rank. In the proof of `class_rows` it arises at one place only, the leaves read off a cone (`TR.lawful`); every other constructor writes rows of at most 6 entries.

## 2. Definitions
| Name | What it is | As on the page? |
|---|---|---|
| `TreeIn Q` | Q is the stem and the rows of a tree with a description | yes, section 2; all ranks of the class, also from C on |
| `Calc.Unary P Q` | P falls under rule 2, 3 or 5, and Q is its call. Not rule 1, not rule 4 | yes [Lean, `unary_iff`] |
| `lens U` | the list of the numbers of entries of the rows | |
| `Tri x y b` | every number in b is ≤ 6, or it is 7 and the two before it are 5, 6 in this order; x, y are the two numbers before b | [Lean, `tri_get`, `rows_iff`] |
| `Att (.low f)` | f < ω^ω or f a limit; f < ε₀ by its type | yes |
| `wN eC f` | for f = ω^(g₁)·m₁ + … the sum of the m·eC(g), with eC(ω) = 3 and otherwise 2 + the number of rows of g | a number computed from f, not a minimum by definition |

That `6 + wN eC f` is the least number of rows of the class at ε_f, so the L of the page, is a theorem (`tapeS_good`, `class_flat`); stated as a least element in `least_is`.

## 3. The theorems in my words [Lean, `scratch/Own.lean`]
- **`my_rows`.** Let Q be in the class. A row of Q has at most 6 entries; or it has 7, the row before it has 6 and the one before that has 5. Equivalent to `class_rows`.
- **`my_call`.** P valid and not under rule 4, its call Q in the class. Then |Q| ≤ 3|P|-7, and |P| ≥ 5. Nothing is asked of the ranks, of stability, or of Q being flat. `back` derives `class_call` from it. No empty case: section 4 has calls for p = 6 and 7.
- **`my_one`.** P valid of rank x, not under rule 4, its call in the class; L the least number of rows of a tape of the class with rank x. Then L+7 ≤ 3|P|. **This holds at every rank x of the class**, not only at ε_f with f < ε₀. It follows at once from `class_call`, because Q has the rank x too (rule 3 cannot apply: x is no successor).
  `one_back` derives `one_call` from it.
- The distance to `ThirdOn` is exactly three rows of P: L+7 ≤ 3p is L+16 ≤ 3(p+3). `ThirdOn` begins at L = 14.

Read by hand in the proof: `Grows` (a row of n ≥ 5 entries becomes rows of n+1 and n+2, or more rows, the second with at least 8), `count_from`, `call_parts`. The first seven rows contain no row of 7 entries, which gives the constant 7. The rest I left to Lean.

## 4. How long is a call into the class? [computation]
All valid tapes P with p rows, not under rule 4, whose call is in the class:

| p | valid tapes | calls in the class, by number of rows | bound 3p-7 | 
|---|---|---|---|
| 4, 5 | 112, 4032 | none | 5, 8 |
| 6 | 318 528 | 6 rows: 2, 7 rows: 1 | 11 |
| 7 | 53 831 232 | 6 rows: 2, 7 rows: 6, 8 rows: 6 | 14 |

- Counted are different tapes Q. None has a row of 7 entries, and in none does the call have more rows than the plain copy, so no completion adds a row.
- One example with 8 rows has a rank whose shortest class tape also has 8: `S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3 (5,7,8)`, 7 rows, the example of the note (L = 8). All others for p ≤ 7 have L = 6.
- p ≤ 6: `Ev.lean`, in Lean throughout. p = 7: the calls by `seven.cpp`, which keeps those with rows of the shape that `Linked` asks for; then for each one the call and the class test in Lean (`Cls.lean`), no difference. For p = 6 both ways give the same three tapes.
- Of the class tapes of the note's search (up to 10 rows, 1656 lines in `Law.10.log`) and the first three examples of section 2 of the page, none has a row of more than 6 entries.

p = 8 was not run. All this lies below L = 14 and says nothing on `ThirdOn`.

## 5. Texts, old and new
Each old passage occurs once in its file. Reader: N:read-third-call.

**EXPOSITION B.8.**
Old: ``If one call leads to a tape of the recursive class that need not be flat, then P has at least (L+7)/3 rows [`one_call`; no second reader yet]. For tapes that need two or more calls and lead only to tapes that are not flat nothing is proved.``
New: ``Let P now be a valid tape of this rank from which one call under rule 2, 3 or 5 leads to a tape of the recursive class, flat or not. Then P has at least (L+7)/3 rows [`one_call`, second reader N:read-third-call], because such a call has at most 3p−7 rows if P has p, at any rank [`class_call`]. This bound is probably not sharp: for p ≤ 7 the call has at most p+1 rows (computed), and the longest ones known have 2p−6 for p ≥ 7. Nothing is proved for tapes that need two or more calls and lead only to tapes that are not flat, nor for tapes that do not come into the class by such calls.``
("Probably" is a guess from these numbers; leave the sentence out if the page is to have none.)

**README, line "How short can a tape outside the class be?".**
Old: ``One call into the class, flat or not: `ThirdCallRows` (`one_call`: at least (L+7)/3 rows, a slightly weaker constant). Nothing on other tapes;``
New: ``One call into the class, flat or not: `ThirdCallRows` (`one_call`: at least (L+7)/3 rows, up to three rows less than in `calls_third`; second reader N:read-third-call). Nothing on other tapes;``

**Comment at `third_of_narrow`**, at the next change of the module.
Old: ``under the hypothesis that the class has no row of 7 entries at these ranks.``
New: ``under the hypothesis that `Q` has no row of 7 entries.``

## 6. Checks
`scratch/Own.lean`: exit 0, axioms propext, Classical.choice, Quot.sound. `leanchecker` on both modules: exit 0 (`kernel.log`). No module changed, no extension tried, nothing on two calls. No safeguard notice.

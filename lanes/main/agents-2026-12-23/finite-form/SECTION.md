### A finite form of covering

Two statements above speak about infinite sequences: "in each sequence of tapes a later one covers an earlier one" and "no sequence descends". There is a finite form, which speaks about numbers only.

> **For every number k there is a number n such that among any n recognized tapes s₀, …, sₙ₋₁, where sᵢ has at most k + i rows, an earlier one is covered by a later one.**

So the first tape may have k rows, and each further tape one row more than the one before was allowed. How the tapes are chosen does not matter; n depends on k only.

**Example.** Take two terms of Mixed, the seed s and *move s s () ()*, and their tapes over the base ε. The *small* tape, for s, has eight rows:

`(0,1,2) (0,1,2,3) (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2 (5,6,7,8)/1 (0,1,2,6,8,9)/3`

The *large* tape has 24 rows: these eight and then sixteen more, from `(3,4,9,10)/1` to `(0,1,2,22,24,25)/3`. The tree of s is a single constant, and it is one of the arguments in the tree of the other term. So the small tape is covered by the large one, but not conversely [`ex_rows` †, `ex_cov` †]. The sequence small, large has what the statement asks for. The sequence large, small has not; it is allowed for k = 24, so for k = 24 two tapes are not enough [`ex_two` †].

| In words | Lean, in every model | As one sentence, derivable in RCA₀ | Read by |
|---|---|---|---|
| **The finite form implies that PAT has no derivation of the empty sequent** | `pat_of_flm` † | yes, `flmAr_patAr_prv` † | the hand proof: `reader-1` |
| **The finite form implies that the usual Peano arithmetic, on codes, does not derive ⊥** | | yes, `flmAr_paAr_prv` † | |
| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i | `flm_of_ffm` † | yes, `ffmAr_flmAr_prv` † | |
| The finite form with the bound 2^(k^(i+1)) implies that PAT has no derivation of the empty sequent | `pat_of_ffm` | yes, `ffmAr_patAr_prv` | `reader-1` |
| Without a bound on the rows the statement is false | `unbounded_not` | no | `reader-1` |

(Names are in the namespaces `Fnf` and `Fnl`, modules `RoadWeakBaseFnf*.lean` and `RoadWeakBaseFnl*.lean`.) In these sentences no variable for a set occurs, neither in the finite form nor in the conclusion: they are statements about numbers [`ar_flm` †, `ar_impFl` †; what the finite form says in a model: `tru_flmArSent` †]. In a model a finite sequence is one number, and a tape is a number that is the code of a proper list and that the parser accepts.

**It is true.** On the usual numbers the finite form holds, with no hypothesis left [`flmArSent_nat` †; for tapes as finite tables, without codes, `flm_tapes` †]. The argument is *compactness*. Suppose that for some k no n is enough. Then for each n there is a bad sequence of n tapes, one in which no earlier tape is covered by a later one. There are only finitely many tapes with at most k + i rows [`rcg_finite`]. So one can choose a first tape with which arbitrarily long bad sequences begin, then a second one in the same way, and so on. This gives an infinite sequence in which no tape is covered by a later one, against the covering principle, which holds by Kruskal's theorem. The argument is indirect: it gives **no bound for n**. It works in the same way for any other bound on the rows that depends on k and i only.

**Why it excludes a contradiction.** Suppose there is a derivation of the empty sequent in PAT. The step of the part above gives trees with falling notations a₀ > a₁ > a₂ > …. One step can make the tree longer, but not by much: for some k the notation aᵢ has at most 2^(k^(i+1)) letters [`small_desc`]. Each notation has a tape with a fixed number of rows and one more for each letter. This is the implication from the larger bound.

For k + i the descent is made slower [`slow` †]. In place of the one notation aᵢ one takes many, all of the form ω²·aᵢ + ω·p + q with numbers p and q. Each of them is larger than each one that belongs to aᵢ₊₁, and ω²·aᵢ has at most three times as many letters as aᵢ. Inside the block for aᵢ one goes down like this: q falls by 1; when q is used up, p falls by 1 and q becomes as large as the number of letters allows, which is one more at each step. If p starts at 2^(k^(i+1)), with k at least 6 as one may assume, this takes so long that aᵢ₊₁ fits when its turn comes. The new sequence has at most K + t letters at the place t, for one K. Take the finite form for this K plus the fixed number of rows, and its n: among the first n tapes an earlier one is covered by a later one. But a covered tape is not after the one that covers it, and these tapes descend. All this is done inside a model of RCA₀, also for nonstandard k and n.

**What is not claimed.**

- No bound for n, and nothing about how fast n grows with k.
- No converse: it is not shown that the finite form follows from "PAT has no derivation of the empty sequent", nor that the form with k + i implies the one with 2^(k^(i+1)).
- That the finite form is true is proved on the usual numbers, in Lean, not in RCA₀. Nothing is said here about whether RCA₀ derives it, nor about its strength.
- Nothing about the number of quantifiers. In the sentence the parser and covering are written out by formulas with further quantifiers over numbers.
- The number of rows is bounded, not the size of the code of a tape.


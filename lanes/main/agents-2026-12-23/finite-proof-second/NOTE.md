# Second reading of the paper proof KT(Σ) ⇒ no descending sequence in the canonical order

23 December 2026 · Claude (Opus 5.6), subagent · Reading and `PROOF.md`: **[hand]**. Module `RoadFiniteProofSec`: **[Lean]** (official build passed; axioms at most propext, Classical.choice, Quot.sound). I had written nothing of FINITE PROOF before this target. No existing module or note was changed.

## 1. Answer on decision 9

**Not yet met, strictly read.** All arrows now have a verdict, and I found no false step in the proof as it stands. But I also had to fill something: the totality section was incomplete, and what I filled has no independent reader. Missing is one more reading of
 (a) `PROOF.md` sections 1 (Lemma R) and 3 (totality), about one page;
 (b) `PROOF.md` as a whole, as a new text: do its definitions and clauses match the library?
Nothing else is open for this condition. Two limits remain on any reading so far: all readers are Claude agents in separate sessions, and the proof is not derived in a formal system. Whether "independent" is satisfied by that is for the user to decide.

## 2. Wrong or incomplete in the first reader's note

1. **Printer missing from the totality section.** A canonical code is a tape U with print(parse U) = U, and the parser itself calls the bases T_k. Neither the rows nor T_k(j) was treated. Both are p.r. by Lemma R.
2. **`process`, `read`, `cnf`, `toExpr`, `shape`, `valN` missing.** `process` is a nested recursion (a value goes back in as an argument), which the table argument does not cover. Filled: `process_fold` [Lean] shows that it is a fold over a list.
3. **The table argument was a sketch.** In the parser the true arguments depend on values already found; one needs a set of possible arguments known beforehand. `readStream` has more arguments (consumed lengths, places) than the note names. Replaced by Lemma R, which needs no bound on values. It holds for nonstandard codes: each step is a primitive recursion on codes of finite sets.
4. **"The bounds are letters and places" is not accurate for `ren_read`.** Its hypothesis has an unbounded "for all m". It is equivalent to a quantifier-free one, now in the text.
5. **`ShapeSubterm`** has, besides the "for all n" that the first reader removed by `valN_nil`, a clause "there is a source with this shape". As written it is not visibly decidable. Replaced by p.r. tests; (b*) is proved again with them (`emb_mono`, `shape_am`, `cover_mono`) [Lean].

None of these changes a result.

## 3. Item 1: verdicts

| Part | Verdict |
|---|---|
| Comparator total, fuel | right; the argument pairs do not depend on values |
| Parser total | right, write-up incomplete (2.3), now filled |
| `canonical` total | right, but `print` was missing (2.1) |
| Length of `powerWord` | right, now `powerWord_length` [Lean]; not needed for totality |
| `before_linear`, `red_pair`, `tidy_red` | right; Π⁰₁ induction on the sum of the weights |
| `valN_nil` | right; superseded by the test `lv` |
| Notation laws (`RoadFiniteProofAudNota`) | right; read line by line; induction on the notation; they cover every use in L1, L2, S2 |
| 108 inductions for Π⁰₁ formulas | right after 2.4 and 2.5 |

On the last row: I printed the formula of every induction (`scratch/Induct2.lean`; same count 108, same 19 flagged) and read the 19 and nearly all others. 17 of the 19 have a quantifier bounded by the base letters of a script, the letters of a word, the terms of a sum, or a length. The other two: `ren_read` (2.4), and `descend_sound`, where "for all T" is only used for the bases T_k, so it is "for all k". Two inductions, `nonote_lt_pow` and `repr_addCopies`, have formulas about ordinals; the notation laws replace them. The program finds inductions by the shape of the eliminator; it is a help for reading, not a proof that the list is complete.

## 4. Item 2: steps marked right "because Lean proves them"

All nine can be read as arguments in RCA₀. No choice, no recursion that is not p.r.; case distinctions only on decidable statements; functions on `Fin d` are finite sequences.

| Step | Induction | Remark |
|---|---|---|
| (5) laws of ⊕, ⊙ | list | needs transitivity (L1) |
| (6) pure sums | none beyond the script | N3, N4 |
| (7) stage step | tree, all stages | now on trees: `stage_mono` |
| (C0) value of the tree | source, inside it script | |
| (8a) tidy | weight | |
| (S3) splitting a word | word, all d | |
| (S4) rebuilding a sorted sum | list | needs transitivity |
| (BL) base letters | word | |
| (REN) renaming | word | 2.4 |

The one place where a predicate is not visibly decidable is `ShapeSubterm` (2.5), in (C0) and (b*).
**(C3)** is dropped. In its place: `ordFour_mono` for exponents and `PureBound`, `pureBound_le_cnfMulPow` for the second argument of b₁, with e < ω^e.

## 5. Files

`PROOF.md`: the proof in one text; its section 11 lists what has no second reader. `lean/LogicUnity/CrossRepo/RoadFiniteProofSec.lean`: `emb_mono`, `shape_am`, `cover_mono`, `stage_mono`, `process_fold`, `powerWord_length`, `unjump_le`, `unshift_le`. `scratch/Defs.lean`: the tape clauses of `PROOF.md` against the library. The other definitions were compared by reading only.

## 6. Not covered

No derivation in a formal system; nothing on independence, exact strength, tightness, consistency strength. Not read again: the upper side (from KT(Σ) to a known principle, with the cited theorem and the translation of ϑ) and the size bounds in `CLOSE.md`. That the parser finds every printed tape is not needed for the chain and not claimed in `PROOF.md`.

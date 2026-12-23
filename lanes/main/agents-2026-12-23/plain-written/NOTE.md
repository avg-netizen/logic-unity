# The rank of a written block by rules; EXPOSITION.md in a new shape

23 December 2026, Claude (Opus 5.6), subagent. Module `RoadCrossRootPlainWritten` (new). No existing module was changed. **CROSS-ROOT itself stays open.**

## 1. The rank of the blocks that `describe` reads [Lean]

- `Item`: a letter with a rank, or a row that points to the start of item i. `copies a t m`: the part t, which begins at item a, written m times; pointers into t point into the same copy.
- `Adds l y`, three rules: nothing adds 0; one more letter of rank r adds r on the right; for a last row that points to the start of the part t, y is the least upper bound of what the lists add in which t is written 1, 2, 3, … times and the row is left out.
- **`adds_iff`**: for a word `w` of the library with `Allowed (lower d w)`: `Adds (itemsOf d ρ w) y ↔ y = amount ρ d w`. `Adds.unique`: at most one y for every list.
- **`adds_closed`**: `Adds s x`, `Adds t y`, `t ≠ []` give `Adds (s ++ after s.length t ++ [.back s.length]) (x + y*ω)`: the case in which no row of t points before t. `adds_first`: a row that points to the first item multiplies by ω.
- `adds_example`: letters x, y, then rows to the first and to the second item: `(x+y)*ω^ω`, for all x, y.
- `WRank n U x`: the rules for written blocks, with ranks. The block of C has the rank C; for P, the jump (n; P, Q) and items that add y the rank is `G(o+y)`, G = `level p (stage εF n) q`, o the least index with `p < G o`.
- **`written_rank`**: `WRank 0 U x ↔ ∃ u, describe (epsStep 5) (stem ++ U) = some u ∧ x = u.val εF`. **`wrank_iff`**: `WRank 0 U x ↔ Written 0 U ∧ PlainRank (stem ++ U) x`.

**Not covered.** The rule for a pointing row is a limit in general. A closed form is given only for a part that points only into itself, and for the example. The rules are stated for the lists of items of written blocks only; nothing is said about pointing rows in other tapes (entry 7 of `lanes/main/BLOCKED-OPUS56.md` was not touched).

## 2. EXPOSITION.md

- Main text: sections 1 to 7, 4650 words without citations, table lines and example blocks (5060 with them). Appendices A to E: 5960 words.
- `scratch/expo.py` builds the file from the version of commit 5eaadc6 (saved as `old.md`, not committed; `git show 5eaadc6:lanes/main/cross-root/EXPOSITION.md`). It moves whole paragraphs and lists every sentence and every citation of the old text that does not occur in the new one. **No citation is lost.** 22 sentences are changed, all because of new section numbers or their new place (list: `scratch/expo.out`).
- New in the text: how to read it; short accounts of descriptions, trees and assembled blocks; the table of all classes; `OrdW`; which class contains which; section 5 (arithmetic on names, fundamental sequences, Hardy functions); the rank rule of part 1 in B.5; open points on `OrdC` and `OrdW`.
- All names cited from `RoadCrossRoot*` exist there (`scratch/cites.py`); the 17 others are older citations from other modules and were not checked again (they were in `../exposition-review-2`: all exist and match the text). The new statements were compared with the notes `fund-seq`, `name-arith`, `name-parts`, `wide-class`, `wider-letters` and with the Lean statements of the main theorems, not with every Lean statement cited.
- The headers of `RoadCrossRootPlain{Blocks,Leaves,Read,Trees}` say "section 2" or "section 3 of the exposition" for what is now in appendix B or C. They were not changed.
- Lanes that were running (wide-reader, tape-hardy, census, short-in-ordz) are not in the text. (The first two are since 8dd472a.)

## 3. Checks

Official build: 6417 jobs, exit 0. 26 theorems audited (`scratch/Axioms.lean`), at most propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.

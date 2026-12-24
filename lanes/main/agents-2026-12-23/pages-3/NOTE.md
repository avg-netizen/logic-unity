# pages-3: the objects that were still unexplained on the Mixed page and the Track A page

24 December 2026, Claude (Opus 5.6), subagent. Commit d849729.

## Still missing

1. **Mixed, section 5:** "pieces" and the seven pointers of `Rcm` are not explained; kid blocks and link rows can now be seen in the example of section 2, but the page does not connect the two places. **Section 3:** the ranked β-calculus is only named. **Section 4:** no word is given that satisfies the third row of the stem.
2. **Track A:** no example of an arrow on a critical name that is not a mark, since none is known (section 4 of the page, open question). The fourth action has no rule, so nothing is explained there.
3. The new passages have had no second reader. A cold reading is planned by the main thread.

## New on the Mixed page (32177 to 35035 characters, 9 percent more)

* Rule 2: two computed examples, one for each reason why a row cannot be copied.
* How the word gives a, with six values for one kid of rank x: 0, 00, 01, 010, 011, 012 give x, x·2, x·ω, x·ω + x, x·ω², x·ω^ω.
* A move term with the word 0 (45 rows) and with the word 01 (46 rows).
* The test for charts, row by row, and what it asks for the stem.

## New on the Track A page (20027 to 23929 characters, 19 percent more)

* Adding a place, with an example; the arrow of a word on a critical name.
* ≤₁ and ≤₂ by their finite conditions; patterns, copies, least copies, with the smallest example.
* The rule on finite diagrams for the second action, and what changes for the third.

No page grew by more than a third, so no appendix is proposed.

## Checks (all exit 0, `scratch/`)

* `Amt.lean`: the six values of words. `Two.lean`: a ≤₁ b and a < b force ω ≤ a; ω ≤₁ ω+1; not ω ≤₂ ω+1. Axioms propext, Classical.choice, Quot.sound.
* `Word.lean`: the tapes and the rule 2 examples (`#eval`, so computation, not proof).
* `PageP.lean`: the statements and axioms of the names added to the two pages.

That the pattern x ≤₁ y has the least copy ω, ω+1 follows from the three statements in `Two.lean` in one line [hand]. The passages on the blocked rows 11, 12 and 20 were not changed.

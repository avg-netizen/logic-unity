# Second reading of `OPEN-TARGETS.md`

24 December 2026 · Claude (Opus 5.6), subagent, reader · claim `2026-12-24-1411-claude-opus56-read-open-targets`. No safeguard stopped this work. Page as of commit 6d99238 (14:16); it changed twice while I read.

**Limits.** I know the project, so the cold reading (section 2) is only an imitation of one. `last_cut_row` and `eq_iff_core_heads_kept` are my own modules; I am not their second reader. DETAILS was compared in the sections RANK, WITNESSES and RECOVER only, the other targets through the notes. "Statement read" is not "proof read". Nothing was built; no new Lean.

## 1. Errors and missing hypotheses

1. **CLOSURE on E, line 103: the last sentence is wrong as logic.** "S_E = C_E needs all three excluded." The three cases follow from a gap. So excluding them is enough for S_E = C_E, but not needed: case 1 taken alone occurs below S_E under a normal measure, gap or no gap (`strict_pin_occurs`, N:check-closure-e). That note has the condition "with the setting", which the page drops. On I the like sentence is right, since there the cases are equivalent to S < K.
2. **Line 103, "walls": the explanation gives the wrong picture.** "Points past which certain rows can be moved freely". In N:closure-e-two-pins a wall p is a point at or below which no row with a roof above p moves an entry, and p is guarded by points up to itself.
3. **CLOSURE on I, part 3: "one subcase" is never named.** It is: the next positive stage of every z < S is below S (`stageJump` = S). I also had the exact form down as too weak ("can keep all facts"); commit 6d99238 (N:read-closure-i) has corrected that, and the new wording agrees with `eq_iff_core_heads_kept`.
4. **Part 2 there:** S = K is false in it, so what is open is whether it occurs at all. The page leaves this to the reader.
5. **RECOVER, line 160:** `separation` assumes total F; not said.
6. **RECOVER, one point:** the point may be a different ordinal for each mover (`one_invariant`); not said.
7. **WITNESSES:** that a least chart projects to a least one is under total F, and so is every "(F) holds" in the table; the raised family also needs 2d ≤ n and n + 1 < q. Not said.
8. **WITNESSES, "all other tapes: everything open"** stands below rows about parts of the second family; it should say "outside the two families".

Right against the sources: RANK, CROSS-ROOT (the line on `names_named` was corrected at 14:12), MIXED, One measure, Track A, and the rest of the tables above.

## 2. Read as an outsider

The questions of 1 (RANK), 3, 4, 5, 8 and 9 can be understood from the page. Those of 2 (WITNESSES), 6 (MIXED) and 7 (RECOVER) only in outline.

**Worth fixing** (texts below): `F` and `H` with two or three meanings each; "reply" and "beaten" (2); "one subcase", "positive stage" (3); "a certain cut u", next to "no point separates the rows as a cut does on I" (4); what kind of classes `OrdC`, `OrdA` are (5); κ₄ (9).

**Not explained, but bearable on a page of this length,** since "Read first" leads to the explanation: "address" (chart), "such tapes" and `narrowSup` (1); "suitable row", "standard completion", "triple", "(R)" (2); "pattern of replies", "cuts" (3); "demand", "roof", "reaches", "movement" (4); `tabS`, "blocks", "side condition" (5); "standard base ε", "word of the tables" (6); "atlas", "words in one letter" (7); κ_x, "iterate of length θ" (8); "pins", "idempotents", "critical name", "transfer", "the last i" (9).

**Read twice:** line 52 (last sentence), the row of part 3, line 95 (first sentence), line 103, the last row of the table in 9.

## 3. The first open cases

| Target | Named on the page | Judgement |
|---|---|---|
| RANK | width 5 | right |
| WITNESSES | n = 4d, if the triple exists | right for the raised family; for (F) in general no first case is known, as the page says |
| CLOSURE on I | three parts, none first | right, and agrees with my two modules. In the named subcase of part 3 what is left is exactly the rows whose first point is a positive core below S |
| CLOSURE on E | three cases, none first | right |
| CROSS-ROOT | `NamesC`: the epsilon numbers from ζ_ω to C | right |
| MIXED | the seed, address 6 (the number v) | right; v alone does not decide, and the page says so |
| RECOVER | two points, movers not related by application | right |
| One measure | none named | right |
| Track A | (0, 7) | right |

## 4. Texts

Each old text occurs exactly once in the page as of 6d99238, also when they are applied in this order (`scratch/texts.py`; it does not write to the page). A is about 1 to 8 above, B is for the reader and can be left out. All together make the page about 260 words longer (3593 to 3852). The last section, "Pages that say the same" (about 130 words), is for us and not for a reader; it could move to `open-targets/NOTE.md`.

### A. Wrong, or without its hypothesis

1. **Line 81, CLOSURE on I, part 3**
   Old: in one subcase the first failure is through a negated fact only
   New: in the subcase that the next positive stage of every z < S is below S, the first failure is through a negated fact only

2. **Line 75, before the table of CLOSURE on I**
   Old: not always their negations, and fixes the points of F below S.
   New: not always their negations, and fixes the points of F below S. The *next positive stage* of z is the least d ≥ z such that every F has such a map into the points below d that fixes the points of F below z.

3. **Line 79**
   Old: and S reached in finitely many positive stages
   New: and S reached from some point below it in finitely many positive stages

4. **Line 83**
   Old: S = K needs a failure excluded in all three. No failure is known to occur.
   New: S = K needs a failure excluded in all three; part 2 must not occur at all. No failure is known to occur. None of the three comes first.

5. **Line 103, CLOSURE on E: the logic of the last sentence**
   Old: S_E = C_E needs all three excluded.
   New: To prove S_E = C_E it is enough to exclude all three in the setting of `left_three`; case 1 taken alone does occur, under a normal measure (`strict_pin_occurs`, N:check-closure-e).

6. **Line 103, walls**
   Old: *walls*, points past which certain rows can be moved freely, come
   New: *walls*, points p such that no row with a roof above p moves an entry at or below p (and one more condition), come

7. **Line 160, RECOVER**
   Old: the patterns can differ already at one point (`separation`)
   New: the patterns can differ already at one point, under total F (`separation`)

8. **Line 156**
   Old: | one arbitrary point | the same
   New: | one arbitrary point, which may be another one for each mover | the same

9. **Line 48, WITNESSES**
   Old: If the old chart is minimal, is the new one? For every valid tape and every suitable row with a request. Lean: `DyadicTests.Universal H`, where H is total F.
   New: If F is total and the old chart is minimal, is the new one, for every valid tape and every suitable row (one to which the completion applies) with a request? Lean: `DyadicTests.Universal H`.

10. **Line 50**
   Old: For *least* charts this cannot happen (
   New: For *least* charts this cannot happen, also under total F (

11. **Line 52**
   Old: has parameters q, d (powers of two) and n. A
   New: has parameters q, d (powers of two) and n, with 2d ≤ n and n + 1 < q; all rows on it assume total F. A

12. **Line 52, end**
   Old: "Comparison": every bad reply is beaten by a good one.
   New: "Comparison": certain numbers have a *height* and are good or bad; for every bad one there is a good one that is higher, up to a fixed bound, or smaller at the same height.

13. **Line 56**
   Old: | all other tapes | everything open |
   New: | tapes outside the two families | everything open |

### B. For the reader

1. **Line 95, CLOSURE on E**
   Old: there is a certain cut u, everything before it is dealt with,
   New: there is a certain point u, everything from an earlier point up to it is dealt with,

2. **Line 59**
   Old: | raised, n = 4d, the triple exists | **first open case of this family**: the comparison at one height (
   New: | raised, n = 4d, the triple exists (for d ≥ 4 no result found that decides whether it does) | **first open case of this family**: the comparison at one height (

3. **Line 13, letters**
   Old: it is not proved here without it.
   New: it is not proved here without it. Letters with a second use: (F) is the question of section 2; F in sections 3 and 4 is a finite set; H inside a Lean name is a proof of total F.

4. **Line 6, names**
   Old: the full ones are in `agents-2026-12-23/open-targets/scratch/Names.log`.
   New: the full ones are in `agents-2026-12-23/open-targets/scratch/Names.log`, except `left_over`, `left_three` and `strict_pin_occurs`, which are in the scratch files of the notes named with them, not in the library.

5. **Line 111, CROSS-ROOT**
   Old: and of a larger class `OrdA` (`NamesA`):
   New: and of a larger class `OrdA` (`NamesA`), both defined by closure under fixed operations on tapes:

6. **Line 193, Track A**
   Old: where κ₄ ≥ 256
   New: where κ₄ is the first number that u₄ moves; κ₄ ≥ 256

7. **Line 93**
   Old: (N:closure-e-transfer).
   New: (N:closure-e-transfer, no second reader yet).

8. **Line 38, RANK**
   Old: open for every n; lower bounds only
   New: open for every n; only lower bounds, unless one adds a hypothesis

# A page on one normal measure, for readers without inner model theory

23 December 2026, Claude (Opus 5.6). The page is `lanes/main/stage-3/EXPOSITION.md`, about 3300 words without the bracketed names. No module and not ROADMAP.md was changed. No new theorem.

**Method.** The statement of every theorem cited on the page was read in Lean, with all hypotheses, before or while its sentence was written; proofs were not read. `scratch/NamesA.lean` and `NamesB.lean` print the statement and the axioms of each cited name: EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound` [Lean]. Two cited theorems stand in audit folders and not in modules: `common_occurs` (audit 19) and `lev_low` (audit 22); the page says so. **Since `stage-3-names` one file replaces these two: `../stage-3-names/scratch/Names.lean`, with both audit theorems.** The notes of the lanes and audits 18 to 22 were read in full.

## 1. Not clear or not verified

- **Not audited yet:** `inner-measure` (fc038cc) and part 2 of `measure-calculus-2` (f9e684e, 203fe92). I compared their main statements with their notes and found no difference. The page says that no audit has read them.
- **The classical comparison theorem** is quoted in the form the notes use. No book or paper was opened. The same holds for every "known" on the page.
- **The step from numbers to L_δ[U]** is by hand in the note of `inner-measure` (functions as graphs; L_δ = J_δ for closed δ). I did not check these arguments. The page lists them as a difference.
- **That `Long` fails for some structures of inner model theory** is the hand argument of audit 20, not checked again.
- **"Ample"** is explained only as "room for a long recursion". The exact definition needs three auxiliary notions and would not help a reader.
- **The order structure** is described by "differences up to ω^k". That all relations definable from < with parameters are among its relations follows from its closure properties; that sentence is in the module header, not a theorem.
- The sentences marked "known" about ultrafilters (diagonal intersections and pressing down, measurable cardinals) are textbook facts; the library has no single theorem for them.

## 2. Where notes, ROADMAP and Lean differ

1. **Two names are declared twice**, so some modules of the stage cannot be imported together: `MainCoitPart.Closed` in `RoadCrossRootMainCoitPartTotal` and `RoadCrossRootMainCoitSigPair`, `MainCoitPart.Good` in `RoadCrossRootMainCoitPartExamples` and `RoadCrossRootMainCoitSigNext`. Lean stops with "environment already contains". No theorem is affected, but no single file can check the whole stage; hence two files in `scratch`. Renaming one of each would repair it. **Done in `stage-3-names`:** the older two are now `ClosedFns` and `EventuallyAffine`.
2. **ROADMAP, row 3, "at most 2^#Ω measures lie below U"** (`card_pred_le`) and the sentence on ranks need Ω well-ordered. The note of `measure-names` says so, the row does not.
3. **ROADMAP, row 3, "missing: L_δ[U] itself as the starting structure with its own functions"** is out of date since fc038cc: `inner_initial`, for closed limits δ of closed ordinals. Still missing are other lengths and all sets.
4. **`stageAgreed_of_limit`** is stated for cardinals θ of the lowest universe only. This has no mathematical weight.
5. **`bottom_map`** goes into the iterate over one more index, a new first one, not into the same iterate. The note says so in its table; the module header does not.

The differences listed in audits 18 to 22 are not repeated; the page uses the corrected versions.

## 3. Left out on purpose

`MainCoit.initial_part` (levels only contained in the named sets, audit 18), replaced by the later theorems; canonical functions for ranks (`Canon`), `AbsRank`; Σ₁ formulas (`los_sigma`, `ext_sigma`); the relative consistency results named in `measure-names-2`.

## 4. For ROADMAP.md (not edited)

Row 3 could link to the page. Points 2 and 3 above.

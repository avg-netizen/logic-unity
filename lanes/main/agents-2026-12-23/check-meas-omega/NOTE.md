# Check of `GeminiMeasBothOmega`: patterns with sums and moving maps along ω

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 21 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1338-claude-opus56-check-meas-omega`. No safeguard stopped this work. A check only: nothing was repaired or extended.

**Verdict.** The reduction holds as stated, with our definitions and no hypothesis. "Undecidable" is not a theorem in Lean: it needs two steps in words and one quoted theorem. With these it is right, and the first question of row 21 is answered: no. The second is answered for a program that gives the *complete* list.

## Over-claims, and what is missing

1. **No theorem in the module says "undecidable" or "no program".** The words computable, `Computable` or `Partrec` occur in no statement.
2. **The last three results are empty as statements.** `decidable_occ_implies_h10`, `min_list_implies_h10` and `candidate_space_implies_h10` end in `∀ S, Decidable S.HasPosSol`. By the axiom of choice this holds for every proposition, without any hypothesis (`conclusion_free` in `scratch/Own.lean`). They are definitions, programs relative to a given program. The header reads them as "deciding … decides Hilbert's 10th Problem"; that is an argument in words. The same holds for `jcopTupleDecidable`, on which the header rests "Σ⁰₁".
3. **"Constructive many-one reduction".** That `compile` is computable is not stated in Lean. It is clear from the definition, which writes finite lists from finite lists [hand].
4. **The quoted theorem (MRDP) is not in mathlib**; there is only the step that the power function is Diophantine. The header says "given MRDP" in one place and leaves it out in others.
5. **"No program lists the minimal copies" is too short.** Shown is: no program gives for every pattern the complete finite list, with the empty list if there is no copy. The proof uses only whether the list is empty. It says nothing on a program that prints minimal copies one after another without saying when it has finished, nor on the lists of patterns that are known to occur.
6. **It is a corollary, not a second result.** A pattern occurs along ω iff it has a minimal copy there (`occurs_iff_exists_minimal`, since the points are well-ordered).
7. **"One measure" is the name of the line.** No measure on all subsets is used: the filter is that of the closed unbounded sets of a regular uncountable θ, for all such θ at once. This is so in our own modules too.
8. The header lists the facts used as `<`, `+`, `Closed`, `1`, `Ind`. Negative signs are used as well, for "is not 1" only. No product facts and no negative facts on movers (`compilePat_no_mul_no_neg_mov`).

## The definitions are ours

The module defines no pattern of its own. `JPat`, `JCop` are those of `RoadCrossRootMainMeasBothPat`, unchanged. Written out (`occurs_iff`):

- **Pattern:** finitely many signed facts on n points: x < y, x + y = z, closed, equal to 1, indecomposable, x·ω^(ω^j) = y; and finitely many movers, each a list of signed facts "x a goes to x b".
- **Occurs along J:** there are n points of the iterate along J so that each fact has its sign, and for each mover *one* increasing map J → J whose shift gives its facts their signs. Along ω: J = ℕ.
- The sum is the sum of ordinals, not the natural sum.

## What is proved in Lean

- **`compile_iff_nat`, `compile_iff_ord`.** For every finite system S of equations v i = 1, v i + v j = v k, v i · v j = v k: S has a solution in positive integers iff the pattern `compile S` occurs along ω, and iff it occurs along any given infinite ordinal. Both directions, every θ, no hypothesis (`own`, stated once more with the definitions written out).
- `minimal_copies_finite`: finitely many minimal copies along every well-order, and one below each copy.
- `exists_mover_iff_fin`: for given names, whether a mover exists is a finite search.

**Cases.** The empty system has a solution, and its pattern, one point, occurs. The system v + v = v has none, and its pattern of 14 points occurs nowhere (`small`). A solution is asked in positive integers; the module says so.

## The step to "undecidable" [hand, one theorem quoted]

1. The quoted theorem, of Matiyasevich, Robinson, Davis and Putnam: no program decides for every polynomial with integer coefficients whether it has a zero in positive integers. The form for all integers or for natural numbers is equivalent; positive integers is the one needed.
2. A polynomial equation becomes a system of the three forms: bring negative terms to the other side, add 1 to both sides, and give each partial sum and product a variable. The new variables are determined by the old ones and are positive.
3. `compile` is computable.

So the right form is used. It is a family: the size of the pattern grows with the system. One fixed polynomial with a parameter also gives a family, since the parameter has to be written into the system. Nothing is claimed for a bounded number of points.

**Consequence for our test.** Its first clause asks for a program that decides which patterns have a copy. So the calculus of *all* patterns with sums and moving maps does not pass along any infinite ordinal. This says nothing on smaller classes, such as the closed patterns.

It fits our own results: patterns with moving maps and no sums stay decidable (`movers_occ_all`), and patterns with sums and no moving maps do too. `compile` uses both.

## The two smaller modules, by statement only

Both have the usual three axioms for the theorems I looked at. Proofs and helper definitions were not read.

- **`GeminiMeasBothNewMovers`** (point 4 of `movers-sums/NOTE.md`). Below ω·2 every copy of a pattern lies in a copy of a closed one with the same number of movers (`gen_in_no_new_movers_lt_omega_mul_two`). For every α ≥ ω·2 there is one pattern with one mover and one copy of it for which at least two movers are needed (`jpat_new_movers_unavoidable_ge_omega_mul_two`). Three more always suffice (`gen_in_three_new_movers`). That three are ever needed is not stated.
- **`GeminiMeasBothClosedPrimrec`** (point 5). A primitive recursive test `ClosedJ` on lists of facts (`closedJ_primrec`). A pattern that passes has a least copy along every α > 0 where it occurs (`closedJ_least`); every `gen D v N` with D closed passes (`gen_closedJ`); every copy of a pattern lies in a copy of one that passes (`closedJ_in`). Not stated: that a pattern with a least copy passes, or that the patterns that pass are exactly the `gen D v N`.

## Texts, old and new

These replace the drafts in `explore-1/D.md`, section 3, points 3 to 5. Each old text occurs once in the committed file.

**ROADMAP.md, ONE MEASURE (b)**

Old: sums with moving maps: blocked row 21.
New: sums with moving maps: no program decides for all patterns whether they occur along ω, or along any other infinite ordinal. The reduction from equations in positive integers is in Lean (`compile_iff_nat`, `compile_iff_ord`, by Gemini, second reader N:check-meas-omega); the rest is by hand, with the MRDP theorem quoted. Smaller classes: blocked row 21.

**stage-3/STATE.md, "Open"**

Old: Occurrence and minimal copies for patterns with sums and moving maps;
New: A level for a class of patterns with sums and moving maps; for all of them occurrence is undecidable along every infinite ordinal (`compile_iff_ord`, by Gemini, second reader `check-meas-omega`; by hand from there, with the MRDP theorem quoted), so no program gives the complete list of minimal copies either;

**stage-3/EXPOSITION.md, section 5**

Old: but it is not known whether occurrence is decidable.
New: but no program decides for all patterns whether they occur along ω: whether a system of polynomial equations has a solution in positive integers can be read off from such a pattern [`compile_iff_nat`, by Gemini, second reader N:check-meas-omega], and by a theorem of Matiyasevich, Robinson, Davis and Putnam, quoted here, no program decides this *(the last step by hand)*. So this way is open for smaller classes of patterns only.

**stage-3/EXPOSITION.md, "Not proved"**

Old: Work on both was stopped; nothing is refuted (section 5).
New: Work on both was stopped. For the second, the class of all patterns is excluded, since no program decides which of them occur; smaller classes are open (section 5).

**ROADMAP-DETAILS.md, "3. One measure"**

Old: while occurrence and the list of minimal copies for all such patterns are open (blocked list, entry 21) and no level is defined
New: while occurrence for all such patterns is undecidable along every infinite ordinal (`compile_iff_ord` [Lean, by Gemini, second reader `check-meas-omega`]; from there by hand, with the MRDP theorem quoted), and no level is defined

**Not to be entered:** "Σ⁰₁-complete", "no program lists the minimal copies" without "complete", and any grade [Lean] for "undecidable". The two smaller modules only with "statements read, proofs not".

**PROVISIONAL-GEMINI.md, row "21, half"**: checked; the row can point to this note, with "the complete list of minimal copies" in place of "the minimal copies". **BLOCKED-OPUS56.md, row 21**: both questions are answered in the negative for all patterns, in the sense above; a level for a smaller class stays open.

## Checks

The definitions, the compiler and all statements of `GeminiMeasBothOmega` were read, and its proofs in part: not the case v i · v j = v k of `compile_sound`, nor the proof of `compile_complete_nat`. For these I rely on Lean.

`leanchecker` on `GeminiMeasBothOmega`: exit 0 (`scratch/kernel.log`). `scratch/Own.lean` checks, usual three axioms, no `sorry`.

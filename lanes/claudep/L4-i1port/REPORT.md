# L4-i1port report (2026-12-13)

**Result: too large, not ported.** The exact constant cone of the seven
theorems is **52 Unity modules** (limit: 45). Nothing was written in
Lineages. Six of the seven theorems together fit (43 modules); the one
that does not is `general_i1_iff_noRecurringM` (49 on its own).
`pointer_words_accessible` alone needs 4 modules and 261 declaration
lines.

A second finding changes what any later port would look like: **no
sub-target can be ported as whole-file copies.** The cone's files contain
other declarations that need much more of Unity. Closing the cone under
"every declaration of every reached file" gives 215 Unity modules for all
seven, 215 for the six, and 212 for `pointer_words_accessible` alone
(Lean-checked). A port under the limit has to keep declaration subsets, as
the three `II6/` files of L2-cones do.

## Numbers

| Target | Unity modules, constant cone (Lean-checked) | Unity constants | source declarations | declaration lines | file lines of those modules |
| --- | --- | --- | --- | --- | --- |
| all seven | **52** | 1,272 | 450 | 5,653 | 10,371 |
| six, without `general_i1_iff_noRecurringM` | **43** | 988 | 332 | 4,129 | 8,793 |
| `general_i1_iff_noRecurringM` alone | 49 | 1,115 | 409 | 5,005 | 9,572 |
| the two `RawTransientClosure` theorems | 40 | | | | 8,093 |
| the three `RawRelativeClosure` theorems | 34 | | | | 7,298 |
| transient + relative (five) | 42 | | | | 8,477 |
| `pointer_words_accessible` alone | **4** | 59 | 27 | 261 | 1,459 |

"Declaration lines" sums the recorded source ranges of the cone's
declarations (deduplicated per module); it leaves out headers,
`namespace`/`open` lines and blank lines. "Source declarations" counts
distinct ranges; the other constants are compiler-generated (`_proof_`,
`match_`, `eq_`, constructors, recursors).

Two of the 52 modules own no source declaration in the cone, only a lemma
Lean generated there on first use: `Lanes.AstraA2.Grow`
(`Layout.mk.congr_simp`) and `Lanes.AstraA6.FirstLimitCopy`
(`Raw.copied.eq_1`). A port would not copy them. Counting only modules
with a source declaration in the cone: 50 for all seven, 42 for the six.
Both readings give the same verdict.

No Lineages module and no `r1Calculator` module owns a constant of the
cone (0 non-library modules outside `LogicUnity`). The seven theorems
depend on Unity and Mathlib only. No `AstraA7`, `AstraA8`, `TrackC` or
`TrackD` module is in the cone or in the 215-module closure.

Source-level estimate (`../L2-cones/nscone2.py --generic=none`, **not
Lean-checked**): 66 modules, 14,722 lines for all seven; 58 for the six;
9 for `pointer_words_accessible`. It over-counts by 16 modules
(`TrackA.ForestRank`, `IterJ`, `LevelTwo`, `OmegaPattern`, `PairLimit`,
`Phi20Limit`, `RankFive`, `RankOp`, `RawMarker`, `TransferLimit`,
`TransferValues`, `UnitForest`, `Lanes.AstraA.Outer`, `AstraA2.Blocks`,
`Repeat`, `Witness`) and misses the two generated-lemma modules above.
Without `--generic=none` it says 151. The import closure of
`RawRelativeClosure` is 431 Unity modules.

## The cone of all seven (Lean-checked)

Columns: constants owned and reachable; source declarations; their lines;
lines of the whole file. The last column marks membership in the cones of
P = `pointer_words_accessible`, S = the six, T = the two transient
theorems, R = the three relative theorems, N =
`general_i1_iff_noRecurringM`.

| Unity module | consts | decls | decl lines | file lines | P S T R N |
| --- | --- | --- | --- | --- | --- |
| `CrossRepo.CheckedRawCallOrder` | 7 | 5 | 50 | 169 | -STRN |
| `CrossRepo.RawAncestrySignatures` | 8 | 2 | 36 | 287 | -STRN |
| `CrossRepo.RawBLPWellFormed` | 49 | 20 | 111 | 130 | -STRN |
| `CrossRepo.RawBoundaryCompletion` | 6 | 4 | 93 | 111 | ----N |
| `CrossRepo.RawBoundaryCopy` | 40 | 13 | 172 | 181 | ----N |
| `CrossRepo.RawBoundaryCore` | 41 | 15 | 131 | 159 | -STRN |
| `CrossRepo.RawCallOrder` | 5 | 3 | 45 | 312 | PSTRN |
| `CrossRepo.RawCompleteObstruction` | 4 | 4 | 29 | 50 | ----N |
| `CrossRepo.RawCompleteReduction` | 31 | 5 | 126 | 149 | -ST-N |
| `CrossRepo.RawCompletionLocality` | 28 | 8 | 87 | 109 | -STRN |
| `CrossRepo.RawCompletionNormal` | 27 | 6 | 168 | 186 | -STRN |
| `CrossRepo.RawCompletionPrefix` | 5 | 3 | 44 | 62 | -ST-N |
| `CrossRepo.RawCompletionTransport` | 9 | 3 | 37 | 62 | -ST-N |
| `CrossRepo.RawEarlierCut` | 35 | 14 | 181 | 213 | ----N |
| `CrossRepo.RawExpansionCompletion` | 27 | 4 | 103 | 123 | -ST-N |
| `CrossRepo.RawInfiniteDichotomy` | 1 | 1 | 1 | 159 | ----N |
| `CrossRepo.RawLimitCofinal` | 1 | 1 | 5 | 78 | -S-R- |
| `CrossRepo.RawLinearExpansion` | 11 | 1 | 61 | 180 | -ST-N |
| `CrossRepo.RawLiteralReach` | 4 | 4 | 4 | 64 | -STRN |
| `CrossRepo.RawMacroLeaves` | 1 | 1 | 1 | 60 | -STRN |
| `CrossRepo.RawNoCycles` | 6 | 3 | 68 | 149 | ----N |
| `CrossRepo.RawNodeProjection` | 63 | 29 | 349 | 408 | ----N |
| `CrossRepo.RawNormalizationReduction` | 18 | 10 | 125 | 147 | -ST-N |
| `CrossRepo.RawOrderedCopy` | 27 | 6 | 143 | 161 | -STRN |
| `CrossRepo.RawPersistentPrefix` | 35 | 18 | 220 | 291 | -STRN |
| `CrossRepo.RawPointerAccessible` | 49 | 22 | 247 | 302 | PSTRN |
| `CrossRepo.RawPointerWords` | 68 | 25 | 276 | 316 | PS--N |
| `CrossRepo.RawProtectedBoundary` | 22 | 7 | 146 | 176 | ----N |
| `CrossRepo.RawRelativeClosure` | 57 | 17 | 272 | 306 | -S-R- |
| `CrossRepo.RawReplicaCompletion` | 34 | 9 | 151 | 175 | -ST-N |
| `CrossRepo.RawReplicaSweep` | 29 | 6 | 169 | 194 | -STRN |
| `CrossRepo.RawSpineCompletion` | 12 | 6 | 67 | 165 | -STRN |
| `CrossRepo.RawStableCopy` | 37 | 8 | 131 | 153 | -STRN |
| `CrossRepo.RawStableFrontier` | 10 | 5 | 62 | 149 | -STRN |
| `CrossRepo.RawStablePrefixAccess` | 11 | 6 | 120 | 143 | -STRN |
| `CrossRepo.RawStableSweep` | 22 | 9 | 143 | 168 | -STRN |
| `CrossRepo.RawTransientClosure` | 99 | 23 | 371 | 415 | -STR- |
| `CrossRepo.RawValidCallOrder` | 9 | 7 | 50 | 144 | -STRN |
| `CrossRepo.RawValidCompletion` | 36 | 9 | 160 | 181 | -STRN |
| `CrossRepo.RawValidCompletionChain` | 16 | 8 | 88 | 125 | -STRN |
| `CrossRepo.RawValidCompletionRows` | 67 | 16 | 202 | 227 | -STRN |
| `CrossRepo.RawValidCopy` | 34 | 13 | 117 | 138 | -STRN |
| `CrossRepo.RawValidExpansion` | 43 | 10 | 152 | 172 | -STRN |
| `CrossRepo.WideCompletionRibbon` | 3 | 1 | 9 | 281 | -ST-N |
| `Lanes.AstraA2.Grow` | 1 | 0 | 0 | 131 | ----N |
| `Lanes.AstraA2.Layout` | 32 | 15 | 68 | 99 | -STRN |
| `Lanes.AstraA2.Prefix` | 1 | 1 | 3 | 121 | -STRN |
| `Lanes.AstraA6.BlockAmplification` | 13 | 2 | 35 | 248 | -STRN |
| `Lanes.AstraA6.FirstLimitCopy` | 1 | 0 | 0 | 190 | -STRN |
| `TrackA.RawBLP` | 72 | 39 | 216 | 529 | PSTRN |
| `TrackA.RawRank3` | 3 | 1 | 3 | 426 | -STRN |
| `TrackA.RawTransfer` | 2 | 2 | 5 | 697 | -STRN |

44 `CrossRepo`, 5 `Lanes`, 3 `TrackA`.

The nine modules that only `general_i1_iff_noRecurringM` needs:
`RawBoundaryCompletion`, `RawBoundaryCopy`, `RawCompleteObstruction`,
`RawEarlierCut`, `RawInfiniteDichotomy`, `RawNoCycles`,
`RawNodeProjection`, `RawProtectedBoundary`, `Lanes.AstraA2.Grow`. They
enter through `NoRecurringM` (defined in `RawNodeProjection` with `Moves`
from `RawCompleteObstruction`) and through `I1_word_and_M`, the lemma the
proof rewrites with.

The definitions in the statements (`Pat`, `rawStep`, `Valid`, `Ranked`,
`NoRecurringM`, `TransientClosure`, `RelClosure`, `CallClosed`, `Under`)
have a cone of 11 modules on their own.

## Sub-targets that fit

- **Smallest: `pointer_words_accessible` alone, 4 modules, 261 declaration
  lines.** 21 declarations of `RawPointerAccessible` (243 lines), 4 of
  `RawPointerWords` (14 lines), `StepR` from `RawCallOrder` (2 lines) and
  one declaration of `TrackA.RawBLP` (2 lines). It is a theorem about
  `List ℕ` and mentions no pattern. As whole-file copies it would need
  212 modules, so it has to be a declaration subset.
- **Largest: the six theorems without `general_i1_iff_noRecurringM`, 43
  modules (42 with source declarations), 4,129 declaration lines.** This
  keeps both equivalences' content that the relative form uses: general
  I-1 ⇔ transient closure, the frontier form, and the three relative
  theorems. Also declaration subsets.
- The three relative theorems alone: 34 modules. The two transient
  theorems alone: 40.

I did not port any of these. The brief's rule is on the seven-theorem
cone, and a 42-file declaration-subset port is a different job from the
whole-file copies the brief describes.

## Statements and axioms (Lean-checked against Unity's compiled files)

`AxiomsUnity.lean` restates each of the seven as an `example` closed by the
Unity theorem, checks by `rfl` that `TransientClosure`, `RelClosure`,
`NoRecurringM`, `Ranked` and `Pat` unfold as written below, and prints
axioms. It ran without error. All seven report `propext`,
`Classical.choice`, `Quot.sound`.

This reads the `.olean` files in `logic-unity/lean/.lake/build` as they
are. It is not a build and does not check that they are current with the
sources. The three top files were compiled after their last edit (file
times), and the working tree is clean for `lean/LogicUnity` except an
untracked `Lanes/AstraA8/FixedDisagreement.lean`, which is outside the
cone. This is weaker than the standard in RULES.md ("its file compiles"):
no file of mine compiled these theorems from source.

```lean
-- RawPointerAccessible
theorem pointer_words_accessible : ∀ w,Allowed w→Acc (StepR step) w
theorem general_i1_iff_noRecurringM : (∀ P,Valid P→Ranked P) ↔ NoRecurringM
-- RawTransientClosure
theorem general_i1_iff_transientClosure : (∀ P,Valid P→Ranked P) ↔ TransientClosure
theorem failure_has_transient_frontier (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ Ranked P.dropLast ∧ ¬ Ranked P
-- RawRelativeClosure
theorem relative_ranked {K : Pat→Prop} (cl : CallClosed K) (hyp : RelClosure K) :
    ∀ P,K P→Valid P→Stable P→Ranked P
theorem ranked_of_under {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X) :
    Ranked P
theorem frontier_under {P : Pat} (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X,Under P X ∧ Valid X ∧ Stable X ∧ Raw.case X=.M ∧ Ranked X.dropLast ∧ ¬ Ranked X
```

Pin: Unity `bb07ff43539790f5b7dc80fcdcabc1aa4e7c408d` (HEAD of
`work/i1-recovery-20261212`). `RawPointerAccessible.lean` and
`RawTransientClosure.lean` last changed in `5093551bd7bf`,
`RawRelativeClosure.lean` in `9d1d73898420`. SHA-256:

- `RawPointerAccessible.lean` `18f8848a561a47a6d25adfb7b984d2315eee6b8c364f34a8fa0268c1e94bd83f`
- `RawTransientClosure.lean` `ebd2c82993c45fe76b5673aceb5887bcf22a2202ca167a7a62dd7a2a014a51ac`
- `RawRelativeClosure.lean` `d193a0ad339408f0aac67a1e7ddbc38d2e01b8e3b23b490c46aa9a5048a2a415`

## Method

1. Source-level estimate with `../L2-cones/nscone2.py` (not Lean-checked).
2. Exact traversal on Unity's compiled files with `lake env lean` from
   `logic-unity/lean`. This elaborates one file of mine against existing
   `.olean` files. It builds nothing and writes nothing under
   `logic-unity/lean`. L-iv6port and L2-cones could not do this because
   Unity had no compiled files then; they measured on the ported copy
   instead.
3. Whole-module closure and declaration line ranges by the same route.

The brief's step 3 says "reported too large", so there is no Lineages-side
traversal and no Lineages build.

## What failed, what was not done

- No port, by the brief's rule. `lean/Proofs/Dec12/I1/` and
  `I1Reductions.lean` do not exist.
- Three shell commands were refused by the allow-list (`git rev-parse`,
  and two compound commands); I got the same information with `git -C ...
  log`, `Grep` and a small script. Nothing was retried in a disguised form.
- The whole-module closure follows constants only. It cannot see a tactic,
  notation or attribute a file uses at elaboration time, so 215 is a lower
  bound for whole-file copies.
- Not checked: Unity's own audit file
  `lean/verification/i1/RawTransientClosureAudit.lean` (named in A-R722),
  and whether Unity's `.olean` files are current beyond the file-time
  check above.
- Not read: the proofs. The descriptions of the proofs in the draft note
  are taken from A-R722 and A-R790 (reading, not Lean-checked).

## Draft note (not written to Lineages)

Proposed path:
`notes/original-problems-2026-12-12/I1-GENERAL-REDUCTIONS-UNITY.md`.

````markdown
# I-1, general form: reductions to one transient row

**Grade: Lean, external.** The seven theorems below are proved in
logic-unity and are not ported here. Their dependency cone is 52
logic-unity modules (5,653 declaration lines), over the limit used for
the earlier ports, and none of it can be copied as whole files.

**General I-1 stays open.** No rank is proved for Qi's p_BO, or for any
pattern that was not already ranked. Every statement here is an
equivalence or a reduction: it says what is left to prove, and proves
none of it.

## Setting

General I-1 asks that every valid literal basic Laver pattern has a
rank. In the logic-unity formalization:

```lean
abbrev Pat := List (Row × ℕ)                    -- Row = List ℕ
def Ranked (P : Pat) : Prop := ∃ α, HasRankRaw P α
structure Valid (P : Pat) : Prop where
  starts : base<+:P
  rows : ∀ i (h : i<P.length),RowAt (i+1) P[i]
```

`HasRankRaw` is Qi's rank (Definition 4.10) as a relation between
patterns and ordinals, with one constructor for each raw case: zero,
deletion, successor, limit, and M. `Valid` is the literal row syntax of
Qi's Definition 2.6: the pattern starts with the two base rows, and each
row is increasing, has at least three entries, owns its two final
addresses and has an allowed step. It does not include realizability.
`Stable P` ("complete") says that every suitable row of P has empty
completion in every extension of P. A pattern is *transient* when its raw
case is M. `rawStep P j` is the j-th raw call of P, and
`StepR rawStep Q P` says Q is one raw call below P.

General I-1 is `∀ P,Valid P→Ranked P`.

## What is proved

```lean
-- the pointer-word calculus is well-founded
theorem pointer_words_accessible : ∀ w,Allowed w→Acc (StepR step) w

-- general I-1 ⇔ no complete raw path meets M infinitely often
theorem general_i1_iff_noRecurringM : (∀ P,Valid P→Ranked P) ↔ NoRecurringM

-- general I-1 ⇔ ranked complete patterns are closed under one transient row
def TransientClosure : Prop :=
  ∀ P,Valid P→Stable P→Raw.case P=.M→Ranked P.dropLast→Ranked P
theorem general_i1_iff_transientClosure : (∀ P,Valid P→Ranked P) ↔ TransientClosure

-- a failure has a ranked complete pattern with one unranked transient row on top
theorem failure_has_transient_frontier (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ Ranked P.dropLast ∧ ¬ Ranked P
```

with

```lean
def NoRecurringM : Prop :=
  ∀ w : ℕ→Pat,(∀ n,Valid (w n) ∧ Stable (w n))→RawCompleteObstruction.Moves w→
    ¬ (∀ N,∃ n,N≤ n ∧ case (w n)=.M)
def Moves (w : ℕ→Pat) : Prop := ∀ n,StepR rawStep (w (n+1)) (w n)
```

In `pointer_words_accessible` a word is a list of naturals, `Allowed w`
says each entry `w[j]` is 0 or satisfies `3 ≤ w[j] < j+3`, and `step`
deletes a final 0 or replaces a final entry `a+1` by `2^(m+1)` shifted
copies of the block from position `a+1-3`. The theorem mentions no
pattern. It is the input that removes the "pure node chart" half of the
earlier reduction, so that `general_i1_iff_noRecurringM` has only the M
condition on its right-hand side.

The relative form works inside a class of patterns:

```lean
structure CallClosed (K : Pat→Prop) : Prop where
  pre : ∀ {P Q},K Q→P<+:Q→base<+:P→K P
  step : ∀ {P Q},K P→StepR rawStep Q P→K Q
def RelClosure (K : Pat→Prop) : Prop :=
  ∀ P,K P→Valid P→Stable P→Raw.case P=.M→Ranked P.dropLast→Ranked P
theorem relative_ranked {K : Pat→Prop} (cl : CallClosed K) (hyp : RelClosure K) :
    ∀ P,K P→Valid P→Stable P→Ranked P

inductive Under (P : Pat) : Pat→Prop
  | self : Under P P
  | pre {Y Z} : Under P Y→Z<+:Y→base<+:Z→Under P Z
  | step {Y Z} : Under P Y→StepR rawStep Z Y→Under P Z
theorem ranked_of_under {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X) :
    Ranked P
theorem frontier_under {P : Pat} (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X,Under P X ∧ Valid X ∧ Stable X ∧ Raw.case X=.M ∧ Ranked X.dropLast ∧ ¬ Ranked X
```

`Under P` is the class generated by one pattern: its raw descendants and
their prefixes that contain the base. So to rank one valid complete
pattern P it is enough to rank each transient pattern X below P, and in
doing so X without its last row may be assumed ranked.

## What is not proved

- **General I-1.** It is equivalent to `TransientClosure` and to
  `NoRecurringM`; neither is proved.
- **A rank for p_BO.** `ranked_of_under` applied to p_BO leaves its
  hypothesis open. No transient row of `Under p_BO` is ranked by these
  theorems. The same holds for every other pattern: the seven theorems
  rank nothing outright except through `pointer_words_accessible`, which
  is about words, and which logic-unity uses to rank valid pure node
  charts (`pure_ranked`, not one of the seven).
- **A measure for the transient step.** The remaining step is one
  transient row over a ranked complete pattern. Under I3 this is the
  descent in Qi's smaller realizations, which rests on the Laver–Steel
  theorem. No syntactic measure replacing it is given. Assuming the
  strict prefix ranked is an assumption on the history, not a descent.
- **Realizable patterns.** `Valid` is literal syntax. The theorems are
  about that calculus and say nothing separate about realizable
  patterns.
- **Identification of any rank with a named ordinal.**

## Effect on this repository

None on status. Any note here that describes general I-1 as needing the
exclusion of an infinite raw path with recurring M can cite the sharper
form: it is equivalent to closing ranked complete patterns under one
transient row, and for a single pattern the rows to treat are those of
its own descendants and their prefixes, over a ranked prefix.

## Pin and cone

logic-unity commit `bb07ff435397`, files
`lean/LogicUnity/CrossRepo/RawPointerAccessible.lean`,
`RawTransientClosure.lean`, `RawRelativeClosure.lean` (Unity notes
A-R713 to A-R732 and A-R790). SHA-256 `18f8848a…bd83f`, `ebd2c829…51ac`,
`d193a0ad…a415` (full values in the measuring session's report,
`logic-unity/lanes/claudep/L4-i1port/REPORT.md`).

The measuring session restated all seven against logic-unity's compiled
files and read their axioms: `propext`, `Classical.choice`, `Quot.sound`.
That is a check of the compiled files as found, not a build from source
here, and it was not reviewed independently.

Cone, by exact constant traversal on those compiled files: 52 logic-unity
modules (44 `CrossRepo`, 5 `Lanes`, 3 `TrackA`), 1,272 constants, 450
source declarations, 5,653 declaration lines. No module of this
repository is in the cone. Unlike the IV-6 and II-6 ports, the
definitions (`Pat`, `rawStep`, `Valid`, `Stable`, `Ranked`) are
logic-unity's own, so a port would bring the pattern calculus with it.
Copying the cone's files whole would need 215 modules.

Sub-targets: `pointer_words_accessible` alone is 4 modules and 261
declaration lines. The six theorems without
`general_i1_iff_noRecurringM` are 43 modules and 4,129 declaration
lines. Either would be a declaration-subset port.
````

Notes on the draft:

- The descriptions of `Stable`, `Allowed`, `step` and `HasRankRaw` are my
  reading of the definitions (`Lanes/AstraA2/Prefix.lean`,
  `RawPointerWords.lean`, `TrackA/RawBLP.lean`), not Lean-checked prose.
  The Lean blocks are copied from the sources.
- "which logic-unity uses to rank valid pure node charts" refers to
  `pure_ranked` in `RawPointerAccessible.lean`; I read its statement and
  proof term, and did not print its axioms.
- The paragraph on Laver–Steel and the missing measure is taken from
  A-R722 and A-R790.
- If the six-theorem or the one-theorem port is done later, the grade
  line and the "Pin and cone" section change as the IV-6 note's did.

## Files left in this directory

- `ConeUnity.lean`, `cone_unity_output.txt`: constant cones of all seven,
  each theorem, and the sub-targets; full constant list for all seven.
- `ConeUnityModules.lean`, `cone_unity_modules_output.txt`: whole-module
  closure.
- `ConeUnityLines.lean`, `cone_unity_lines_output.txt`: declaration line
  ranges.
- `AxiomsUnity.lean`: statements restated, axioms printed.
- `compare.py`, `nscone_all7_output.txt`: source-level estimate against
  the exact cone.

## Single next step

Decide whether a declaration-subset port is wanted. If yes, start with
`pointer_words_accessible` (4 files, about 261 lines, no pattern
definitions), then the six-theorem cone (42 files, about 4,100 lines);
`cone_unity_output.txt` lists every constant to keep. If only whole-file
copies are acceptable, record the seven as "Lean, external" with the
draft note above.

# L5-i1subset report (2026-12-13)

**Result: ported and built.** `lake build Proofs.Dec12.I1Reductions` (run
from `logic-lineages/lean`) completes: 50 ported modules under
`lean/Proofs/Dec12/I1/` plus `lean/Proofs/Dec12/I1Reductions.lean`, 3,025
jobs, no error. The seven theorems are restated there by `exact` of the
ported ones and all seven `#print axioms` lines read
`[propext, Classical.choice, Quot.sound]`. No proof and no statement was
changed. One declaration outside L4's constant list had to be kept
(`step_nil`); no instance, attribute or import had to be added by hand.
The stop rule is met.

General I-1 is still open. The port changes where the seven reductions
are checked, not what they say.

## What was built (Lean-checked)

```
$ lake build Proofs.Dec12.I1Reductions        # in logic-lineages/lean
info: Proofs/Dec12/I1Reductions.lean:75:0: 'Proofs.Dec12.I1.pointer_words_accessible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:76:0: 'Proofs.Dec12.I1.general_i1_iff_noRecurringM' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:77:0: 'Proofs.Dec12.I1.general_i1_iff_transientClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:78:0: 'Proofs.Dec12.I1.failure_has_transient_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:79:0: 'Proofs.Dec12.I1.relative_ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:80:0: 'Proofs.Dec12.I1.ranked_of_under' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/I1Reductions.lean:81:0: 'Proofs.Dec12.I1.frontier_under' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3025 jobs).
```

Staging, as the brief asked:

1. **Stage 1, `pointer_words_accessible` alone: 4 modules, 28
   declarations, 262 declaration lines.** `lake build
   Proofs.Dec12.I1.RawPointerAccessible` succeeded on the first run.
   `Stage1Axioms.lean` (run with `lake env lean`) restated the theorem and
   printed `[propext, Classical.choice, Quot.sound]`.
2. **Stage 2, all seven: 50 modules, 414 declarations, 5,612 declaration
   lines** (7,326 file lines with headers, `namespace`/`open` lines and
   blank lines). Succeeded on the first run. The four stage-1 files were
   regenerated with their full subsets; the stage-1 versions are kept in
   `superseded/gen02/`.

The other output of the build is 14 linter warnings in 10 files (unused simp
argument, `simpa` where `simp` suffices, a `change` that does nothing,
one unused variable, `<;>` where `;` suffices). They are in proofs copied
verbatim, so I left them. There is no `sorry` warning.

`I1Reductions.lean` also checks by `rfl` that `TransientClosure`,
`RelClosure`, `NoRecurringM`, `Moves`, `Ranked` and `Pat` unfold as the
note states them (same checks as L4's `AxiomsUnity.lean`, plus `Moves`).

The port imports ported modules and Mathlib only. No other Lineages
module is imported by any file under `I1/`.

## The seven statements: identical to Unity's text

`verify_port.py` cuts each of the seven declarations (doc comment,
statement and proof) out of the Unity source and out of the ported file
and compares the strings. All seven are **identical**, byte for byte:

| Theorem | Unity file | lines compared | result |
| --- | --- | --- | --- |
| `pointer_words_accessible` | `RawPointerAccessible.lean` | 3 | identical |
| `general_i1_iff_noRecurringM` | `RawPointerAccessible.lean` | 4 | identical |
| `general_i1_iff_transientClosure` | `RawTransientClosure.lean` | 3 | identical |
| `failure_has_transient_frontier` | `RawTransientClosure.lean` | 9 | identical |
| `relative_ranked` | `RawRelativeClosure.lean` | 48 | identical |
| `ranked_of_under` | `RawRelativeClosure.lean` | 6 | identical |
| `frontier_under` | `RawRelativeClosure.lean` | 5 | identical |

There is no rename inside the statements to allow for. The earlier ports
(`Proofs/Dec12/IV6`) keep the declaration namespace `LogicUnity. …` and
rename only the module path, and this port does the same: the ported
theorem is `LogicUnity.CrossRepo.RawPointerAccessible.pointer_words_accessible`
in module `Proofs.Dec12.I1.RawPointerAccessible`. The restatements in
`I1Reductions.lean` are in namespace `Proofs.Dec12.I1`. I checked that no
other Lineages file declares a namespace under `LogicUnity.TrackA`,
`LogicUnity.Lanes` or `LogicUnity.CrossRepo.{Raw*,Checked*,Wide*}`, so
the names cannot clash with the IV-6, II-6 or Seed ports (grep, not
Lean-checked; no module imports both sets yet).

The same script compares every ported file against its source: the lines
the header lists as kept are read from the Unity file and compared with
the port's body. **50 files, 6,083 non-blank lines, all identical**, with
one class of exception that the script checks separately: `open` lines
(next section). This is a text comparison by script, not a Lean check.
Identity of text does not by itself give identity of meaning, because a
name could resolve differently in a smaller environment; the `exact`
restatements in `I1Reductions.lean` are the Lean check that the seven
statements mean what the restated text says.

## What was changed, and what was not

Not changed: any statement, any proof, any doc comment, any definition,
the order of declarations, the declaration namespaces.

Changed or added by the generator:

- **Import lines.** Each file imports the ported modules that are in the
  Unity import closure of its source module (transitively reduced), and
  the Mathlib imports found in that closure and not already supplied by a
  ported import. This is a superset of what the kept declarations use. I
  chose it because it reproduces the environment Unity compiled in; a
  minimal import list would need a second Lean traversal and would risk
  changing what `simp` and instance search see.
- **`open` lines.** A namespace that Unity declares but that has no
  declaration in the port's import closure is removed from the list,
  since Lean rejects `open` of an unknown namespace. Example:
  `RawCallOrder.lean` line 11 loses `LogicUnity.CrossRepo.OmegaLinedSeeds`.
  Every removal is listed in the header of the file it was made in.
- **A provenance header** per file: Unity path, the last Unity commit
  that changed the file, Unity HEAD at generation, SHA-256 of the source,
  "DECLARATION SUBSET", the source line ranges kept, the `open` removals,
  the names omitted, and the items kept beyond the constant list.
- **Dropped:** `#print axioms` lines, interior `/-! -/` section comments,
  and the declarations outside the cone. The module doc comment at the
  top of each file is kept.

## One declaration beyond L4's constant list

L4's traversal walks compiled terms. A kept declaration can name
something in its source that leaves no constant in the term. Such a case
exists:

- `RawPointerAccessible.step_nil` (`theorem step_nil (m : ℕ) : step [] m=none := rfl`),
  used as `simp [step_nil]` in `good_step` and `good_accessible`. A `rfl`
  lemma given to `simp` is applied by definitional unfolding and does not
  appear in the proof term. Without it both proofs fail with an unknown
  identifier.

The generator found it before any build, from the `.ilean` files Lean
wrote beside Unity's compiled modules. Those record every constant each
declaration names in its source, with positions. The kept set is: the
declarations owning a constant of L4's cone, closed under these source
references. The closure added `step_nil` and nothing else, reached no
module outside L4's 52, and left no reference unresolved. This explains
L4's count of 22 declarations for `RawPointerAccessible` against 23 kept
here.

`EXTRA_KEEP` and `EXTRA_IMPORT` in the script, meant for items found by
build failures (instances, unnamed simp lemmas), are empty. The
`deriving DecidableEq, Repr` clause on `Raw.Case` is inside the kept
declaration and came with it; `instance needsDecidable` is in L4's list.

## Counts against L4

| | L4 (constant traversal) | this port |
| --- | --- | --- |
| modules | 52, of which 50 own a source declaration | 50 |
| source declarations | 450 | 414 top-level declarations (413 + `step_nil`) |
| declaration lines | 5,653 | 5,612 |
| `pointer_words_accessible` alone | 4 modules, 27 declarations, 261 lines | 4 modules, 28 declarations, 262 lines |

The two modules not ported are the ones L4 named: `Lanes.AstraA2.Grow`
and `Lanes.AstraA6.FirstLimitCopy` own only a lemma Lean generated there
on first use (`Layout.mk.congr_simp`, `Raw.copied.eq_1`). Lean
regenerates such lemmas where they are needed, and the build confirms it.
The same holds for four more generated constants that sit in a module
other than their parent's (`copied.match_1.splitter`, `inserted.eq_1`,
`chainXs.eq_2`, `comp.eq_1`, listed in `port_log_all.txt`).
`instDecidableEqCase` and its two proof constants are listed there too;
they come from the `deriving` clause of `Raw.Case`, which is kept.

The difference 450 against 413 and 5,653 against 5,611 is, as far as I
can tell, L4 counting constructors and structure fields as separate
ranges (they have their own source ranges inside the parent's), while I
count top-level commands. I did not verify this range by range. What is
verified is the other direction: every one of L4's 1,272 constants is
either under a kept declaration or one of the nine generated constants
just named (`port_log_all.txt`, lines "cone constants not under a kept
declaration" and the two `S` lines). The comparison of 37 extra ranges
with constructors and fields fits one case I looked at:
`RawBoundaryCopy` has 4 top-level declarations, all kept, and L4 counts
13 there; one of the four is a structure.

By directory: 44 `CrossRepo`, 3 `Lanes` (`Layout`, `Prefix`,
`BlockAmplification`), 3 `TrackA`. 24 of the 50 files keep every
declaration of their source; they still differ from a whole-file copy in
imports and `open` lines.

## Per-module table

Kept / total top-level declarations, and kept declaration lines.

| Ported file (`Proofs/Dec12/I1/`) | kept | decl lines |
| --- | --- | --- |
| `CheckedRawCallOrder` | 5/15 | 50 |
| `RawAncestrySignatures` | 2/19 | 36 |
| `RawBLPWellFormed` | 13/13 | 104 |
| `RawBoundaryCompletion` | 4/4 | 93 |
| `RawBoundaryCopy` | 4/4 | 163 |
| `RawBoundaryCore` | 15/15 | 131 |
| `RawCallOrder` | 3/31 | 45 |
| `RawCompleteObstruction` | 4/4 | 29 |
| `RawCompleteReduction` | 5/5 | 126 |
| `RawCompletionLocality` | 8/8 | 87 |
| `RawCompletionNormal` | 6/6 | 168 |
| `RawCompletionPrefix` | 3/3 | 44 |
| `RawCompletionTransport` | 3/4 | 37 |
| `RawEarlierCut` | 14/14 | 181 |
| `RawExpansionCompletion` | 4/4 | 103 |
| `RawInfiniteDichotomy` | 1/17 | 1 |
| `RawLimitCofinal` | 1/4 | 5 |
| `RawLinearExpansion` | 1/8 | 61 |
| `RawLiteralReach` | 4/8 | 4 |
| `RawMacroLeaves` | 1/5 | 1 |
| `RawNoCycles` | 3/11 | 68 |
| `RawNodeProjection` | 29/30 | 349 |
| `RawNormalizationReduction` | 9/9 | 123 |
| `RawOrderedCopy` | 6/6 | 143 |
| `RawPersistentPrefix` | 18/19 | 220 |
| `RawPointerAccessible` | 23/25 | 248 |
| `RawPointerWords` | 25/25 | 276 |
| `RawProtectedBoundary` | 7/8 | 146 |
| `RawRelativeClosure` | 11/11 | 266 |
| `RawReplicaCompletion` | 9/9 | 151 |
| `RawReplicaSweep` | 6/7 | 169 |
| `RawSpineCompletion` | 6/10 | 67 |
| `RawStableCopy` | 8/8 | 131 |
| `RawStableFrontier` | 5/12 | 62 |
| `RawStablePrefixAccess` | 6/6 | 120 |
| `RawStableSweep` | 9/9 | 143 |
| `RawTransientClosure` | 23/23 | 371 |
| `RawValidCallOrder` | 7/13 | 50 |
| `RawValidCompletion` | 9/9 | 160 |
| `RawValidCompletionChain` | 8/9 | 88 |
| `RawValidCompletionRows` | 16/16 | 202 |
| `RawValidCopy` | 13/13 | 117 |
| `RawValidExpansion` | 10/10 | 152 |
| `WideCompletionRibbon` | 1/23 | 9 |
| `Layout` (from `Lanes/AstraA2`) | 8/10 | 61 |
| `Prefix` (from `Lanes/AstraA2`) | 1/9 | 3 |
| `BlockAmplification` (from `Lanes/AstraA6`) | 2/13 | 35 |
| `RawBLP` (from `TrackA`) | 32/54 | 205 |
| `RawRank3` (from `TrackA`) | 1/26 | 3 |
| `RawTransfer` (from `TrackA`) | 2/40 | 5 |

The two declarations of `RawPointerAccessible` that are omitted are
`pure_ranked` and `beforeM_accessible`; neither is in the cone of the
seven.

## Pin

Unity HEAD moved twice while I worked (`b5c365624cec` at the start,
`5ac85c0ce5d3` at generation); other sessions were committing. So each
header records the last commit that changed that source file and the
file's SHA-256, which do not depend on HEAD, and HEAD at generation as a
third field.

- None of the 50 source files changed after L4's pin `bb07ff435397`. The
  only commit since then under `CrossRepo`, `TrackA`, `Lanes/AstraA2` or
  `Lanes/AstraA6` is `7eb7a68`, which adds a new file
  `CrossRepo/RawRelativeMoving.lean`. That file is not one of the seven's
  sources and is not ported.
- The three top files have the SHA-256 values L4 recorded (`18f8848a…`,
  `ebd2c829…`, `d193a0ad…`), last changed in `5093551bd7bf`,
  `5093551bd7bf`, `9d1d73898420`.
- `git status` under `lean/LogicUnity` showed untracked files only, in
  `Lanes/AstraA7`, `AstraA8` and `FableC1`; no tracked file was modified.
- Toolchain and Mathlib are the same in both repositories:
  `leanprover/lean4:v4.32.0-rc1`, Mathlib `360da6fa66c1`.

## Not checked, and limits

- **Unity was not built.** The selection reads L4's constant list and
  Unity's `.ilean` files as found on disk. If those were stale the port
  could be missing a declaration, but then the Lineages build would have
  failed, and it did not. The generator also compares each kept
  declaration's recorded position with the source text and found no
  disagreement.
- **The port is a subset, so it proves nothing about the omitted
  declarations**, and it is not evidence that Unity as a whole builds.
- **Only the seven are restated and axiom-checked.** The other 407 kept
  declarations compile, and the seven's axiom lists cover everything the
  seven use, but I printed axioms for the seven only.
- **No independent review** of the meaning of the definitions (`Valid`,
  `Stable`, `HasRankRaw`, `rawStep`). They are Unity's text, unchanged. I
  did not read the proofs.
- **Imports are wider than needed** (see above). Trimming them is
  possible and was not attempted.
- **The generator's parser handles the syntax these 52 files use**
  (top-level commands at column 0; `theorem`, `def`, `abbrev`,
  `structure`, `inductive`, `instance`, with `private` and
  `noncomputable`; doc comments; `termination_by` and `deriving` at
  column 0). It stops with an error on a top-level line it does not
  recognise. It is not a general Lean splitter.
- Five shell commands were refused by the allow-list (output redirection
  to a file, a pipe into `tee`, and compound or here-document commands).
  I used the file tools and plain commands instead; nothing was retried
  in a disguised form. As a result
  there is no saved build log file: the build output is quoted above from
  the terminal.

## Draft replacements for the note (not written to Lineages)

For `notes/original-problems-2026-12-12/I1-GENERAL-REDUCTIONS-UNITY.md`.

**First paragraph** (replaces "**Grade: Lean, external.** … none of it
can be copied as whole files."):

```markdown
**Grade: Lean, built here.** The seven theorems below are proved in
logic-unity and ported into this repository as a declaration subset:
50 modules under `lean/Proofs/Dec12/I1/`, 414 declarations, 5,612
declaration lines, every one copied verbatim. `lean/Proofs/Dec12/I1Reductions.lean`
restates the seven and closes each by `exact` of the ported theorem;
`lake build Proofs.Dec12.I1Reductions` succeeds and prints `propext`,
`Classical.choice`, `Quot.sound` for all seven. The port is a subset
because the cone's files cannot be copied whole (that would need 215
logic-unity modules).
```

**Pin and cone** (replaces the section from "logic-unity commit
`bb07ff435397`" to the end of the "Sub-targets" paragraph):

```markdown
## Pin and cone

Source: logic-unity, files
`lean/LogicUnity/CrossRepo/RawPointerAccessible.lean`,
`RawTransientClosure.lean`, `RawRelativeClosure.lean` and the 47 other
files of their cone (Unity notes A-R713 to A-R732 and A-R790). The three
were last changed in logic-unity commits `5093551bd7bf`, `5093551bd7bf`
and `9d1d73898420`; SHA-256 `18f8848a…bd83f`, `ebd2c829…51ac`,
`d193a0ad…a415`. Each ported file records in its header the source path,
the last logic-unity commit that changed it, the SHA-256 of the source,
the source lines kept and the declarations omitted. No source file of
the cone changed between the measuring pin `bb07ff435397` and the
generation of the port (logic-unity HEAD `5ac85c0ce5d3`).

The port keeps, from each file, the declarations in the cone of the
seven theorems, with their doc comments, in source order. No statement
and no proof was changed. A script compared all 50 ported files with
their sources line by line (6,083 non-blank lines) and the seven
theorems as whole declarations: identical. What differs from the source
files is outside the declarations: the import lines, the `open` lines
(namespaces with no ported content are dropped, each listed in the
file's header), and the omission of `#print axioms` lines and section
comments. The declaration namespaces are logic-unity's (`LogicUnity.…`),
as in the IV-6 and II-6 ports.

Cone: 50 modules (44 from `CrossRepo`, 3 from `Lanes`, 3 from `TrackA`).
The kept set is the exact constant cone measured on logic-unity's
compiled files (52 modules, 1,272 constants; two of the 52 own only a
lemma Lean generates on first use and have no file here) plus one `rfl`
lemma, `step_nil`, which two kept proofs pass to `simp` and which leaves
no constant in a compiled term. The port imports Mathlib and its own
modules only; no other module of this repository is in the cone. Unlike
the IV-6 and II-6 ports, the definitions (`Pat`, `rawStep`, `Valid`,
`Stable`, `Ranked`) are logic-unity's own, so the port brings the
literal pattern calculus with it. They were not reviewed independently
here.

`pointer_words_accessible` alone is 4 of the 50 modules (28
declarations, 262 lines) and was built first on its own.

Generator, verification script and logs:
`logic-unity/lanes/claudep/L5-i1subset/` (`port_subset.py`,
`verify_port.py`, `port_log_all.txt`).
```

Two more places in that note would then be out of date, outside the two
paragraphs the brief asked for: the sentence "The measuring session
restated all seven against logic-unity's compiled files … not a build
from source here" (now superseded by the build here), and any
status-table line that grades these as external.

## Files

In `logic-lineages/lean/` (new, untracked, not committed):

- `Proofs/Dec12/I1/*.lean`, 50 files, generated.
- `Proofs/Dec12/I1Reductions.lean`, written by hand.

In this directory:

- `port_subset.py`: the generator (`--stage pwa`, `--stage all`,
  `--dry-run`).
- `verify_port.py`: text comparison against the Unity sources; scan for
  `sorry`, `native_decide`, `axiom`, `admit`, `unsafe`,
  `implemented_by`, `extern` (none found).
- `port_log_pwa.txt`, `port_log_all.txt`: per-module selection, imports,
  `open` removals, uncovered generated constants. In the `pwa` log every
  declaration except the root carries an `X` line and is counted as
  "outside the constant traversal": that stage selects from the root by
  source references alone and does not consult L4's list, so the label
  means nothing there. In the `all` log the one `X` line is `step_nil`.
- `Stage1Axioms.lean`: the stage-1 check.
- `superseded/gen01/`, `superseded/gen02/`: earlier generated versions of
  the four stage-1 files, kept instead of being overwritten. `gen01` is
  from a first, name-matching selection that I replaced with the `.ilean`
  one before any build; `gen02` is the stage-1 output that built.

## Single next step

The parent session reviews and commits `lean/Proofs/Dec12/I1/` and
`I1Reductions.lean`, then applies the two draft paragraphs to
`I1-GENERAL-REDUCTIONS-UNITY.md` and regrades the seven from "Lean,
external" to built here.

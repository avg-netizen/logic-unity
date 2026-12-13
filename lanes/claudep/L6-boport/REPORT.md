# L6-boport report (2026-12-13)

**Result: ported and built.** `lake build Proofs.Dec12.PBORank` (run from
`logic-lineages/lean`) completes: 3,088 jobs, no error, no `sorry`
warning. `pBO_has_rank : ∃ α, HasRankRaw pBO α` is stated there on the
literal seven rows and closed by the ported `bo_ranked`; its axioms are
`propext`, `Classical.choice`, `Quot.sound`. The three faithfulness
lemmas are restated and print the same three axioms.
`lake build Proofs.Dec12.I1Reductions` still completes (3,032 jobs, seven
axiom lines as before). No proof and no statement was changed. The stop
rule is met.

General I-1 is still open. One pattern is ranked, and the ordinal is not
identified.

## 1. The cone (Lean-checked traversal of compiled files)

`ConeBO.lean`, run with `lake env lean` from `logic-unity/lean`. Nothing
in Unity was built. It repeats `pBO`, `named_bo_literal` and `pBO_has_rank` of the pin
`lean/verification/i1/BoRankedPin.lean` in a namespace (the pin is not a
compiled module), prints the axioms of that copy
(`[propext, Classical.choice, Quot.sound]`), and walks every constant
reachable from the roots through types and values. Output:
`cone_bo_output.txt`.

| Roots | Unity modules | Unity constants | source ranges | lines of those ranges |
| --- | --- | --- | --- | --- |
| `pBO_has_rank`, `copyable_of_kind`, `del_only_transient`, `case_eq_kind` (label `BO4`) | **100** | 2,161 | 805 | 7,914 |
| `pBO_has_rank` alone | 99 | 2,148 | 796 | 7,831 |
| the three lemmas alone | 4 | 48 | 29 | 155 |
| the seven reductions, measured again (`ALL7`) | 52 | 1,272 | 450 | 5,653 |
| all eleven | 114 | 2,781 | 1,012 | 11,051 |

"Source ranges" counts constructors and structure fields separately, as
L4 did. The `ALL7` row equals L4's figures. No module outside
`LogicUnity`, Mathlib and the Lean libraries is in any cone.

As a port, counted in top-level declarations by the generator
(`port_bo.py --labels BO4 --dry-run`): **the cone of the four roots is
100 modules, 740 declarations, 7,859 declaration lines.** Two of the 100
cone modules own only lemmas Lean generates on first use
(`AstraA.CopyChild`, `AstraA6.FirstLimitCopy`) and have no file; two
modules outside the constant cone are reached by source references
(`AstraA7.ActivationOrder`, `AstraA7.TreeOrder`, see section 2).

## 2. The port

`lean/Proofs/Dec12/I1/` in logic-lineages now holds the union of both
cones:

| | modules | declarations | declaration lines |
| --- | --- | --- | --- |
| earlier (L5) files, untouched and reused by import | 44 | 367 | 5,342 |
| earlier files extended to the union of both subsets | 6 | 71 | 527 |
| new files | 63 | 497 | 5,114 |
| total | **113** | **935** | **10,983** |

Against L5's 50 modules, 414 declarations and 5,612 lines, the addition
is 63 modules, 521 declarations and 5,371 lines.

- The six extended files, with kept declarations before and after:
  `RawBLP` 32 → 33 of 54, `RawRank3` 1 → 9 of 26, `RawTransfer` 2 → 4 of
  40, `Prefix` 1 → 9 of 9, `RawLiteralReach` 4 → 6 of 8,
  `RawValidCallOrder` 7 → 10 of 13. Their L5 versions are in
  `superseded/gen01/`.
- By origin: 49 `CrossRepo`, 3 `TrackA`, 49 `Lanes/AstraA7`, 5
  `Lanes/AstraA2`, 3 `Lanes/AstraA8`, 2 `Lanes/AstraA`, 2
  `Lanes/AstraA6`. 46 of the 113 files keep every declaration of their
  source.
- `LogicUnity/Lanes/AstraA7` and `AstraA8` were read, not touched.
- Per-module figures, imports and `open` edits: `port_log_BO4_ALL7.txt.2`
  (the final run).

The generator is `port_bo.py`. It loads L5's `port_subset.py` as a module
and uses its source splitter, `.ilean` reader and closure under source
references unchanged. What it adds:

1. It reads the cone from `cone_bo_output.txt` (labels `BO4` and `ALL7`).
2. A cone constant is mapped to its declaration by the position Lean
   recorded in the `.ilean` file, with the name as fallback. This finds
   the four instances without a name in the new cone (`Decidable (Clear
   …)`, `(Local …)`, `(moved …)`, `(mark …)`), which a match by name
   misses.
3. A file of the L5 port whose kept declarations and source SHA-256 are
   unchanged is not rewritten. The imports of the other files are
   computed from what those files actually import.
   `port_bo.py --labels ALL7 --dry-run` reproduces L5 exactly: 50
   modules, 414 declarations, 5,612 lines, all 50 unchanged.
4. A file that changes is copied to `superseded/genNN/` first.
5. Two source files are both named `Packets.lean`, so their ports are
   `AstraA7Packets.lean` and `AstraA8Packets.lean` (stated in each
   header). Module names are otherwise the last component, as in L5.

Kept beyond the constant list, all found by the `.ilean` closure before
any build (five declarations):

- `RawPairWords.step_nil` and `RawPointerAccessible.step_nil`: `rfl`
  lemmas given to `simp` (the second is L5's).
- `ActivationOrder.Plan`, `TreeOrder.Tree`, `Attach.Stamp`: types named
  on `variable` lines of kept files. The generator keeps every context
  line of a file, so these lines need their types even where no kept
  declaration uses the variable. This is why two modules outside the
  constant cone have a file.

`EXTRA_KEEP` and `EXTRA_IMPORT` are empty.

### One build failure, and the fix

The first build stopped at `Floor.lean`:

```
error: Proofs/Dec12/I1/Floor.lean:23:23: Unknown constant `LogicUnity.Lanes.AstraA7.Stages.stage`
```

The line is `open Stages (startTape stage block stages)`. `stage`,
`block` and `stages` are outside the cone. L5's rule for `open` lines
(drop a namespace with no ported content) did not cover a list of names.
I extended it: a name in `open NS (a b c)` with no ported declaration is
dropped, and the header lists it. `Floor.lean` now has
`open Stages (startTape)`. No declaration was touched. This is the only
such edit; the 21 other `open NS (…)` lines in the port are unchanged.
The second build succeeded. The first generation's `Floor.lean` and six
files whose header wording changed with the fix are in
`superseded/gen02/`.

## 3. `PBORank.lean` and the builds (Lean-checked)

`lean/Proofs/Dec12/PBORank.lean`, written by hand, namespace
`Proofs.Dec12.I1`, imports `Proofs.Dec12.I1.ParamBO` and
`Proofs.Dec12.I1.RawCaseFaithful`:

```lean
def pBO : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
   ([2,5,6,7],1),([0,1,2,5,7,8],3)]
theorem named_bo_literal : LogicUnity.Lanes.AstraA.Named.bo = pBO := by decide
theorem ranked_unfold (P : Pat) : Ranked P ↔ ∃ α, HasRankRaw P α := Iff.rfl
theorem pBO_has_rank : ∃ α, HasRankRaw pBO α :=
  named_bo_literal ▸ LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked
theorem copyable_of_kind {P : Pat} (v : Valid P)
    (k : kind P = .successor ∨ kind P = .limit) : copied P ≠ none
theorem del_only_transient {P : Pat} (v : Valid P) (c : Raw.case P = .del) : kind P = .M
theorem case_eq_kind {P : Pat} (v : Valid P)
    (k : kind P = .successor ∨ kind P = .limit) : Raw.case P = kind P
example : Pat = List (List ℕ × ℕ) := rfl
example : pBO.length = 7 := rfl
example : Raw.case pBO = .limit := by decide
```

`pBO`, `named_bo_literal`, `ranked_unfold` and `pBO_has_rank` are the
pin's four declarations; they differ from the pin in spacing, in one doc
comment and in writing `Ranked` with its namespace opened. The three
lemmas are closed by `exact` of the ported ones.

```
$ lake build Proofs.Dec12.PBORank          # in logic-lineages/lean; log build_PBORank.txt.2
info: Proofs/Dec12/PBORank.lean:63:0: 'Proofs.Dec12.I1.pBO_has_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/PBORank.lean:64:0: 'Proofs.Dec12.I1.named_bo_literal' does not depend on any axioms
info: Proofs/Dec12/PBORank.lean:65:0: 'Proofs.Dec12.I1.copyable_of_kind' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/PBORank.lean:66:0: 'Proofs.Dec12.I1.del_only_transient' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Proofs/Dec12/PBORank.lean:67:0: 'Proofs.Dec12.I1.case_eq_kind' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3088 jobs).

$ lake build Proofs.Dec12.I1Reductions     # log build_I1Reductions.txt
... seven lines, each [propext, Classical.choice, Quot.sound]
Build completed successfully (3032 jobs).
```

All 113 ported files are in the import closure of
`Proofs.Dec12.PBORank` (checked by following the import lines), so the
one target compiles the whole directory. `I1Reductions` reaches 57 of
them. Its job count was 3,025 in L5; it is 3,032 because the six
extended files import seven more ported modules. The build logs contain
no `sorry` and no error; the 31 warnings are linter notes in proofs
copied verbatim (unused simp argument, unused variable, `<;>` for `;`,
`simpa` for `simp`, a `change` that does nothing).

Unity was not built. `lake build` was run for the two named modules
only.

## 4. Text comparison (script, not a Lean check)

`verify_bo.py` (L5's `verify_port.py` extended):

```
113 ported files, 12060 non-blank body lines compared with the Unity sources: all identical (open lines: sub-lists); source SHA-256 as in every header
    10 `open` lines differ from the source (shortened or dropped)
    44 files generated by lanes/claudep/L5-i1subset/port_subset.py
    69 files generated by lanes/claudep/L6-boport/port_bo.py
IDENTICAL ParamBO.bo_ranked (11 lines)
IDENTICAL RawCaseFaithful.copyable_of_kind (33 lines)
IDENTICAL RawCaseFaithful.del_only_transient (9 lines)
IDENTICAL RawCaseFaithful.case_eq_kind (6 lines)
IDENTICAL (the seven reductions, as in L5)
```

For each file it reads the kept line numbers from the header, takes
those lines from the Unity source as it is on disk now and compares them
with the port's body. It also checks that each source still has the
SHA-256 its header records, that no file contains `sorry`,
`native_decide`, `admit`, `implemented_by`, `extern`, or an `axiom` or
`unsafe` declaration, and that every import is Mathlib or a file of the
port. All pass. Identity of text is not identity of meaning; the Lean
check of meaning is that `PBORank.lean` and `I1Reductions.lean` compile
against the port with the statements written out.

## Pin

- `ParamBO.lean`: last changed in Unity commit `4e93e80d103d`, SHA-256
  `5652db5a34433c37c2653196be2990e0ad5e634cb4635d9d7ea23b5a9fd75f29`.
  `BoRankedPin.lean` is from the same commit.
- `RawCaseFaithful.lean`: commit `be121a11a87c`, SHA-256
  `339b6dab1a8c64707befda6ed0b1474948078891c47a917288eb9886d3ea9070`.
- Unity HEAD moved while I worked, because other sessions were
  committing: `5bec1869b9c3` before the cone run, `f0a82c2e4390` at the
  first generation, `007a6630a74c` at the second, `3fca6c7e241d` at the
  end. Each header records the last commit that changed its source and
  the source's SHA-256, which do not depend on HEAD. The final
  `verify_bo.py` run, made at the last HEAD, found all 113 sources
  unchanged.
- `git status` under `lean/LogicUnity` showed untracked files only
  (`Orbit*`, `Wide*`, `Tape*` and others in `AstraA7`, `AstraA8`,
  `AstraA9`); none is a source of the port, and no tracked file was
  modified. All 113 sources are in a Unity commit.
- The generator compares each kept declaration's position in the
  `.ilean` file with the source text; no disagreement, and no reference
  left unresolved.

## Not checked, and limits

- **The proof was not read**, and the definitions (`HasRankRaw`, `E`,
  `M`, `case`, `Valid`) were not reviewed independently. That the seven
  rows are Qi's p_BO and that `RawBLP` follows his definitions rests on
  Unity's transcription and A-R800. What is checked here is that
  `Named.bo` equals the seven literal rows, by `decide`.
- **Only the five declarations of `PBORank.lean` and the seven of
  `I1Reductions.lean` have printed axioms.** The other kept declarations
  compile, and those axiom lists cover everything the twelve use.
- **`floor_ranked : Ranked Floor.F`**, the other theorem of
  `ParamBO.lean`, is outside the cone and is not ported.
- **The port is a subset.** It proves nothing about omitted declarations
  and is not evidence that Unity as a whole builds.
- **Imports are wider than needed**, as in L5: each file imports the
  ported modules in its source's Unity import closure. That is why
  `PBORank` compiles all 113 files although the cone of the four roots
  is 100.
- **The "100 modules" has two readings** and I give both: 100 modules own
  a cone constant, and the port of the four roots alone is also 100
  files, but they are not the same 100 (two dropped, two added, section
  1).
- **Left in place, not deleted:** `port_log_BO4_ALL7_dryrun.txt`,
  `.txt.2`, `.txt.3` and `port_log_BO4_ALL7.txt` are logs of earlier
  runs; `.txt.3` is from a run in which a bug of mine treated this
  script's own output as unchangeable (every file reported "frozen"),
  fixed before the final run. `build_PBORank.txt` is the failed first
  build. In the `BO4` dry-run log the words frozen, extended and new
  compare with the files on disk and mean nothing.
- Three shell commands were refused by the allow-list (a compound
  command and two long inline Python scripts). I used single commands
  and the file tools instead.

## Proposed row for I-1 (not written to the status files)

`notes/original-problem-status.md` and its JSON were not edited.
Proposed replacement for the I-1 row:

```markdown
| [I-1](original-problem-status-2026-11-22.md#i-1) | Develop patterns of embeddings as an ultrafinestructure for large cardinals, including effective notation systems reflecting the large-cardinal hierarchy. | Open or partial | The original notation-system programme remains unresolved; a finite-arity reconstruction component is adopted. For Qi's basic Laver patterns, the literal pattern p_BO has a rank with no large-cardinal hypothesis (Lean, built here; the ordinal is not identified), and rank existence for all valid patterns is reduced to closure under one transient row (Lean, built here). Rank existence in general, for the two-pair tape and for p_init remains open. [Record 1](original-problems-2026-12-12/I1-PBO-RANK-UNITY.md) [Record 2](original-problems-2026-12-12/I1-GENERAL-REDUCTIONS-UNITY.md) |
```

The status stays "Open or partial". One sentence of
`I1-GENERAL-REDUCTIONS-UNITY.md` is now out of date and is the parent's
to change: "**General I-1 stays open.** No rank is proved for Qi's
p_BO, …", and the bullet "A rank for p_BO" under "What is not proved".
Its counts (50 modules, 414 declarations) describe the seven's own cone
and are still right for that; the directory now holds 113 files.
`notes/original-problems-2026-12-12/HANDOFF.md` says I-1 "has no Lean
target", which is also out of date.

## Files

In `logic-lineages` (not committed):

- `lean/Proofs/Dec12/I1/`: 63 new files, 6 modified (`Prefix`, `RawBLP`,
  `RawLiteralReach`, `RawRank3`, `RawTransfer`, `RawValidCallOrder`), 44
  untouched.
- `lean/Proofs/Dec12/PBORank.lean`: new, by hand.
- `notes/original-problems-2026-12-12/I1-PBO-RANK-UNITY.md`: new.

In this directory:

- `ConeBO.lean`, `cone_bo_output.txt`: the traversal and its output.
- `port_bo.py`: the generator. `verify_bo.py`: the text comparison.
  `run_capture.py`: runs a command and saves its output (the allow-list
  has no redirection).
- `port_log_BO4_ALL7.txt.2`: log of the final generation.
  `port_log_BO4_dryrun.txt`, `port_log_ALL7_dryrun.txt`: the two size
  checks.
- `build_PBORank.txt.2`, `build_I1Reductions.txt`: the successful
  builds.
- `superseded/gen01/`: the six L5 files that were extended.
  `superseded/gen02/`: seven files of this session's first generation.

## Single next step

The parent session reviews and commits `lean/Proofs/Dec12/I1/`,
`PBORank.lean` and the note, applies the I-1 row, and corrects the two
out-of-date sentences in `I1-GENERAL-REDUCTIONS-UNITY.md`.

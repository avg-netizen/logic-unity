# L2-cones report (2026-12-12)

**Result: both groups are small, ported and built.** Each group's cone is
7 Unity modules beyond the three already in `lean/Proofs/Dec12/IV6/`
(limit: 45). Three of the seven are shared, so 11 new modules were written
in total. `lake build Proofs.Dec12.IV6Core` and
`lake build Proofs.Dec12.II6Segment` both succeed, and every restated
theorem reports only `propext`, `Classical.choice`, `Quot.sound`.

| Group | New Unity modules beyond `IV6/` (Lean-checked) | Where |
| --- | --- | --- |
| A, one-row core (5 theorems) | **7** | `IV6Core/` |
| B, II-6 (4 theorems) | **7** = 3 shared with A + 4 | 3 in `IV6Core/`, 4 in `II6/` |
| B without `first_source_iff_finite_levels` | 2 (`LevelCore`, `HigherSourceTransfer`) | `IV6Core/` |
| A and B together | 11 | |

## Three things that differ from the brief

1. **Three of the four `II6/` files are declaration subsets, not full
   copies.** `OrdinarySpectrum`, `LimitExtension` and `FiniteLevelExtension`
   each contain declarations outside the cone that need large parts of
   Unity. Copying those three files whole would need about 183 Unity
   modules (source-level estimate, not Lean-checked), well over the limit.
   The cone itself is small, so I kept the cone's declarations verbatim and
   left the others out. `diff` against the Unity source shows only the
   import lines, the header and whole-declaration deletions; no kept line
   is edited. Each header says "DECLARATION SUBSET" and lists the kept
   source line ranges and the omitted declarations. If only whole-file
   copies are acceptable, then `first_source_iff_finite_levels` is the one
   theorem that cannot be ported under the limit, and `II6/` plus the last
   theorem of `II6Segment.lean` should be dropped; the other eight
   theorems need only full copies.
2. **The modules shared by both groups live in `IV6Core/` only.**
   `LevelCore`, `HigherSourceTransfer` and `FirstAdditivePair` are needed
   by both groups. Two copies would declare the same names twice, so
   `II6/` imports them from `IV6Core/`. Three of the four group B theorems
   are therefore proved in `IV6Core/LevelCore.lean`.
3. **`II6Segment.lean` has one statement the brief did not list:**
   `ii6_signed_core_below_intersection_omega`, the first theorem with
   `firstIncomingLimit` rewritten to `enumOrd (allEpsLevels ...) ω`, so
   that it mentions no ported definition.

Two import lines were added that are neither a renamed Unity import nor a
Lineages module the file names: `Mathlib.Tactic.IntervalCases` in
`IV6Core/FirstAdditivePair.lean` (the tactic reached the Unity source
through a dropped import) and `Proofs.Dec8.IV6HigherBandCaps` in
`II6/LimitExtension.lean` (the kept `open ... Proofs.Dec8` line needs some
Dec8 module). These were the only two build failures; both were fixed by
that one line.

## Method

As in L-iv6port: no Unity build and no Unity import.

1. Source-level estimate with `nscone2.py` (a copy of
   `../L-iv6port/nscone.py` taking tops and roots from the command line;
   **not Lean-checked**).
2. Port, build in Lineages.
3. Exact constant traversal on the ported copy with `ConeL2.lean`
   (`lake env lean` from `logic-lineages/lean`; **Lean-checked**).

The first estimate said 14 new modules per group. Seven of those were
false: `nscone.py` follows a dot-name on a local term when no Lineages
declaration has that last component, and the structure field `cp.down`
(`CoreCopy.down`, in `LevelCore`) matched `Tag.down` and `Small.down` in
`Lanes/AstraA3`, which pulled in `AstraA`, `AstraA2`, `AstraA3` and
`TrackA` modules. With `--generic=none` the estimate is 7 and 7, which is
what Lean then confirmed. No `Lanes` or `TrackA` module is in either cone.

Import closures in Unity, for scale (source-level): 273 modules for group
A's two files, 310 for group B's.

## The cones (Lean-checked, on the ported copies)

Counts are constants owned by the module and reachable from the group's
roots (the Unity-named theorems and their restatements).

Group A, 10,091 constants reachable, 86 with `LogicUnity` names:

| Unity module | used constants | source lines | status |
| --- | --- | --- | --- |
| `CrossRepo.CrossingPlacement` | 7 | 237 | already in `IV6/` |
| `CrossRepo.CapCeiling` | 5 | 195 | already in `IV6/` |
| `CrossRepo.CapClosure` | 4 | 172 | already in `IV6/` |
| `CrossRepo.HigherSourceTransfer` | 4 | 81 | new, full copy |
| `CrossRepo.LevelCore` | 34 | 416 | new, full copy |
| `CrossRepo.FirstAdditivePair` | 4 | 166 | new, full copy |
| `CrossRepo.GlobalCaps` | 2 | 42 | new, full copy |
| `CrossRepo.GlobalImage` | 6 | 156 | new, full copy |
| `CrossRepo.GlobalMove` | 12 | 265 | new, full copy |
| `CrossRepo.OneRowCore` | 8 | 90 | new, full copy |

**Count: 7 new** (1,216 source lines). The rest of the cone is 55 Lineages
modules plus Mathlib.

Group B, 10,344 constants reachable, 116 with `LogicUnity` names:

| Unity module | used constants | source lines | status |
| --- | --- | --- | --- |
| `CrossRepo.CrossingPlacement` | 7 | 237 | already in `IV6/` |
| `CrossRepo.CapCeiling` | 5 | 195 | already in `IV6/` |
| `CrossRepo.CapClosure` | 4 | 172 | already in `IV6/` |
| `CrossRepo.HigherSourceTransfer` | 4 | 81 | in `IV6Core/` (shared) |
| `CrossRepo.LevelCore` | 39 | 416 | in `IV6Core/` (shared) |
| `CrossRepo.FirstAdditivePair` | 10 | 166 | in `IV6Core/` (shared) |
| `CrossRepo.FirstTarget` | 22 | 127 | new, full copy |
| `CrossRepo.OrdinarySpectrum` | 14 | 203 | new, subset (174 of 202 lines) |
| `CrossRepo.LimitExtension` | 3 | 206 | new, subset (one definition) |
| `CrossRepo.FiniteLevelExtension` | 8 | 152 | new, subset (first 71 lines) |

**Count: 7 new beyond `IV6/`, 4 beyond `IV6/` and `IV6Core/`.** The rest is
57 Lineages modules plus Mathlib. `LimitExtension` is in the cone only
because the definition `UniformExtensionTest` occurs in the statement of
`extension_iSup_iff`, whose first conjunct the target uses.

The three theorems `signed_core_below_firstIncomingLimit`,
`firstIncomingLimit_eq_enumOrd`, `ii6_intersection_omega_lt_coreType`
alone: 2 new modules (`LevelCore`, `HigherSourceTransfer`), 59
Unity-named constants.

The traversal's full output is not saved as a file (output redirection is
not on the allow-list); rerun `ConeL2.lean` to reproduce it. It printed no
error.

## What was written

In `logic-lineages/lean/Proofs/Dec12/`:

- `IV6Core/HigherSourceTransfer.lean`, `LevelCore.lean`,
  `FirstAdditivePair.lean`, `GlobalCaps.lean`, `GlobalImage.lean`,
  `GlobalMove.lean`, `OneRowCore.lean`: full copies, import lines changed,
  provenance header added. `HigherSourceTransfer` imports no Unity module,
  so its import lines are unchanged.
- `II6/FirstTarget.lean`: full copy.
- `II6/OrdinarySpectrum.lean`: omits `first_pair_witness_cut`,
  `first_pair_witness_support`, `limit_witness_iff_first_source` (they
  need Unity `CompressAtLimit`, `BoundedImage`).
- `II6/LimitExtension.lean`: keeps the definition `UniformExtensionTest`
  and the file preamble only.
- `II6/FiniteLevelExtension.lean`: omits
  `first_source_gt_iff_failed_step`, `prefix_gap_at_positive_level`,
  `first_pair_of_uniform_step` (they need Unity `ZetaExtension`).
- `IV6Core.lean`, `II6Segment.lean`: the restatements, in `Proofs.N61`.

Namespace of the ported files is unchanged (`LogicUnity.CrossRepo`).
Besides the renamed Unity imports, each file imports the Lineages modules
it names directly, because the dropped Unity imports no longer supply them
transitively.

Unity imports dropped: `IntersectionScale` (from `LevelCore`; replaced by
`HigherSourceTransfer`, the only part of it used), `CompressAtLimit`,
`BoundedImage`, `AtomSubstitution`, `MatrixMove`, `RaiseAnchor`,
`IV6LocalSelectedBrackets`, `ZetaExtension`.

Provenance in each header: Unity commit
`5ed3adab2496fb52dd842336ff178e0f3b35ff1c` (HEAD when the copies were
made). `git diff 37eb2281587e HEAD` on the 11 source files is empty, so
they are identical at the notes' pin; the working tree is clean for
`lean/LogicUnity/CrossRepo`. Source SHA-256:

- `HigherSourceTransfer.lean` `662377ccd68bedce4f203c1f5b15696d3ef7661825c79f2b13a05300e2b8ea6a`
- `LevelCore.lean` `2fa56ef93577c641f197e09435ee381f253a9dbf8a41f29aebda78636a115f27`
- `FirstAdditivePair.lean` `d5bf56eabf5e5b5f3b60ba2ecb790572d8b69d4d26266b7578e07477fc119909`
- `GlobalCaps.lean` `5c172b69a180bf3bbf83ee47ecf0e725f3f271c93808985781ce9e45a324205c`
- `GlobalImage.lean` `a2d0a84c772067e1f4c214b75eb7d6b2b582c1e2851437f3b76609ce199a7f06`
- `GlobalMove.lean` `2e5618ae7f6367bc81c593097f566898e4100b639c4501eb1832b90b4348c7d9`
- `OneRowCore.lean` `f2070fd1c54d139174770536531ef44a32ceeaf0b7388ac12cc42119672c468b`
- `FirstTarget.lean` `76794fda03de7b2850de92e12a30b47cc6fb887e61aefd7b21e300f0a9ca6e1a`
- `OrdinarySpectrum.lean` `65d01b47e635931de4a8a258f5ce4de3b89b151e06af868ca020ca0678a4291e`
- `LimitExtension.lean` `ad653303466b06a5ac79ff9a513cd0ac8dc50c4db79f27a2e73e7526f65fc512`
- `FiniteLevelExtension.lean` `01f048ebb2769bfea174b3f765983b75f75de2ebe163ebb0402bcc6d14f412f0`

## Exact statements

`Proofs/Dec12/IV6Core.lean`, namespace `Proofs.N61`:

```lean
theorem one_row_core {R : Rows} (hR : presents (· ≤ 1) true R) :
    sourceCore 1 true R = Set.Iio epsilonIntersectionMin
theorem one_row_core_type : canonicalCoreType 1 true = epsilonIntersectionMin
theorem iv6_iff_one_row_core_type (x : Ordinal.{0}) :
    iv6 x ↔ x = canonicalCoreType 1 true
theorem one_row_core_strict_subset : canonicalCore 1 true ⊂ canonicalCore 2 true
theorem iv6_iff_least_unbounded (a : Ordinal.{0}) :
    iv6 a ↔ IsLeast (unboundedRowOne (canon (· ≤ 1) true)) a
```

`Proofs/Dec12/II6Segment.lean`, namespace `Proofs.N61`, with
`open LogicUnity.CrossRepo (firstIncomingLimit GlobalExtensionTest)`:

```lean
theorem signed_core_below_firstIncomingLimit {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) true R) (hn : 2 ≤ n) :
    Set.Iio firstIncomingLimit ⊆ sourceCore n true R
theorem firstIncomingLimit_eq_enumOrd :
    firstIncomingLimit = enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω
theorem ii6_signed_core_below_intersection_omega {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) true R) (hn : 2 ≤ n) :
    Set.Iio (enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω) ⊆ sourceCore n true R
theorem ii6_intersection_omega_lt_coreType :
    enumOrd (allEpsLevels (canon (· ≤ 1) true)) ω < canonicalCoreType 2 true
theorem first_source_iff_finite_levels {R : Rows} {a b : Ordinal.{0}}
    (hR : presents (· ≤ 2) true R) (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ ∀ k, GlobalExtensionTest firstIncomingLimit
      (nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit k)
```

Each is the Unity theorem applied, except
`ii6_signed_core_below_intersection_omega` (the first rewritten by the
second). `firstIncomingLimit`, `incomingLimits` (`IV6Core/LevelCore.lean`)
and `GlobalExtensionTest` (`II6/OrdinarySpectrum.lean`) are ported
definitions under their `LogicUnity.CrossRepo` names. `FirstStrictPair` is
already a Lineages definition (`Proofs/N61/PureThirdSourceInterval.lean`).

## Build status and axioms

`cd lean && lake build Proofs.Dec12.IV6Core`: **Build completed
successfully (1358 jobs)**.
`cd lean && lake build Proofs.Dec12.II6Segment`: **Build completed
successfully (1358 jobs)**.

No `sorry`, `native_decide`, `axiom` or `admit` in any new file (grep).

```
'Proofs.N61.one_row_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.one_row_core_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.iv6_iff_one_row_core_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.one_row_core_strict_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.iv6_iff_least_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.signed_core_below_firstIncomingLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.firstIncomingLimit_eq_enumOrd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.ii6_signed_core_below_intersection_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.ii6_intersection_omega_lt_coreType' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.first_source_iff_finite_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The job count rose from 1,346 (L-iv6port) to 1,358, so existing Lineages
modules outside the earlier build were pulled in (the log shows output
from `Proofs.N61.PureThirdSourceInterval`, `CarlsonAdditiveCoreBridge`,
`OrderTwoSourceBridge`, `WilkenII3Bridge`). I did not record which of
them were compiled fresh and which were replayed from existing oleans.
Nothing in them was changed.

## What failed and why

- First build of `IV6Core/FirstAdditivePair.lean`: `interval_cases` was an
  unknown tactic. Fixed by importing `Mathlib.Tactic.IntervalCases`.
- First build of `II6/LimitExtension.lean`: `unknown namespace
  Proofs.Dec8`. Fixed by importing a Dec8 module.
- The first source-level estimate over-counted (14 instead of 7), as
  described under Method.
- Not checked: whether Lineages' root file imports `Proofs.Dec12`, and
  the Unity-side traversal (still impossible without Unity oleans).

## What should change in notes and status files (not done)

- `notes/original-problems-2026-12-12/IV6-LEVEL-CLOSURE-UNITY.md`:
  - Grade becomes "Lean, in this repository" for the whole note. The four
    one-row core statements are in `lean/Proofs/Dec12/IV6Core.lean`.
  - Replace the closing paragraph ("have not had their dependency cone
    measured") with: the cone is 7 further Unity modules (1,216 lines),
    ported to `lean/Proofs/Dec12/IV6Core/` as full copies.
  - The "Pin (one-row core statements)" section becomes provenance for the
    port: sources identical at `37eb2281587e` and at the copy commit
    `5ed3adab2496`.
  - "IV-6 keeps its status" still holds. `epsilonIntersectionMin` is not
    identified with a named ordinal.
  - Still an author-side Lean result, not independently reviewed.
- `notes/original-problems-2026-12-12/II6-INITIAL-SEGMENT-UNITY.md`:
  - Grade becomes "Lean, in this repository, partial". Pointer:
    `lean/Proofs/Dec12/II6Segment.lean`; `one_row_core_strict_subset` is
    in `IV6Core.lean`.
  - "not ported (import closure 310 modules, about 54,000 lines)" becomes:
    the constant cone is 7 Unity modules beyond the level-closure port;
    three of them are ported as declaration subsets because the rest of
    those files needs far more of Unity.
  - "`FirstStrictPair` and `GlobalExtensionTest` are logic-unity
    definitions" is half wrong: `FirstStrictPair` is defined in Lineages
    (`Proofs/N61/PureThirdSourceInterval.lean`). `GlobalExtensionTest`,
    `firstIncomingLimit` and `incomingLimits` are now defined here by the
    port, under `LogicUnity.CrossRepo` names.
  - "II-6 stays open globally" still holds, and so does "whether λ itself
    belongs to the core is open". The finite-level tests are not decided.
- Any index or README listing `lean/Proofs/Dec12/` should gain `IV6Core/`,
  `II6/`, `IV6Core.lean`, `II6Segment.lean`.
- Unity's record of transfers should note that these 11 modules now have
  Lineages copies declaring the same `LogicUnity.CrossRepo.*` names. The
  clash hazard from the L-iv6port report now covers 14 modules: any Unity
  module that imports a `Proofs.Dec12.IV6*` or `Proofs.Dec12.II6*` module
  together with Unity's own copy will fail on duplicate declarations. For
  the three subset files Unity's originals contain more than the copies,
  so they cannot be turned into plain re-exports.

## Files left in this directory

`nscone2.py` (estimate; use `--generic=none`), `port.py` (wrote the 11
copies; refuses to overwrite, and already includes the two import fixes),
`ConeL2.lean` (the measurement that ran), this report.

## Single next step

Decide whether the three declaration-subset files in `II6/` are an
acceptable form of port; if yes, update the two notes as listed, and if
no, drop `II6/` and the last theorem of `II6Segment.lean` and record
`first_source_iff_finite_levels` as "Lean, external".

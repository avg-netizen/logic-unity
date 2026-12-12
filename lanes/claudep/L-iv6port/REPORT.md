# L-iv6port report (2026-12-12)

**Result: ported and built.** The true dependency cone of the two IV-6
closure theorems is **3 Unity modules**, not 273. They are copied into
Lineages, `lake build Proofs.Dec12.IV6Closure` succeeds, and the
restated theorems report only `propext`, `Classical.choice`,
`Quot.sound`.

## One thing that did not go as the brief assumed

The brief says the Unity modules are already built. They are not:
`LogicUnity/CrossRepo/CapClosure.olean` does not exist, and 99 of the
265 Unity modules in its import closure have no olean (list: every
module from `HigherBracketClosure` up through `UniqueCrossing`,
`CrossingPlacement`, `CapCeiling`, `CapClosure`). `lake env lean
Cone.lean` in `logic-unity/lean` therefore fails at the import line.
I did not build them, because the brief forbids rebuilding and other
agents are building there.

So step 1 was done in a different order:

1. A source-level estimate (`nscone.py`, namespace-aware identifier
   resolution; **not Lean-checked**) gave a cone of 3 Unity modules.
2. Those 3 were ported and built in Lineages.
3. The exact constant traversal the brief asked for was then run on
   the ported copy (`ConeLineages.lean`, `lake env lean` from
   `logic-lineages/lean`; **Lean-checked**). The ported files have the
   same declarations and namespaces as the Unity sources, so the
   constant names are the same.

`Cone.lean` (the version meant for Unity) is left in this directory
and has never run. My import-closure count is 265 Unity modules, not
the brief's 273; I did not chase the difference.

## The cone (Lean-checked, on the ported copy)

9,320 constants are reachable from the roots. 16 of them have
`LogicUnity.*` names and all 16 are owned by these 3 modules:

| Unity module | used constants | lines |
| --- | --- | --- |
| `LogicUnity.CrossRepo.CapClosure` | 4 | 172 |
| `LogicUnity.CrossRepo.CapCeiling` | 5 | 195 |
| `LogicUnity.CrossRepo.CrossingPlacement` | 7 | 237 |

**Count: 3.** No Unity module was added back for the build.

The rest of the cone is 50 Lineages modules that were already here
(`OriginalProblems.Patterns`, 19 under `Proofs.Dec8`/`Proofs.Dec9`,
`Proofs.N27.Presents`, 29 under `Proofs.N61`) plus Mathlib. Full
output is in the section "Raw cone output" below.

The single dropped import is `LogicUnity.CrossRepo.UniqueCrossing` in
`CrossingPlacement.lean`. It is what pulled in the other 262 modules.

## What was written

In `logic-lineages/lean/Proofs/Dec12/`:

- `IV6/CrossingPlacement.lean`, `IV6/CapCeiling.lean`,
  `IV6/CapClosure.lean`: copies of the Unity files. `diff` against the
  sources shows only the import lines and the added provenance header.
  Namespace is unchanged (`LogicUnity.CrossRepo`).
- `IV6Closure.lean`: the restatements, in `Proofs.N61`.

Provenance (in each header): Unity commit
`bb27316502b664986a0c4c954195be6e4085d0be` (HEAD; the three files are
unmodified in the working tree, last touched by `46ab1a2e`, and
identical at the note's pin `37eb2281587e`). Source SHA-256:

- `CrossingPlacement.lean` `a79494577bf9b15035540dd888b0059bc91950c12b09e7be869e10a2cb014451`
- `CapCeiling.lean` `f63537255c77f62c9b0cf5fd4633899ceb1f9ff085b7495ea6180c7d2b889d78`
- `CapClosure.lean` `ef9ff373fead2459341ae46c8e3edc67874c340f651c277ea473247ddf766b91`

## Exact statements (`Proofs/Dec12/IV6Closure.lean`, namespace `Proofs.N61`)

```lean
theorem iv6_level_limit_closed {R : Rows} (hR : presents (· ≤ 1) true R) (n : ℕ) :
    LimitClosedOrd (level R n)
theorem iv6_all_levels_limit_closed {R : Rows} (hR : presents (· ≤ 1) true R) :
    LimitClosedOrd (allEpsLevels R)
theorem iv6_all_levels_reach_next {R : Rows} (hR : presents (· ≤ 1) true R)
    {a : Ord} (ha : a∈allEpsLevels R) :
    ∃ b, IsLeast (allEpsLevels R ∩ Set.Ioi a) b ∧ R 1 a b
theorem iv6_all_levels_subset_unbounded {R : Rows} (hR : presents (· ≤ 1) true R) :
    allEpsLevels R⊆unboundedRowOne R
theorem iv6_all_levels_eq_unbounded {R : Rows} (hR : presents (· ≤ 1) true R) :
    allEpsLevels R=unboundedRowOne R
```

The first is the Unity theorem. The other four are this repository's
`all_levels_limit_closed`, `all_levels_reach_next`,
`all_levels_subset_unbounded_of_closed` and
`all_levels_eq_unbounded_of_closed` with `hClosed` discharged by it.

## Build status and axioms

`cd lean && lake build Proofs.Dec12.IV6Closure`: **Build completed
successfully (1346 jobs)**. No `error` and no `sorry` anywhere in the
log; no `sorry`, `native_decide` or `axiom` in the four new files.

```
'Proofs.N61.iv6_level_limit_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.iv6_all_levels_reach_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proofs.N61.iv6_all_levels_eq_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The ported files' own `#print axioms` lines
(`simultaneous_below`, `simultaneous_exact_of_minimal`, etc.) report
the same three.

The build also compiled existing Lineages dependencies that had no
olean yet: the log shows 25 "Built" lines, 4 of them the new files and
21 existing modules (`Proofs.Dec8.IV6MovingSquareTrace` through
`Proofs.Dec8.IV6FreezeBandProfile`, and `Proofs.Dec9.IV6EpsilonGrowthPlan`,
`IV6HereditaryFiniteTraces`, `IV6HereditaryMarkerTransport`). Lake may
have built more without printing them. Nothing in those modules was
changed.

## What failed and why

- The Unity-side cone run: blocked by the missing oleans (above).
- Nothing in the port failed. It built on the first attempt.

## What should change in notes and status files (not done)

- `notes/original-problems-2026-12-12/IV6-LEVEL-CLOSURE-UNITY.md`:
  - Grade becomes "Lean, in this repository" for
    `iv6_level_limit_closed` and `iv6_all_levels_eq_unbounded`, with
    the pointer `lean/Proofs/Dec12/IV6Closure.lean`.
  - The sentence "their import closure is 273 modules and about 50,000
    lines" should become: the constant cone is 3 Unity modules (604
    lines); the rest was import noise through `UniqueCrossing`.
  - The last paragraph ("the closure must be ported; that is a
    decision for the owner because of its size") is obsolete.
  - `one_row_core`, `one_row_core_type`, `iv6_iff_one_row_core_type`
    and `iv6_iff_least_unbounded` (Unity `OneRowCore.lean`,
    `FirstAdditivePair.lean`) are **not** ported and stay "Lean,
    external". Their cones were not measured.
  - "IV-6 keeps its status" still holds. Nothing here identifies the
    least member with a named ordinal.
  - As in the III-25 note: author-side Lean result, not independently
    reviewed.
- Any index or README that lists `lean/Proofs/Dec12/` contents should
  gain the `IV6/` directory and `IV6Closure.lean`.
- The Unity record of applied Lineages transfers (A-R763 to A-R767
  area) should note that IV-6 level closure is now proved in Lineages,
  so Unity's `CapClosure` duplicates constants named
  `LogicUnity.CrossRepo.*` that Lineages now also defines. **Unity
  depends on Lineages, so if any Unity module ever imports
  `Proofs.Dec12.IV6.*` (or the Lineages root file imports it) together
  with Unity's own `CapClosure`/`CapCeiling`/`CrossingPlacement`, the
  declarations will clash.** The same hazard already exists for the
  `Seed` port. I did not check whether `Proofs.lean` imports
  `Proofs.Dec12`; it was outside the brief.

## Files left in this directory

`Cone.lean` (never ran), `ConeLineages.lean` (the measurement that
ran), `textcone.py` (first estimate, too coarse: 190 modules, wrong),
`textcone.json`, `nscone.py` (second estimate: 3 modules, agrees with
Lean), `lincheck.py`. `cone_output.txt` was never created.

## Single next step

Decide how to avoid the duplicate-declaration clash between Unity's
three modules and their Lineages copies (simplest: make Unity's
`CapClosure`, `CapCeiling`, `CrossingPlacement` thin re-exports that
import `Proofs.Dec12.IV6.*`), then update the IV-6 note as listed.

## Raw cone output

```
CONSTANTS 9320
PORTED_MODULES_OWNING_A_USED_CONSTANT 4
U Proofs.Dec12.IV6.CapCeiling 5
U Proofs.Dec12.IV6.CapClosure 4
U Proofs.Dec12.IV6.CrossingPlacement 7
U Proofs.Dec12.IV6Closure 2
LINEAGES_MODULES_OWNING_A_USED_CONSTANT 50
P OriginalProblems.Patterns 27
P Proofs.Dec8.IV6BandTermCaps 3
P Proofs.Dec8.IV6BandTerms 7
P Proofs.Dec8.IV6BandTransport 10
P Proofs.Dec8.IV6EpsilonSupport 26
P Proofs.Dec8.IV6EpsilonTermArithmetic 30
P Proofs.Dec8.IV6EpsilonTermOrder 71
P Proofs.Dec8.IV6FiniteEpsilonMoves 22
P Proofs.Dec8.IV6GrowthMarkers 8
P Proofs.Dec8.IV6HigherBandCaps 17
P Proofs.Dec8.IV6LocalClosureObstruction 2
P Proofs.Dec8.IV6PolynomialMultiplier 1
P Proofs.Dec8.IV6PolynomialTermMoves 1
P Proofs.Dec8.IV6RelativeTraces 1
P Proofs.Dec8.IV6ScaleShortening 1
P Proofs.Dec8.IV6ShortTerminal 7
P Proofs.Dec8.IV6UnboundedClosure 3
P Proofs.Dec9.IV6EpsilonGrowthPlan 18
P Proofs.Dec9.IV6HereditaryFiniteTraces 15
P Proofs.Dec9.IV6HereditaryMarkerTransport 7
P Proofs.N27.Presents 3
P Proofs.N61.AdditiveAnchors 7
P Proofs.N61.AdditiveDivision 11
P Proofs.N61.AdditiveInitial 2
P Proofs.N61.AdditiveScalePlan 50
P Proofs.N61.AdditiveShort 20
P Proofs.N61.AdditiveSuccessor 19
P Proofs.N61.EpsilonAnchors 1
P Proofs.N61.EpsilonBoundary 2
P Proofs.N61.EpsilonCertificates 49
P Proofs.N61.EpsilonTriple 1
P Proofs.N61.ExpandedAdditive 3
P Proofs.N61.FiniteReflection 34
P Proofs.N61.FiniteSourceBridge 8
P Proofs.N61.HigherIncoming 1
P Proofs.N61.IV6CertifiedRank 9
P Proofs.N61.IV6Levels 17
P Proofs.N61.IV6LimitClosure 17
P Proofs.N61.IV6PathEquivalence 11
P Proofs.N61.InitialConservativity 1
P Proofs.N61.PureInitial 1
P Proofs.N61.Reflection 14
P Proofs.N61.RespectContinuity 1
P Proofs.N61.ScaleCoefficients 18
P Proofs.N61.ScaleIndex 2
P Proofs.N61.ScaleWitness 13
P Proofs.N61.StrictRows 2
P Proofs.N61.Unbounded 20
P Proofs.N61.VeblenOmegaPower 3
P Proofs.N61.ZeroLanguage 5
UNITY_NAMED_CONSTANTS 16
C LogicUnity.CrossRepo.finite_epsilon_assignment_of_simultaneous_caps @ Proofs.Dec12.IV6.CapClosure
C LogicUnity.CrossRepo.iv6_all_levels_eq_unbounded @ Proofs.Dec12.IV6.CapClosure
C LogicUnity.CrossRepo.iv6_level_limit_closed @ Proofs.Dec12.IV6.CapClosure
C LogicUnity.CrossRepo.level_succ_closed_at_of_simultaneous_caps @ Proofs.Dec12.IV6.CapClosure
C LogicUnity.CrossRepo.lower_interval_of_marker_closed @ Proofs.Dec12.IV6.CrossingPlacement
C LogicUnity.CrossRepo.lower_interval_of_marker_closed._simp_1_1 @ Proofs.Dec12.IV6.CrossingPlacement
C LogicUnity.CrossRepo.lower_interval_of_marker_closed._simp_1_2 @ Proofs.Dec12.IV6.CrossingPlacement
C LogicUnity.CrossRepo.lower_one @ Proofs.Dec12.IV6.CapCeiling
C LogicUnity.CrossRepo.positive_minimal @ Proofs.Dec12.IV6.CapCeiling
C LogicUnity.CrossRepo.selected_exact_of_minimal @ Proofs.Dec12.IV6.CrossingPlacement
C LogicUnity.CrossRepo.simultaneous_below @ Proofs.Dec12.IV6.CapCeiling
C LogicUnity.CrossRepo.simultaneous_exact_of_minimal @ Proofs.Dec12.IV6.CrossingPlacement
C _private.Proofs.Dec12.IV6.CapCeiling.0.LogicUnity.CrossRepo.O @ Proofs.Dec12.IV6.CapCeiling
C _private.Proofs.Dec12.IV6.CapCeiling.0.LogicUnity.CrossRepo.minimal_prefix @ Proofs.Dec12.IV6.CapCeiling
C _private.Proofs.Dec12.IV6.CrossingPlacement.0.LogicUnity.CrossRepo.O @ Proofs.Dec12.IV6.CrossingPlacement
C _private.Proofs.Dec12.IV6.CrossingPlacement.0.LogicUnity.CrossRepo.moved_reach_nested @ Proofs.Dec12.IV6.CrossingPlacement
IMPORTED_Dec12_IV6_MODULES [Proofs.Dec12.IV6.CrossingPlacement, Proofs.Dec12.IV6.CapCeiling, Proofs.Dec12.IV6.CapClosure]
```

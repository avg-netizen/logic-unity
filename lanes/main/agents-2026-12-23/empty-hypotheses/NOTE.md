# Hypotheses of our theorems that nothing satisfies

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `empty-hypotheses`. One pass, by a script, over the theorems named on ROADMAP, ROADMAP-DETAILS, OPEN-TARGETS, EXPOSITION, MODULES, I1-FRONTIER and the outside texts (21 pages, 5,140 names of ours). The proofs were not looked at.

## 1. Result

Two more records have no instance [Lean, no hypotheses; `RoadEmptyHypotheses`; propext, Classical.choice, Quot.sound]:

| Record | Why it is contradictory | What says nothing as it stands |
|---|---|---|
| `RnCarlson2001Sec6Amalgamation.Sec5CoreInterface R G` (A-R1365), for all R and G: `sec5_empty` | field `has_max`: every covered set has a greatest element; the empty set is covered | `lemma_6_6`, `thm_6_7_exists`, `thm_6_7_unique`, `lemma_6_9_*`, `thm_6_10_*`, `cor_6_11_*` |
| `RnCarlsonPart2SecondRecurrence.Thm44Context` (A-R1369): `thm44_empty` | field `succ_eq_of_mem_not_add` has the closed interval `JBar` where the half-open `J` is meant; at the right end of J₀ it gives ν₁ = ν₁ + κ | `thm_4_4_*` (Carlson 2016, part II, Theorem 4.4) |

This is about our records. The published theorems (Carlson 2001, section 6; Carlson 2016, part II, 4.4) are not touched. Lemmas 6.1, 6.3 and 6.4 in the first module do not take the record and stay. Lemma 6.3 takes the other record there, `GenTheory R`; it is consistent when ≤₁ respects ≤, with equality as generation (`gen_nonempty` [Lean]). Whether Carlson's generation fills it is not proved.

Both are reached on I1-FRONTIER only by their A-R numbers ("parts conditional on stated interfaces").

What a repair needs (not done):
- `Sec5CoreInterface`: the fields for finite nonempty sets only. Other fields are also stated for arbitrary sets, for instance `pwLe_total`; they were not tested. The theorems then have to be proved again with that condition.
- `Thm44Context`: `J` in place of `JBar` in the one field. It is used three times; at the two places in case 2 membership in `J` is at hand, at the one in case 3 only membership in `JBar`, so a distinction of cases is needed there. Whether the record is consistent afterwards is not known.

## 2. The other hypotheses

By the script 129 unmet hypotheses stand on the pages. 108 are constructed or passed inside some proof; I went through them by name only and saw ordinary conditions on parameters, apart from those below. 21 occur nowhere as a conclusion.

**Undecided (suspicious, not settled):**

| Hypothesis | Theorems | State |
|---|---|---|
| `Wilken2021.MuCruxAll`, `MtsRejectAll`, `MtsLexMaxAll`, `CoreRest42` | `thm_3_36_full_of_*` | the first three are refuted by any `CruxConfig` (A-R1177); that one exists is on paper only. If it does, the reductions say nothing. I1-FRONTIER says so at A-R1177, not at A-R1140 and A-R1139 |
| `Gain2Collapse.GenForests`, with `CollapseExists` | `gain_two_le`, `gain_two_le_explicit` | `GenForests` fails for the least hulls by conjecture. No refutation for all systems was found: the record bounds the hulls from below only, so a larger hull may contain the forest value. I1-FRONTIER already says that this is not to be cited as a bound |
| `RoadIblpFacts.Facts D` | `rawD_ranked`, `below_D_ranked`, `rank_le_height`, … | statements of an outside Lean project in our words; the part (W) is proved only in a private changed copy. Tests on 60 runs did not fail (N:zfc-iblp-lean). OPEN-TARGETS says that these are hypotheses |

**Consistent, but only by a trivial instance:** `RnCarlsonWilken2012NormalForms.RelIsoStructure` (A-R1370) has the instance with empty core (`relIso_nonempty` [Lean]). Whether the real core of R₁⁺ fills it is not proved here.

**Harmless:**
- published or known to be open, and written so: `PatMat.Wqo₂` (Carlson 2016, Theorem 4.1), `EpsP`, `StartTab`, `SStart`, `Transfer2`, `TransferD`;
- of large-cardinal kind: `LaverFBridge.P1Realization`, `IsNormalMeasure`, `CompleteMeasure`;
- conditions on parameters or plain data: `Ways`, `Covered` (both follow from `Facts`), `DiophSys`, `CollapseSys`, `RSCov`, `Inv`, `Gen`, `NoSum`, `IsTowerMonoid`, `FragN`, `BaseChanges`, `ClassC`, `ClassK`, `Fk`, `Ideals`, `Small`, `Rank`. For `CollapseSys` the usual construction is not formalized; `BaseChanges` was judged by its form only.

**Content of a blocked row, only listed:** `CompareA`, `CompareC` (row 17; refuted for the given programs, OPEN-TARGETS says so), `LiftOrd` (row 19).

## 3. Limits

- The script counts a hypothesis as met when some theorem or definition gives it, itself from met hypotheses. "Used inside a proof" can come from a local assumption, so an empty record could hide among the 108.
- Conditions written out in a theorem without a name are not seen.
- A short name counts only if it is unique in the library or if the page names its module.
- Modules that the pages name only by an A-R number were not found by the script. Those with conditional parts on I1-FRONTIER (A-R1365, A-R1369, A-R1370) were done by hand; both empty records are from there. Other A-R numbers were not followed.
- About 94 records in the whole library, logic-lineages included, have no instance; those not on the pages were not judged. Examples: `PaperNuEnumeration`, `PaperNuWallTests`, `WilkenReachLaws`, `StepwiseWindowAtlas.SourceLaws`, `HostProfile`, `SmallBlocks`.

Scripts: `scratch/heads.lean`, `scratch/uses.lean` (read the compiled files), `scratch/want.py`, `scratch/hyp.py`. `texts.py` has the page texts, two header lines and two note lines.

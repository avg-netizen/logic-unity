# definitions-5: runs, numbers of names, the joint class, other bases, in plain statements

## 1. Weak, conditional or left out

- **`JointPrograms` says less than the library in one point.** For the product and the power of two tapes of the class the program halts exactly if the result is a rank of the class. The library also decides this from the terms [`mulZ_iff`, `powZ_iff`]; that is not stated as a program.
- **The functions in `JointCanon` and `JointPrograms` are not `canonZ`, `plusZ`, `mulZ`, `powZ`.** They find a tape by search from the normal term of the rank. The properties stated are the same as for the library functions; the tapes can be others.
- `JointRanks` speaks of the parts of an ordinal, not of normal terms. That the exponents are the same is proved [`terms_parts`]. "A rank of the recursive class" (`RankRec`) stands for "the rank of a well-formed attained description" [`rankRec_iff`].
- The order of two ranks of the joint class has no statement of its own: it is a case of `PlainMain.CompareKnown`, since the class lies in `OrdW` (`JointPlace`, `ClassMap`).
- `BaseNames` is about which ordinals have names over a base. No program over a general base is stated, also none for the order of two names. It is also not stated that the rank of tape n of the chain is the first value of F_(n+1) above C.
- `BaseShort`: that there are shorter tapes is stated for all f < ω^ω except ω and ω²; for these two nothing is claimed.
- `PlayGreatest` is the case in which only rule 3 raises the counter, and only the greatest end. The least end and fixed strategies are not stated.
- **Left out, with the reason:** `covP` (needs the canonical trees of appendix B.9 and their embedding; contained in `covL` on `OrdP`, which has a plain statement); `nameB`, `nameN`, `nameP` with `CompositeAt`, `CompositeN`, `CompositeP`, `RulesOk`, `AtomsOk`, and `omega_power_named` (long definitions, no gain for a reader); `fit_iff`, `sound_compare` (as in definitions-4).
- An error on the way: `LongestTower` first used another function `tower` of the namespace `Plain` (a tower with base n). The proof failed, and the statement now names `PlainArith.tower`. No committed version had the error.
- **Remark (audit 21):** `NatSumKnown` does not exclude a second natural sum that is H or more; its comment does. The stronger form is true [Lean, `../audit-21/scratch/NatStrict.lean`]. The comment of `LongestTower` lacks "reached from the chain", without which it is false (`TowerJoint.lean` there). `JointArith` does not cover x^y with x < ε_(ω^ω) ≤ y; its comment does not say so. All three are corrected in `definitions-6`.

## 2. The statements [Lean]

Each file has statements only, and depends on no definition of the project outside the namespace `Plain` *[computation, `scratch/Deps*.lean`, `scratch/Check.lean`]*. Axioms of the four theorems: propext, Classical.choice, Quot.sound.

| File, theorem | Statements | Definitions |
|---|---|---|
| `RoadCrossRootPlainRun`, `PlainRun.runResults` | `RunEnds`, `RunHardy`, `StepsHardy`, `StepsNotRank`; `FastKnown`, `FastRows`, `FastMathlib`, `RunFast`; `LongestRun`, `LongestTower` | 50 |
| `RoadCrossRootPlainRunNames`, `PlainCount.countResults` | `PartsKnown`, `NatSumKnown`, `LeftKnown`; `RowsFirst`, `RowsSum`, `RowsTop`, `RowsSeq`; `CountGrowth`, `CountSmall`; `PlayGreatest` | 51 |
| `RoadCrossRootPlainRunJoint`, `PlainJoint.jointResults` | `JointPlace`, `JointPieces`; `JointRanks`, `JointTested`, `JointCanon`; `JointPrograms`, `JointArith` | 105 |
| `RoadCrossRootPlainBase`, `PlainBase.baseResults` | `EpsBase`, `BaseDerived`; `BaseNames`, `BaseExample`; `BaseLeast`, `BaseShort` | 94 |

**Which assume a rank.** `RunEnds` is for any valid tape with a rank. `JointTested` halts on valid tapes with a rank. `Shorter` in `BaseShort` contains the rank. All others are about tapes that have a rank by proof (reached from a chain, or in the joint class) or about ordinals.
A rank is known for these tapes and for all of `OrdA` [`PlainMain.ClassRanked`]; for all valid tapes it is not known.

**Examples for the hypotheses** (`scratch/Audit*.lean`): a run of one step; g_1(1) = 3; the parts of ω+1; the natural sum of 1 and ω; 1 needs three rows; 0, C, C+C are ranks of the joint class and C·C is not; two bases; a tape of rank ε₀ as in `Shorter`.

## 3. New beside the translation

Computability that the library did not state: the parts of a name, the natural sum, ω·x, n·x, division by ω and by n (`PlainRunParts`); the fast-growing functions from a name (`fastKnown`); a test, canonical tapes, sum, product and power for the joint class (`PlainRunJointProof`). No new theorem on ranks.

## 4. Checks

Official builds: 6637, 6645, 6647 and 6631 jobs, all completed [`scratch/build-summary-*.log`]. `scratch/Check.lean` checks all eight collections of plain statements from an empty file (it replaces the one in definitions-4 for readers).

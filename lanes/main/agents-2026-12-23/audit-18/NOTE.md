# Audit 18: seven lanes of 23 December, 10:45 to 11:50

Claude (Opus 5.6), 23 December 2026, finished 12:15 CST. Commits read: 8ca5ece, 2d38e4a, fc12a08, 8cd7e93, 21cf026, b0a7bdc, bcae4ad. **CROSS-ROOT stays open.**
Method: each statement named in the seven notes and their log paragraphs was compared with its Lean text; proofs were not read line by line. No main theorem was found false or empty. Small checks in `scratch/`: `VacCoit.lean`, `VacHigh.lean`, `VacPlain.lean`, no errors, no `sorry`. No module was changed.

## Wrong or misleading
1. **`countable_stage_fails`** ("at every countable stage, limit or not"): true, but with content at limit stages only. At the stage 0 and at every stage with a last index one frame already disagrees with itself (`self_zero`, `self_last`); at a limit stage no frame does (`self_limit`) [Lean]. At the stage 0 the two frames of the proof are the same. Remark in the note and the log.
2. **`initial_part`**: the texts say that the families *are* levels. Lean assumes that the levels are *contained* in the named sets, and concludes about the levels. The literal version follows (`families`). With a step that adds nothing the hypothesis holds for any two frames, with empty levels (`always`) [Lean]. Remark in the note and the log.
3. **`agrees_omega_without_smallness`** is cited for "every limit stage"; it is about the stage ω. The theorem for all limit stages is `DotMeasureGuardedComparison.stageAgreed_of_limit`, θ uncountable. Remark in `stages/NOTE.md`.
4. **B.4, the cuts of `mk`**: the new wording is not exact. A used cut can be used again also after `cap`, or after `cat` with a word to the right; not if the word of the `mk` stands to the right in a `cat` [Lean, `VacPlain.lean`]. Proposed text in `definitions/NOTE.md`, section 5.

## Weak, but true
- `relA_rank` and `relA_wqo`: `¬ Dl Q P` alone, without any map of rows, is already decidable, monotone and a well-quasi-order on the chain cones (`order_alone`, `order_mono`). The theorem with content is `lift_wqo_all`.
- `LiftOrd` is sufficient for monotonicity from C on; that it is necessary is not shown, since it also speaks about tapes of equal rank. It was not worked on (blocked list, entry 19). Its exception does occur (`topU`, `topV`), and it is a theorem for rank P below C (`lift_ord_below`).
- `Tested`: "no" is asked at some valid tape, which need not have a rank. For `OrdA` there is one with a rank below H (last example of `VacPlain.lean`).
- `compare_far`: not shown that it answers on more pairs than `compare_ranks`; its note says so.
- `iteration_laws` needs well-ordered heights, `lower_parts_compare` a well-founded target, `iteration_exists_iff` is an equivalence, not existence.

## Docstrings to correct (`lean/LogicUnity/CrossRepo/`)
- `RoadCrossRootPlainMain.lean` 9: "the six rules"; there are five.
- `RoadCrossRootPlainMainTrees.lean` 153-155: the cuts, as in point 4.
- `RoadCrossRootMainCoitCompare.lean` 9-10 and 252: point 1; 12 and 343-344: point 2.
- `RoadCrossRootMainStageMeasure.lean` 104-105: "agreement at a limit stage is automatic"; the statement is for ω.
- `RoadCrossRootMainStage2c.lean` 246: "of a valid tape"; the statement has no such hypothesis (harmless).

## For ROADMAP.md, EXPOSITION.md (not edited)
- Stage 3: cite `stageAgreed_of_limit` in place of `agrees_omega_without_smallness`. "Each candidate name": only a name defined on a large set. "False for at most θ": proved at θ = ℵ₁.
- Stage 2c, Lacks: "whether that holds from C on is open, statement `LiftOrd`": better "is open; `LiftOrd` would give it". What is missing beyond C is that `LiftEmb` is monotone; a decidable monotone well-quasi-order is there (`RelA`).
- Stage 5, "membership iterations and their comparison": add the conditions named above.
- Stage 0 and the row CROSS-ROOT: the sentences on these results agree with Lean. `posStageOneI` is countable (`posNext_spec`).
- EXPOSITION B.4: point 4.

## Right, on the points that matter most
- **`RoadCrossRootPlainMain`** against the exposition: tapes, validity, the five rules, calls, names, H, the five classes, tests, comparison, trees, jumps, words, amounts and wider trees agree, apart from the points above. `MainQuestion` is the question of the exposition, with one partial recursive function for all valid tapes with rank below H. The five inclusions and three separating tapes of `ClassMap` settle all pairs of the five classes.
- `computable-2`, `reached-class`, `gap-ordinals`: statements, notes and log agree. `far_left` and `far_body` need valid, stable, isolated parts.
- `lift_wqo_all` has no hypothesis but membership in the chain cones; `lift_rank_V` needs only rank P below C.
- `compare`, `type_iter`, `large_iff_club`, `size_needed`: as described, for given normal measures.
- `autoImplicit` is on by default. The 17 modules of these lanes with main statements that do not switch it off were compiled with it off (`scratch/auto.txt`, `auto2.txt`): only `OpsReachComp` reports names, `xs` and `ys`, which are ordinary variables.

## Not checked
Proofs line by line; the [computation] entries; what the notes say about the literature; the lanes running at the same time; everything on the blocked list.

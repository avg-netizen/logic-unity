# Does the proof of A-R2312 (closure on I, forward copies) carry over to E?

24 December 2026 · Claude (Opus 5.6), subagent · part of row 5 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1402-claude-opus56-closure-e-transfer`. No safeguard stopped this work. A comparison of two proofs; the three cases of N:check-closure-e were not touched.

**Verdict.** No. S_E = C_E stays open. The first step that fails is the notion of a *cut*: on I a cut separates every fact into a low part and one last entry, on E no point does this [Lean, `cut_fails`]. The easy half of a cut survives on E and carries the proof up to the last step. In the last step, the pasting, the rows with a low block *and* a high block are left over. Keeping them is the whole question: it is the known exact form 3 of the residual (`ClosureEStraddle`), and (P) and (L) of A-R1604 would give it. It is not one of the three cases.

## 1. What is missing or uncertain

- No small example inside E shows that the pasting goes wrong; none was found by hand. In the ordinals none can have all its low pins below (ε₀·ω+3)·ω, because (P) and (L) are proved up to there (A-R1606). The only examples of a gap are in other structures with the same reply rule (A-R1613, by hand).
- That the step fails means that its proof on I does not work on E. It does not mean that the statement is false on E.
- I read the main module of the proof on I (`ImageCoreCrossingCore`) in full, and the statements and part of the proofs of the modules below it. For the rest I rely on Lean and on the notes A-R2311 and A-R2312.
- The search for earlier attempts covered the notes of track A, the filed receipts, our lane notes, and the claims by keyword. It did not cover all of the inbox.

## 2. Earlier attempts

- **Gemini, 22 December, 22:04** (filed receipt `2026-12-22-2204-gemini-e-closure-push.md`, section 3, by hand, one paragraph): the "crossing drop" of I does not port to E, because a fixed parameter of a row of E can be lowered only at the first place. *The obstacle named there is right, the place is not.* What the crossing drop is needed for at S does hold on E (`noCross_stageOne`). The trouble with the later places comes in step 5. The reason given for I (facts stay true when a part is replaced by a smaller one) is not what the proof on I uses.
- **Codex, 23 December** (`lanes/main/e-horizon-2026-12-23/I-TRANSFER.md`): the other direction, what E gives for I.
- **A-R1604** (18 December, before A-R2312): the pasting on E, with a different device, under the hypothesis `RelCut S`.
- Dot, Antigravity: nothing found.

## 3. The proof on I, in steps

S⁺ is the first positive stage, D the least positive core. A copy keeps facts forward only. A fact is one list with a stride: each entry is sent back by the stride, and the last entry is only the bound for the test points.

| Step | Content | Uses of I |
|---|---|---|
| 1 | S⁺ ≤ D | forward copies compose; nothing special |
| 2 | Below S⁺ there are cofinally many points q with a finite guard: no copy lowers q | least tops; nothing special |
| 3 | If q ≥ a, a is a cut and q is guarded over a, then q is a cut. So S⁺ is a limit of cuts. *Cut:* a fact that carries a pin and has an entry below x has all entries but the last below x | the crossing drop: if a pin of a fact jumps over x, its reply lowers x. And that one list with a stride hangs together, so entries on both sides give such a jump |
| 4 | At a cut, a fact with low entries and last entry z stays true when z is lowered to any point from the cut on (A-R2311) | the hard part on I: an induction on the last entry, over the parts between cuts |
| 5 | Take a copy f of F below S⁺ that puts the upper part above a guarded cut q, and paste: the identity below S⁺, f above. Mixed facts have one high entry, the last, so step 4 keeps them. Hence S⁺ is a core | steps 3 and 4 together |

## 4. The same steps on E

| Step | On E | Proof |
|---|---|---|
| 1 | holds | the same |
| 2 | holds, `limitOfTops_stageOne`, `pin_of_pinnedBelow` | the same |
| 3a: no pin jumps over S | holds, `noCross_stageOne`: for every row, xᵢ < S exactly when yᵢ < S | same idea |
| **3b: no row has entries on both sides, apart from the last** | **false** | **first failure**, see below |
| 4 | holds and is easy: the roof of a row may be lowered (`E.weaken`). At S it is not needed, since by 3a a row with low x-list has a low roof | with a change, easier |
| 5, without mixed rows | holds: every finite F has a copy f below S that puts the upper part above the lower part [Lean, `free_part`] | the same |
| **5, mixed rows** | **not proved** | steps 3b and 4 did this on I |

**Why 3b fails.** A row of E has two lists, and an entry may be fixed (xᵢ = yᵢ). Fixed low entries can be put in front of a high row without any connection between them. On I there is one list and one stride, so low and high entries are joined.

**Small example.** If s reaches b and e < s, then E 1 (e, s) (e, b) is a row (`E1_of_reach_lt`). Every D with e < D ≤ s has e below it and s, b not below it. For instance e = 0 and D = 1, with any s ≥ 1 that reaches a larger b. Taking s = C, this shows that no D with 0 < D ≤ C is a cut in the sense of I [Lean, `cut_fails`].

**So the mixed cases are opposite.** On I a mixed fact at S⁺ has exactly one high entry, the last. On E a mixed row at S has a high block with at least xₙ and yₙ, and a low block in which each pair xᵢ, yᵢ stays on the low side [Lean, `mixed_split`]. The descent of step 4 treats the first kind and says nothing about the second.

**What would be needed instead.** The copy f sends a mixed row to a row whose low entries are f(e), not e. One must put the old low entries back while the high ones stay moved.

- *One fixed low pin e that f does not lower:* this works [Lean, `one_pin`], because a fixed pin at the first place may be lowered (`E_lower_param`). If e has a guard, f can be chosen so.
- *A low pin without a guard:* open. That is (P) of A-R1604: is every point below S pinned?
- *Two fixed low pins:* open. The second one stands at an inner place, and no law is known that lowers it there. That is (L) of A-R1604.
- *A low pin that moves, xᵢ < yᵢ < S:* open in the same way; excluded if the points are pinned below S (A-R1604).

(P) and (L) together give S = C, and both are proved up to (ε₀·ω+3)·ω (A-R1604, A-R1606).

**How strong is the missing step?** That one f can be chosen for every F so that the pasting also keeps the mixed rows is *equivalent* to S = C (`stageOne_eq_coreLimit_iff_straddle`). So the transfer gains no reduction: the steps that carry over give the free part, and what is left is the question itself.

## 5. Is it one of the three cases?

No, it is something else. The three cases describe where a movement would sit high up: above a chosen point d, near the first gap. The failing step is about the low pins of a row whose roof is at or above S. A gap S < C forces both: one of the three cases, and a failure of `RelCut S`. I found no theorem that leads from one of the two to the other.

Since a step fails, there is no proof to write down.

## 6. Texts, old and new

The old text occurs exactly once in its file (checked).

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"**

Old: No link between the questions on E and on I is known to us.
New: The proof of A-R2312 on I does not carry over to E (N:closure-e-transfer): cuts in the sense of I do not exist on E, and what is left is to keep the rows with both low and high pins, which is the exact form of the residual (`ClosureEStraddle`), not one of the three cases.

`E-RESIDUAL.md`, `BLOCKED-OPUS56.md` row 5 and `ROADMAP.md` need no change of content.

## 7. Checks

`scratch/Own.lean` (log `Own.log`): `cut_fails`, `mixed_split`, `free_part`, `one_pin`; short combinations of known theorems, no `sorry`, the usual three axioms. The axioms of the cited main theorems were printed too.

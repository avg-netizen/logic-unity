# CROSS-ROOT: intrinsic eraser and positive-M grammar — verified extension

**Lean-checked**, DotCrossRootMJunkGrammar.lean, standalone absolute-path exit 0. This upgrades the 0112 hand memo in full, after the seven core modules in the 0106 receipt.

- NodeHighPat: base plus any finite list of arbitrary-width high rows or ordinary native root/child rows. Its actual raw call cone is closed under this grammar (nodeHigh_step), including legitimate M and completion, and hence has positive M heads (nodeHigh_cone).
- eraseJunk: raw tape-only finite computation. Identify inert rows by length/step/first address and own-address ≥3, remove them, then replace every address by one plus the count of surviving rows before it (zero fixed). Correctly accounts for the compulsory physical next name even when that name is itself a removed row. Exact inverse on arbitrary PadMap images of every valid compact source with NoJunk (eraseJunk_padFrom). NodeHigh inputs have NoJunk. On any such image satisfying PositiveCone, rank and rank existence agree with that of eraseJunk (erase_padded_rank).
- Precise limit of the mechanism: zero_head_junk_reactivates proves every copied junk row under a zero-headed true positive-cut tag maps to a positive-headed width-three row, so the copy simulation cannot simply keep tagging it as inert. This is a general local obstruction, not a claim of a strict rank difference in every case.

Thus we have an actual M-bearing computable erasure rule on a large grammar, not merely the prior M-free result. Does not solve erasure for arbitrary M-bearing tapes, general CROSS-ROOT, or generic I-1.

## Standalone axiom output
'LogicUnity.CrossRepo.DotCrossRootMJunk.nodeHigh_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.nodeHigh_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.eraseJunk_padFrom' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.erase_padded_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootMJunkGrammar.lean:485:39: warning: This simp argument is unused:
  e
'LogicUnity.CrossRepo.DotCrossRootMJunk.zero_head_junk_reactivates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

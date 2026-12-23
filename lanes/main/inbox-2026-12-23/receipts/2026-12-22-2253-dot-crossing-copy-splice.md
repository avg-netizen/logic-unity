# CROSS-ROOT / RANK: exact general crossing-copy splice, no-completion law, supported insertions

Grade: Lean checked. Six standalone inbox modules (Cases, Entry, Splice, Stable, GeneralEntry, GeneralSplice), all exit 0, standard axioms. Claim 2234 remains active for a concrete obstruction at full completion.

1. case_inflate_any: arbitrary valid affine inflation at the base seam preserves the actual five-way case for every nonempty valid body, including genuinely crossing low-cut M. Missing low pins are already tested in base donor 1 or 2. A valid lower cut 1 always copies; at lower cut 2 the exact failure test is head=0 and name 1 absent. No syntactic row-class hypothesis. The old Wide restriction was needed to transport outputs, not the case itself.
2. ap_entry_cross/remap_suffix_cross: for a crossing lower cut l<3≤upper cut, owner i, inserted prefix length d, the image of every shifted suffix donor is shifted by sh(3,d) and then sh(i+d+3-l,d). On the unshifted base donor the image shifts just once. The last next-address at the seam is deliberately fixed on the base side. This exact Option law preserves successes/failures of original entry reads.
3. crossing_copy_factor: with U=base++A, original copied tape base++D++J++B (J the remapped base donor, B the remapped suffix donor), the new copied tape is inflate U D ++ Lift d J ++ S ++ imageShift(B). S is the literal remapped A, has exactly A.length rows, and is present at the second seam. This is an exact raw output, not a rank estimate. Both splices are real; no erasure of S is assumed.
4. copied_predecessor: the predecessor of any point mapped within the actual copied interval is exactly the partial image of its old predecessor. If a stable prefix is copied, every copied suitable row whose upper completion-gap point lies inside the donor is stable. Therefore *every* successful copy with cutLo 1 or 2 over a stable valid prefix is already stable, no completion at all. Genuine completion after a stable source needs a copied suitable row with upper gap outside the donor. This is independent of widths and rank existence.
5. GeneralEntry and GeneralSplice replace the distinguished base seam 3 by any a=H.length+1. crossing_copy_insertAt is an exact Option equation even if the inserted shadow fails: original left and right images and the actual inserted shadow are the only three partial ingredients. 
6. Define Anchored H A: every external pin of an inserted row (below H.length+1) occurs in H's last row. Then any successful crossing copy remains successful after this supported insertion; its shadow is supported at the second image seam. crossing_anchored_copy proves that an arbitrary supported crossing insertion is transported by a raw copy as precisely two supported insertions. This is a genuine closure theorem for physical Copied, not yet for M/full completion. In particular, on low cuts over stable sources this is a law for M as well. The full rank domination argument needs support through completion at high cuts. An actual prospective falsifier has been found in a bounded targeted search and is being kernel checked; do not yet report it as Lean.

Axiom outputs:
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_cut_one_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_cut_two_copy_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_bad_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.case_inflate_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.ap_entry_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.ap_entry_base_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.remap_suffix_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.remap_base_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_span' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_span_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.crossing_copy_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.copied_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.stable_copy_internal_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_copy_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.low_M_is_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.ap_entry_cross_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.ap_entry_left_cross_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.remap_suffix_cross_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.remap_left_cross_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:114:74: warning: This simp argument is unused:
  t

Hint: Omit it from the simp argument list.
  simp [List.append_assoc,t̵,̵ ̲a, ̲d]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:114:76: warning: This simp argument is unused:
  a

Hint: Omit it from the simp argument list.
  simp [List.append_assoc, ̲t,a̵,̵ ̲d]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:114:78: warning: This simp argument is unused:
  d

Hint: Omit it from the simp argument list.
  simp [List.append_assoc, ̲t, ̲a,̵d̵]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:232:5: warning: Variable name `vh` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:233:53: warning: Variable name `hi` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootCrossingCopyGeneralSplice.lean:332:19: warning: This simp argument is unused:
  Ueq

Hint: Omit it from the simp argument list.
  simp only [U̵e̵q̵,̵insertAt, ̲List.length_append, ̲List.length_map, ̲lenJ, ̲a, ̲i, ̲d]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.crossing_anchored_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.anchored_shadow_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.crossing_copy_insertAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingCopy.anchored_shadow_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

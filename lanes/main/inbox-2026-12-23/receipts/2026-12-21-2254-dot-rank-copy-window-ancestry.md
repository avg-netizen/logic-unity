# RANK: width growth is confined to completion across a copy seam

21 Dec 2026, 22:54 Central. Lean-checked. Applies at arbitrary width.

- `DotRankWidthUpperPassive`: ordinary copies preserve the width bound exactly. For n≥3 the raw deletion, successor and limit E calls also preserve it. In the actual call tree only M can increase width, and it does so via completion rather than mere copying.
- `DotRankWidthUpperAncestry`: for every actual copied point, the new predecessor is the partial image of the old predecessor. Links entirely inside the copied window translate by a common shift even when the copy itself is non-affine. A whole request gap inside that window has exactly the translated old requests: if its final predecessor leaves the window, it still stops the chain at the correct place. A gap wholly below the copier's critical point keeps the original requests as well.
- For a stable suitable source row truly in the copied span, a gap that opens under copying has its old high endpoint at or above the critical point and its old low endpoint below the lower copy cut. If the low endpoint is not fixed below the critical point, it is one of the finite names listed by the copier. Thus an opened gap must use the seam; a wide interior by itself is not the cause.

This identifies where a replacement for a width-only upper measure has to charge growth: crossing an actual copy boundary, not following an internal predecessor chain or taking an E call. It does not yet bound the number, relative depth, or accumulation of such crossings, so it is not an ordinal upper calibration.

Absolute inbox compiles. Axiom output:

```text
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.copied_row_opening' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.opening_at_seam' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.copied_internal_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.internal_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.copied_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperAncestry.copied_internal_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperPassive.width_copy' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperPassive.width_passive_step' depends on axioms: [propext, Quot.sound]
```

-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKappaIndex; 8 of 372 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The κ-index law for pure order two: hard walls are the `lh` of `≤₁`-minimal ordinals

Lane: claudep F1 (`lanes/claudep/F1-kappa-index`).  Paper argument: steering consult
`lanes/claudep/S1-steering/REPORT.md` §0.

Write `≤₁` for row one.  `κ` is *`≤₁`-minimal* (`Min1`) if no `u < κ` has `u ≤₁ κ`;
`IsLh R κ H` says `H` is the greatest `y` with `κ ≤₁ y` (Wilken's `lh(κ)`).

The abstract part uses exactly four laws of row one (`Laws`): reflexivity, `a ≤₁ b → a ≤ b`,
transitivity and the interval property.  Existence of `lh` for a point of bounded reach
needs one more property, closure of the reach under limits (`Closed`); it is proved from
`presents` here (`rows1_closed`), as is transitivity (`rows1_trans`).

* (a) `hardWall_iff_lh`: `HardWall rows H ↔ ∃ κ, Min1 κ ∧ IsLh κ H`; the witness is
  `root H`, the least `κ` with `κ ≤₁ H`, and it is unique (`root_eq_of_isLh`).
  `exists_lh_iff_boundedReach`: `lh(κ)` exists iff `κ` has bounded reach.
* (b) `lh_lt_iff`: `κ ↦ lh(κ)` is strictly increasing on `≤₁`-minimal `κ`, both ways.
  `hardWallsBelowIso`: the hard walls below a hard wall `H` are order isomorphic to the
  `≤₁`-minimal ordinals below `root H` ("value index = κ-index").
* (c) `limit_min1`: a strict limit of hard walls is `≤₁`-minimal.
  `limit_lh_isLeast_ge`: its `lh` is the least hard wall at or above it.
  `limit_lh_isLeast_gt`: if the limit is not itself a hard wall, its `lh` is the least hard
  wall strictly above it.  (The four laws alone do not exclude a limit of walls being a
  wall: equality on ordinals satisfies them.  The exclusion below `coreBound` is in
  `RnKappaIndexValue`.)
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal

/-! ### 1. The abstract law -/

/-- The four row-one laws the argument uses. -/
structure Laws (R : Ord → Ord → Prop) : Prop where
  refl : ∀ a, R a a
  le : ∀ {a b}, R a b → a ≤ b
  trans : ∀ {a b c}, R a b → R b c → R a c
  between : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b

/-- Abstract hard wall: no point at or below `H` reaches beyond `H`. -/
def Wall (R : Ord → Ord → Prop) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ R u y

end LogicUnity.CrossRepo.RnKappaIndex

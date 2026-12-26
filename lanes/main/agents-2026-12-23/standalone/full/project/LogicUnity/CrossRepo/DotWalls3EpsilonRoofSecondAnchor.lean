-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAnchor; 11 of 113 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase
import LogicUnity.CrossRepo.Walls3LaneMin1Source

/-! # DotWalls3EpsilonRoofSecondAnchor

2 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`CrossProfile`, `CrossProfile.all`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LaneMin1Source

open scoped Ordinal

variable {R:Rows} {n:ℕ} {L H:O}

local notation "P" => L*ω+L

local notation "Q" => P*ω

structure CrossProfile (R:Rows) (n:ℕ) (A H:O):Prop where
  one : ∀ x < A,∀ y,A≤y→y≤H→(R 1 x y ↔ R 1 x H)
  two : ∀ x < A,∀ y,A≤y→¬R 2 x y

theorem CrossProfile.all (hR:presents (·≤n) false R) (hn:2≤n)
    {A H A' H':O} (a:CrossProfile R n A H) (b:CrossProfile R n A' H)
    {x y z:O} (xa:x < A) (xb:x < A') (ay:A≤y) (by':A'≤z) (yh:y≤H) (zh:z≤H)
    {j:ℕ} (j1:1≤j) (jn:j≤n):R j x y↔R j x z:=by
  rcases j1.eq_or_lt with rfl|jr
  · exact (a.one x xa y ay yh).trans (b.one x xb z by' zh).symm
  · exact iff_of_false (fun T=>a.two x xa y ay (rowsN_mono hR (by decide) (by omega) jn T))
      (fun T=>b.two x xb z by' (rowsN_mono hR (by decide) (by omega) jn T))

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof

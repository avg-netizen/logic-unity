import LogicUnity.CrossRepo.RoadCrossRootLeafRun
import LogicUnity.CrossRepo.RoadCrossRootTreeEx
import LogicUnity.CrossRepo.RoadCrossRootRepEx
import LogicUnity.CrossRepo.RoadCrossRootOverEx

/-!
# CROSS-ROOT: the computed budget on examples

* `Tr.run`: every described tree is read by the readers without a budget, with its description.
* `mix_lt_let`: the comparison without a budget on two mixed tapes.
* [computation] `descT` on `mixT` (46 rows) 0.3 s, `letT` 4.5 s, `cmpT` on the two 5.2 s. The exact
  search `treeT` on the first 8 and 10 rows of a closing (not in the class): 1.4 s and 10 s; `treeD 3`
  on the same 10 rows 6 s. So the size of the computed budget is not what makes the search slow.
* `omega_out`, `seed_cut_out`: two tapes outside the class, refuted by a kernel run of the reader.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
theorem Tr.run (s : Tr) {D : Desc} (h : s.desc = some D) :
    treeT s.rows = some D ∧ descT s.rows = some D :=
  ⟨treeT_eq s.rows ▸ (treeD_budget _ D).mpr ⟨s,rfl,h⟩,(descT_iff _ D).mpr ⟨s,rfl,h⟩⟩

theorem mix_lt_let : cmpT mixT.rows letT.rows = some .lt := by
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp mixT_desc
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp letT_desc
  have o := order.1
  rw [hD,hE] at o
  rw [cmpT,(mixT.run hD).2,(letT.run hE).2]
  exact o

/-- The rows of `ω` as a block: read as a small block, not a tape of the class. -/
def omR : Pat := [nodeRow 3 4]

theorem omega_out : ¬ TreeBase omR := by
  rw [← descT_class]; decide +kernel

/-- The seed without its last row. -/
theorem seed_cut_out : ¬ TreeBase factorRows.dropLast := by
  rw [← descT_class]; decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mix_lt_let
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.omega_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_cut_out

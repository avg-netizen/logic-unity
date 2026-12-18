import LogicUnity.CrossRepo.DotDoubleTreeLiveParentSync
namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RankLowerBounds DoubleTreeQiDerivedWQO
set_option linter.unusedSimpArgs false
open DotDoubleTreeHistoryRank DoubleTreeQiDiagrams

def checkedHistory : CopyHistory := [⟨6,8,by decide⟩,⟨6,7,by decide⟩]
def checkedDiagram : DerivedQiDiagram 1 := ⟨checkedHistory,10,fun _ => 0⟩

set_option maxRecDepth 8192 in
theorem actual_two_copy_history :
    Logged 6 2 (body (star 2)) checkedHistory (child (star 2) 2) := by
  let mid := child (star 2) 1
  exact .cons (Q:=mid) (by decide) (by decide)
    (.cons (Q:=child (star 2) 2) (by decide) (by decide) (.zero _))

set_option maxRecDepth 8192 in
theorem actual_dfs_order :
    derivedPins checkedDiagram.hist checkedDiagram.M checkedDiagram.lvl =
      [0,1,2,3,4,5,6,7,8,10,9] := by
  let lv : ℕ→Fin 1 := fun _ => 0
  let pin (r : ℕ) := (buildTree checkedHistory 10 lv r).pins
  have rt : rootsOf checkedHistory 10 = [0,1,2,3,4,5,6,7] := by decide
  have a : childrenOf checkedHistory 10 7 = [8,9] := by decide
  have b : childrenOf checkedHistory 10 8 = [10] := by decide
  have no : ∀ i : Fin 11, (i.val≤6 ∨ i.val=9 ∨ i.val=10) →
      childrenOf checkedHistory 10 i.val=[] := by decide
  have single (i : ℕ) (hi : i≤6 ∨ i=9 ∨ i=10) : pin i=[i] := by
    have l : i<11 := by rcases hi with h|h|h <;> omega
    have eq := no ⟨i,l⟩ hi
    change (buildTree checkedHistory 10 lv i).pins = [i]
    rw [buildTree_pins,eq]; rfl
  have p8 : pin 8=[8,10] := by
    change (buildTree checkedHistory 10 lv 8).pins=_
    rw [buildTree_pins,b]
    change 8::(pin 10++[])=[8,10]
    rw [single 10 (by decide)]; rfl
  have p7 : pin 7=[7,8,10,9] := by
    change (buildTree checkedHistory 10 lv 7).pins=_
    rw [buildTree_pins,a]
    change 7::(pin 8 ++ (pin 9++[]))=_
    rw [p8,single 9 (by decide)]; rfl
  change ((rootsOf checkedHistory 10).map pin).flatten=_
  rw [rt]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil]
  rw [single 0 (by decide),single 1 (by decide),single 2 (by decide),single 3 (by decide),
    single 4 (by decide),single 5 (by decide),single 6 (by decide),p7]
  rfl

theorem fixture_pin_at_last : (pinAt checkedDiagram ⟨10,by decide⟩).val=9 := by
  have ix : 10<(derivedPins checkedDiagram.hist checkedDiagram.M checkedDiagram.lvl).length := by
    rw [actual_dfs_order]; decide
  change (derivedPins checkedDiagram.hist checkedDiagram.M checkedDiagram.lvl)[10]'ix = 9
  simp [actual_dfs_order]

#print axioms actual_two_copy_history
#print axioms actual_dfs_order
#print axioms fixture_pin_at_last

end LogicUnity.CrossRepo.DotDoubleTreeLiveParent

import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomRigidity

/-!
# Transfer by descending shorter terminal rows

If the lower part of a positive map stays below the cut, keeping all
higher labels at their original positions is possible provided
terminal rows at the higher images descend to those positions.
The lower part only needs to stay strictly below the cut.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


theorem Cut.preserve_high (s : Cut x) (c : Cut b) (bx : b ≤ x)
    (k : PosCopy b G g) (subF : F ⊆ G)
    (small : ∀ y ∈ F, y < x → g y < x)
    (lo : ∀ y ∈ G, b ≤ y → b ≤ g y)
    (dsc : ∀ y ∈ F, x ≤ y → ∀ (ys : List Ω) n, (∀ t ∈ ys, b ≤ t ∧ t < x) →
      Fact (ys ++ [g y]) n → Fact (ys ++ [y]) n) :
    PosCopy b F (fun y => if y < x then g y else y) := by
  let h (y) := if y < x then g y else y
  have low {y} (l : y < x) : h y = g y := if_pos l
  have high {y} (l : x ≤ y) : h y = y := if_neg l.not_gt
  have mono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
    intro y j z m l
    rcases lt_or_ge z x with a|a
    · rw [low (l.trans a),low a]
      exact k.1 _ (subF j) _ (subF m) l
    rw [high a]
    rcases lt_or_ge y x with c|c
    · rw [low c]
      exact (small _ j c).trans_le a
    rwa [high c]
  refine ⟨mono,fun _ j l => (low (l.trans_le bx)).trans (k.2.1 _ (subF j) l),?_⟩
  intro zs n sub w
  change Fact (zs.map h) n
  by_cases a : ∀ y ∈ zs, x ≤ y
  · rw [List.map_congr_left (f:=h) (g:=id) (fun y j => high (a _ j)),List.map_id]
    exact w
  rcases lt_or_ge zs.length (n+2) with l|l
  · exact (fact_iff_shape_of_len_lt (by simpa using l)).mpr
      ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape w))
  push Not at a
  have pre := s w l a
  have ne : zs ≠ [] := by intro j; simp [j] at l
  have down (z) (j : z ∈ zs.dropLast) : z ∈ G :=
    subF (sub _ (List.mem_of_mem_dropLast j))
  have eq := List.map_congr_left (f:=h) (g:=g) (fun _ j => low (pre _ j))
  rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  have y := sub _ (List.getLast_mem ne)
  have old : Fact (zs.dropLast ++ [zs.getLast ne]) n := by
    rw [List.dropLast_append_getLast ne]; exact w
  rcases lt_or_ge (zs.getLast ne) x with a|a
  · rw [low a,← List.map_singleton,← List.map_append]
    apply k.2.2 _ _ _ old
    intro z j
    exact (List.mem_append.mp j).elim (down _)
      (fun o => (List.mem_singleton.mp o).symm ▸ subF y)
  rw [high a]
  by_cases before : ∃ z ∈ zs, z < b
  · have fixed := c w l before
    rw [List.map_congr_left (f:=g) (g:=id) (fun _ j => k.2.1 _ (down _ j) (fixed _ j)),
      List.map_id]
    exact old
  push Not at before
  apply dsc _ y a
  · intro t j
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp j
    exact ⟨lo _ (down _ m) (before _ (List.mem_of_mem_dropLast m)),
      small _ (sub _ (List.mem_of_mem_dropLast m)) (pre _ m)⟩
  rw [← List.map_singleton,← List.map_append]
  apply k.2.2 _ _ _ old
  intro t j
  exact (List.mem_append.mp j).elim (down _)
    (fun o => (List.mem_singleton.mp o).symm ▸ subF y)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.preserve_high

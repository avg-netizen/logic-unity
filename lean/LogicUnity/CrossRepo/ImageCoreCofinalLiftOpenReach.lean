import LogicUnity.CrossRepo.ImageCoreCofinalLiftCutSupply

/-!
# Cut intervals with an unrestricted last roof

To carry a fact ending at a given roof, all reflection challenges
are strictly below the roof. It suffices to reach every point
strictly below it, including when the roof itself is beyond
the reach of the cut.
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


def OpenReach (x q : Ω) := x ≤ q ∧ ∀ y, x ≤ y → y < q → Reach x y

theorem Reach.open_reach (t : Reach x q) : OpenReach x q :=
  ⟨t.1,fun _ i j => t.trim i j.le⟩

theorem open_reach_step (t : Reach x q) (v : q ⋖ z) : OpenReach x z :=
  ⟨t.1.trans v.1.le,fun _ i j => t.trim i (le_of_not_gt fun h => v.2 h j)⟩

theorem OpenReach.trim (t : OpenReach x q) (a : x ≤ y) (b : y ≤ q) : OpenReach x y :=
  ⟨a,fun _ i j => t.2 _ i (j.trans_le b)⟩

theorem Cut.sparse (s : Cut x) : Sparse x :=
  ⟨∅,by simp,fun _ _ _ _ h => s.first _ ⟨_,h⟩⟩

theorem Cut.lower_type (s : Cut x) (low : ∀ z ∈ F, z < x)
    (v : OpenReach x q) (a : x ≤ y) (b : y < q) :
    TerminalType F y = TerminalType F x :=
  s.low_type low (v.2 _ a b) a le_rfl

theorem Cut.paste (s : Cut d) (lo : ∀ x ∈ F, x < d) (hi : ∀ y ∈ G, d ≤ y)
    (u : ∀ x ∈ F, ∀ y ∈ G, x < g y) (k : PosCopy d G g)
    (w : ∀ y ∈ G, ∀ xs l, TerminalType F y xs l → TerminalType F (g y) xs l) :
    PosCopy d (F ∪ G) (fun x => if x < d then x else g x) := by
  let h (x) := if x < d then x else g x
  have left (x) (j : x ∈ F) : h x = x := if_pos (lo _ j)
  have right (x) (j : x ∈ G) : h x = g x := if_neg (hi _ j).not_gt
  have mono : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, x < y → h x < h y := by
    intro x hx y hy t
    rcases Finset.mem_union.mp hx with i|i <;> rcases Finset.mem_union.mp hy with j|j
    · rw [left _ i,left _ j]; exact t
    · rw [left _ i,right _ j]; exact u _ i _ j
    · exact ((lo _ j).trans_le (hi _ i)).not_gt t |>.elim
    rw [right _ i,right _ j]; exact k.1 _ i _ j t
  refine ⟨mono,fun _ _ t => if_pos t,?_⟩
  intro ys l onFG v
  change Fact (ys.map h) l
  by_cases all : ∀ y ∈ ys, y ∈ G
  · rw [List.map_congr_left (g:=g) (fun y j => right _ (all _ j))]
    exact k.2.2 _ _ all v
  rcases lt_or_ge ys.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      ((shape_map_iff_of_strictMonoOn mono onFG).mp (fact_shape v))
  push Not at all
  obtain ⟨y,j,e⟩ := all
  have pre := s v n ⟨y,j,lo y ((Finset.mem_union.mp (onFG _ j)).resolve_right e)⟩
  have ne : ys ≠ [] := by intro t; simp [t] at n
  have sub (z) (i : z ∈ ys.dropLast) : z ∈ F :=
    (Finset.mem_union.mp (onFG _ (List.mem_of_mem_dropLast i))).resolve_right
      (fun q => (pre _ i).not_ge (hi _ q))
  have eq : ys.dropLast.map h = ys.dropLast :=
    (List.map_congr_left (g:=id) (fun z i => left _ (sub z i))).trans (List.map_id _)
  rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  rcases Finset.mem_union.mp (onFG _ (List.getLast_mem ne)) with q|q
  · rw [left _ q,List.dropLast_append_getLast ne]; exact v
  rw [right _ q]
  exact (w _ q _ _ ⟨sub,by rw [List.dropLast_append_getLast ne]; exact v⟩).2


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.open_reach_step
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.sparse
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.lower_type
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.paste


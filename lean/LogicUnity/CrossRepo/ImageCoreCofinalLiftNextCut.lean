import LogicUnity.CrossRepo.ImageCoreCofinalLiftOpenBound

/-!
# Intervals through the next cut

At a cut below D the greatest reachable label is again a cut.
Every strictly earlier point than the next cut lies within reach.
The next cut bounds exactly the positive diagrams supported in
closed pinned intervals.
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


open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}

structure NextCut (d x : Ω) : Prop where
  left : Cut d
  right : Cut x
  lt : d < x
  least : ∀ y, d < y → Cut y → x ≤ y

theorem next_cut (s : Cut d) (u : Cut x) (dx : d < x) :
    ∃ y ≤ x, NextCut d y := by
  let A := {y | d < y ∧ Cut y}
  have i : x ∈ A := ⟨dx,u⟩
  have k : wellFounded_lt.min A ⟨_,i⟩ ∈ A := wellFounded_lt.min_mem _ _
  exact ⟨_,wellFounded_lt.min_le i,s,k.2,k.1,fun _ a b =>
    wellFounded_lt.min_le (s:=A) ⟨a,b⟩⟩

theorem Cut.greatest (s : Cut d) (u : d < leastPosCoreI reg) : Cut (reachMax reg d) := by
  intro zs l h n e y i
  obtain ⟨a,j,t⟩ := e
  have low (z) (m : z ∈ zs.dropLast) : z < reachMax reg d := by
    have ne := List.ne_nil_of_length_pos (show 0 < zs.length by omega)
    have hd : zs.dropLast.head? = some (zs[0]'(by omega)) := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp;omega),List.getElem_dropLast]
    obtain ⟨v,o,rfl⟩ := List.mem_iff_getElem.mp j
    have r := (low_of_at (fact_shape h).1 o (Nat.zero_le _) le_rfl).trans_lt t
    rcases lt_or_ge (zs[0]'(by omega)) d with q|q
    · exact (s h n ⟨_,List.getElem_mem _,q⟩ _ m).trans_le (le_reachMax reg u)
    have w : Fact (zs.dropLast ++ [zs.getLast ne]) l := by rwa [List.dropLast_append_getLast]
    exact (proper_strict w (by rw [List.length_dropLast];omega) hd
      (r.trans (reachMax_lt_D reg u)) _ m).trans_le (reachMax_laminar reg u q r.le)
  exact low _ i

theorem next_cut_below (s : Cut d) (v : Active d) (u : d < leastPosCoreI reg) :
    ∃ x < leastPosCoreI reg, NextCut d x := by
  obtain ⟨p,k,h⟩ := v
  obtain ⟨x,t,j⟩ := next_cut s (s.greatest u) (k.trans_le (reach_le_reachMax reg u h))
  exact ⟨x,t.trans_lt (reachMax_lt_D reg u),j⟩

theorem NextCut.reaches (w : NextCut d x) (v : Active d) (u : d < leastPosCoreI reg) :
    Reach d x := by
  obtain ⟨p,k,h⟩ := v
  exact (reach_reachMax reg u).trim w.lt.le (w.least _ (k.trans_le (reach_le_reachMax reg u h))
    (Cut.greatest w.left u))

theorem NextCut.rooms (reg : Reg Ω) (w : NextCut d x) (v : Active d) :
    ClosedRoom G d ↔ Fits G d x := by
  refine ⟨fun h => h.before w.lt w.right,fun h => ?_⟩
  exact (closed_room_iff reg w.left v h.closed w.lt.le).mpr
    (fun _ i t => h.mono le_rfl (w.least _ i t))

theorem at_end_next (s : AtEnd reg x q) (c : Cut x) (u : x < leastPosCoreI reg) :
    NextCut x (stepUp reg q) := by
  have v : reachMax reg x = stepUp reg q :=
    le_antisymm (s.extent reg (reach_refl _) (reach_reachMax reg u))
      (reach_le_reachMax reg u (s.pin.cover reg))
  refine ⟨c,v ▸ c.greatest u,s.pin.lt.trans (cov_step reg q).1,?_⟩
  intro y l k
  have i := k (s.pin.at_succ (cov_step reg q)) (by simp) ⟨x,by simp,l⟩ q (by simp)
  exact le_of_not_gt fun t => (cov_step reg q).2 i t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.greatest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.rooms
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.reaches
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.at_end_next

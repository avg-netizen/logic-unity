import LogicUnity.CrossRepo.ImageCoreCofinalLiftMobileRooms

/-!
# Activity forced by the first movable component

At an inactive first movable root a finite obstruction to
positive lowering must use a true row from beyond the fixed
boundary. Its head has cofinal incoming pins. In the active
case there are already cofinally many earlier active points.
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
namespace FirstMobile
variable (reg : Reg Ω) (v : FirstMobile b x z r) (rd : r < leastPosCoreI reg)
    (s : FixedBoundary b x z) (rz : r ≤ z)
include reg v rd s rz

omit rz in
theorem old (low : ∀ t ∈ F, t < b) (l : a < r) :
    ∃ p, a < p ∧ p < r ∧ Tests F r p ∧ DescendsTo b x z p := by
  have br := s.below.trans v.high.le
  have m (t) (i : t ∈ insert r F) : t ≤ reachMax reg r :=
    (Finset.mem_insert.mp i).elim (fun e => e.trans_le (le_reachMax reg rd))
      (fun j => (low _ j).le.trans (br.trans (le_reachMax reg rd)))
  obtain ⟨f,k,t,w,_⟩ := v.shift reg rd (max_lt l v.high) m
  have tr : Tests F r r := fun _ _ => id
  exact ⟨_,(max_lt_iff.mp t).1,w,tr.transfer k (Finset.subset_insert _ _) low
    (Finset.mem_insert_self _ _),s.through_roots reg v.start (max_lt_iff.mp t).2.le
      (fun _ i j => v.lower _ i (j.trans w))⟩

theorem inactive (u : ¬Active r) : ∃ y a, x < y ∧ Beyond reg y a r := by
  obtain ⟨F,h⟩ := (inactive_iff reg).mp u
  let L := F.filter (· < b)
  let H := insert x F
  have ne : H.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have t : H.max' ne < r := (Finset.mem_insert.mp (H.max'_mem ne)).elim
    (fun e => e.trans_lt v.high) (h.1 _)
  obtain ⟨p,i,j,w,d⟩ := v.old reg rd s (F:=L) (fun _ m => (Finset.mem_filter.mp m).2) t
  have fp (y) (m : y ∈ F) := (H.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt i
  by_contra no
  apply h.2 p j fp
  intro xs l m
  refine ⟨m.1,?_⟩
  rcases lt_or_ge (xs ++ [r]).length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      (shape_smaller (fact_shape m.2) (fun _ a => fp _ (m.1 _ a)))
  have len : l < xs.length := by simp only [List.length_append,List.length_singleton] at n; omega
  have q := pivot_triple m.2 n (c:=r) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at q
  have xr := (triple_shape q).1.trans (triple_shape q).2
  have xd := xr.trans rd
  have k : Beyond reg _ _ r := ⟨xd,q,lt_of_not_ge fun z =>
    v.stop _ xr ((reach_reachMax reg xd).trim xr.le z)⟩
  have lo : xs[0]'(by omega) < x := lt_of_not_ge fun e =>
    no ⟨_,_,e.lt_of_ne (fun g => k.wide.not_sparse (g ▸ sparse_of_stopped v.start)),k⟩
  have cut := Stopped.below v.start m.2 n ⟨_,List.mem_append_left _ (List.getElem_mem _),lo⟩
  rw [List.dropLast_concat] at cut
  by_cases o : ∀ y ∈ xs, b ≤ y
  · exact d _ j.le rz _ _ (fun _ a => ⟨o _ a,cut _ a⟩) m.2
  push Not at o
  obtain ⟨_,a,o⟩ := o
  have small := s.stop m.2 n ⟨_,List.mem_append_left _ a,o⟩
  rw [List.dropLast_concat] at small
  exact (w _ _ ⟨fun _ a => Finset.mem_filter.mpr ⟨m.1 _ a,small _ a⟩,m.2⟩).2

theorem many : ∃ t, x < t ∧ t ≤ r ∧ ∀ a < t, ∃ y, a < y ∧ y < t ∧ Active y := by
  by_cases u : Active r
  · exact ⟨r,v.high,le_rfl,fun _ h => v.active reg rd u h⟩
  obtain ⟨t,_,l,n⟩ := v.inactive reg rd s rz u
  refine ⟨t,l,((triple_shape n.2.1).1.trans (triple_shape n.2.1).2).le,?_⟩
  intro a h
  obtain ⟨y,k,c,j⟩ := (n.wide 1).incoming {a} (by simpa)
  exact ⟨y,c _ (Finset.mem_singleton_self _),k,j.pin.active⟩

end FirstMobile

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.inactive
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstMobile.many

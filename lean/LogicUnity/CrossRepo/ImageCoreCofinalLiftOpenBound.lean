import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstFit

/-!
# Positive diagrams available before the next cut

The closed pinned intervals at an active cut realize precisely
the finite positive diagrams that fit strictly below every
later cut, even if there are no later cuts at all.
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


theorem FirstFit.no_open (v : FirstFit G d p) (dp : d < p) : ¬Fits G d p := by
  rintro ⟨f,h,k⟩
  let A := insert d (G.image f)
  have i : d ∈ A := Finset.mem_insert_self ..
  have ne : A.Nonempty := ⟨_,i⟩
  have lt : A.max' ne < p := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with e|e
    · exact e.trans_lt dp
    obtain ⟨z,j,u⟩ := Finset.mem_image.mp e
    exact u.symm.trans_lt (h _ j).2
  exact lt.not_ge (v.least _ (A.le_max' _ i) ⟨f,fun _ j =>
    ⟨(h _ j).1,A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j))⟩,k⟩)

theorem FirstFit.inactive (v : FirstFit G d p) (dp : d < p) : ¬ Active p := by
  rintro ⟨q,pq,k⟩
  obtain ⟨f,h,m,u⟩ := v.fits
  let A := insert d (G.image f)
  have id : d ∈ A := Finset.mem_insert_self ..
  have sub (x) (i : x ∈ G) : f x ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have lim (x) (j : x ∈ A) : x < q := by
    rcases Finset.mem_insert.mp j with a|a
    · exact a.trans_lt (dp.trans pq)
    obtain ⟨y,i,rfl⟩ := Finset.mem_image.mp a
    exact (h _ i).2.trans_lt pq
  obtain ⟨g,t,b⟩ := k.2 A lim
  apply v.no_open dp
  refine ⟨g ∘ f,fun _ i => ⟨?_,b _ (sub _ i)⟩,
    fun _ i _ j l => t.1 _ (sub _ i) _ (sub _ j) (m _ i _ j l),?_⟩
  · exact (t.2.1 _ id dp).ge.trans ((h _ i).1.lt_or_eq.elim
      (fun a => (t.1 _ id _ (sub _ i) a).le) (fun a => (congrArg g a).le))
  intro zs l s w
  rw [← List.map_map]
  apply t.2.2 _ _ _ (u _ _ s w)
  intro x i
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
  exact sub _ (s _ j)

theorem Cut.first_pin (reg : Reg Ω) (s : Cut d) (u : Active d) : Pin d (stepUp reg d) := by
  obtain ⟨y,l,k⟩ := u
  have c := cov_step reg d
  apply (Cut.pin_iff reg s c.1 (k.trim c.1.le (le_of_not_gt (fun h => c.2 l h)))).mpr
  rintro H i ⟨a,j,b,m,z,_,_,h⟩
  have db := (i.2 _ (Finset.mem_erase.mp j).2).1.trans_lt (triple_shape h).1
  exact (c.2 db ((i.2 _ (Finset.mem_erase.mp m).2).2.lt_of_ne (Finset.mem_erase.mp m).1)).elim

theorem ClosedRoom.before (v : ClosedRoom G d) (dx : d < x) (s : Cut x) : Fits G d x := by
  obtain ⟨q,⟨z,k⟩,w⟩ := v
  exact w.open_at (s k (by simp) ⟨d,by simp,dx⟩ q (by simp))

theorem closed_room_iff (reg : Reg Ω) (s : Cut d) (u : Active d)
    (v : FitsClosed G d p) (dp : d ≤ p) :
    ClosedRoom G d ↔ ∀ x, d < x → Cut x → Fits G d x := by
  refine ⟨fun h _ => h.before,fun k => ?_⟩
  obtain ⟨y,_,w⟩ := first_fit v dp
  rcases w.above.eq_or_lt with e|l
  · exact ⟨_,s.first_pin reg u,w.fits.mono le_rfl (e.ge.trans (cov_step reg d).1.le)⟩
  by_contra! no
  have c : Cut y := (w.cut_iff s l).mpr (fun q h =>
    lt_of_not_ge fun b => no ⟨q,h,w.fits.mono le_rfl b⟩)
  exact w.no_open l (k _ l c)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstFit.inactive
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.first_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.closed_room_iff


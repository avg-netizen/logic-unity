import LogicUnity.CrossRepo.ImageCoreCofinalLiftCrossingDrop

/-!
# The least right endpoint supporting a finite positive diagram

Over a cut d, the only possible proper crossing of this least
endpoint comes from a pin with head d itself.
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


structure FirstFit (G : Finset Ω) (d p : Ω) : Prop where
  above : d ≤ p
  fits : FitsClosed G d p
  least : ∀ y, d ≤ y → FitsClosed G d y → p ≤ y

theorem first_fit (v : FitsClosed G d p) (dp : d ≤ p) :
    ∃ y ≤ p, FirstFit G d y := by
  let S := {y | d ≤ y ∧ FitsClosed G d y}
  have i : p ∈ S := ⟨dp,v⟩
  have k : wellFounded_lt.min S ⟨_,i⟩ ∈ S := wellFounded_lt.min_mem S _
  exact ⟨_,wellFounded_lt.min_le i,k.1,k.2,fun _ t u =>
    wellFounded_lt.min_le (s:=S) ⟨t,u⟩⟩

theorem Drops.fits (v : Drops a p t) (k : FitsClosed G d p) (e : d < a) (dp : d ≤ p) :
    d ≤ t ∧ FitsClosed G d t := by
  obtain ⟨f,b,m,h⟩ := k
  let A := insert d (G.image f)
  have id : d ∈ A := Finset.mem_insert_self ..
  have sub (x) (i : x ∈ G) : f x ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have lim (x) (j : x ∈ A) : x ≤ p := by
    rcases Finset.mem_insert.mp j with q|q
    · exact q.le.trans dp
    obtain ⟨y,i,rfl⟩ := Finset.mem_image.mp q
    exact (b _ i).2
  obtain ⟨g,u,w⟩ := v A lim
  have eq := u.2.1 _ id e
  refine ⟨eq.ge.trans (w _ id),g ∘ f,fun _ i => ⟨?_,w _ (sub _ i)⟩,
    fun _ i _ j l => u.1 _ (sub _ i) _ (sub _ j) (m _ i _ j l),?_⟩
  · exact eq.ge.trans ((b _ i).1.lt_or_eq.elim (fun t => (u.1 _ id _ (sub _ i) t).le)
      (fun t => (congrArg g t).le))
  intro zs l s t
  rw [← List.map_map]
  apply u.2.2 _ _ _ (h _ _ s t)
  intro x i
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
  exact sub _ (s _ j)

theorem FirstFit.no_drop (v : FirstFit G d p) (da : d < a) (tp : b < p) :
    ¬Drops a p b := by
  intro h
  obtain ⟨k,u⟩ := h.fits v.fits da v.above
  exact tp.not_ge (v.least _ k u)

theorem FirstFit.crossing (v : FirstFit G d p) (s : Cut d)
    (h : Fact zs l) (n : l+2 ≤ zs.length) (e : ∃ z ∈ zs, z < p)
    (i : y ∈ zs.dropLast) (b : p ≤ y) :
    ∃ q, p ≤ q ∧ Pin d q := by
  obtain ⟨a,j,_,_,hd,t,tp,u⟩ := crossing_drop h n e i b
  have da : d ≤ a := le_of_not_gt (fun k => (v.above.trans b).not_gt (s h n ⟨a,j,k⟩ _ i))
  have eq : a = d := (da.lt_or_eq.resolve_left (fun o => v.no_drop o tp u)).symm
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq,eq] at hd
  have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have last := List.getLast?_eq_some_getLast ne
  have sz := (sparse_row h n last (hd ▸ s.first.sparse)).1
  have pin := pivot_triple h n last
  rw [hd] at pin
  refine ⟨_,b.trans ?_,_,pin⟩
  obtain ⟨o,m,rfl⟩ := List.mem_iff_getElem.mp i
  rw [List.getElem_dropLast]
  rw [List.length_dropLast] at m
  exact low_of_at (fact_shape h).1 (by omega) (by omega) le_rfl

theorem FirstFit.cut_iff (v : FirstFit G d p) (s : Cut d) (dp : d < p) :
    Cut p ↔ ∀ q, Pin d q → q < p := by
  refine ⟨fun c q h => ?_,fun k => ?_⟩
  · obtain ⟨z,u⟩ := h
    exact c u (by simp) ⟨d,by simp,dp⟩ q (by simp)
  intro zs l h n e y i
  by_contra! b
  obtain ⟨q,j,m⟩ := v.crossing s h n e i b
  exact j.not_gt (k _ m)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstFit.no_drop
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstFit.crossing
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstFit.cut_iff


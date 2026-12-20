import LogicUnity.CrossRepo.ImageCoreCofinalLiftWeightedForests

/-!
# A criterion for full signed copying by triples and successor distances

Assume every true triple has its pivot infinitely far from its head
and its roof finitely far from the pivot. An ordered placement
preserving all finite distances in both directions is a signed copy
as soon as it has the correct triple signs. This includes rows at
every stride and excludes hidden completions in the target.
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


structure StepCopy (reg : Reg Ω) (G : Finset Ω) (f : Ω → Ω) : Prop where
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y
  offset : ∀ x ∈ G, ∀ y ∈ G, ∀ m, y = run reg x m ↔ f y = run reg (f x) m

def SplitTriples (reg : Reg Ω) (G : Finset Ω) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → crest reg x ≤ y ∧ z < crest reg y

variable {reg : Reg Ω}

namespace StepCopy

variable (t : StepCopy reg G f)
include t

theorem aligned_iff (sub : ∀ x ∈ zs, x ∈ G) (ia : a ∈ G) (ib : b ∈ G) :
    Aligned reg (zs.map f) l m (f a) (f b) ↔ Aligned reg zs l m a b := by
  have mem (k x) (j : zs.dropLast[k]? = some x) :=
    sub _ (List.mem_of_mem_dropLast (List.mem_of_getElem? j))
  constructor
  · intro h k x y j p
    obtain ⟨r,w,e,d⟩ := h k (f x) (f y)
      (by rw [← List.map_dropLast,List.getElem?_map,j];rfl)
      (by rw [← List.map_dropLast,List.getElem?_map,p];rfl)
    exact ⟨_,w,(t.offset _ ia _ (mem _ _ j) r).mpr e,(t.offset _ ib _ (mem _ _ p) r).mpr d⟩
  intro h k x y j p
  simp only [← List.map_dropLast,List.getElem?_map,Option.map_eq_some_iff] at j p
  obtain ⟨z,s,rfl⟩ := j
  obtain ⟨q,w,rfl⟩ := p
  obtain ⟨r,u,e,d⟩ := h k _ _ s w
  exact ⟨_,u,(t.offset _ ia _ (mem _ _ s) r).mp e,(t.offset _ ib _ (mem _ _ w) r).mp d⟩

theorem signed (high : ∀ x ∈ G, d ≤ x) (r : SplitTriples reg G)
    (tr : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z →
      (Fact [f x,f y,f z] 1 ↔ Fact [x,y,z] 1)) : Copy d G f := by
  refine ⟨t.strict,fun _ i e => (e.not_ge (high _ i)).elim,?_⟩
  intro zs l sub
  have sh := shape_map_iff_of_strictMonoOn (h:=f) (l:=l) t.strict sub
  rcases lt_or_ge zs.length (l+2) with e|e
  · rw [fact_iff_shape_of_len_lt e,fact_iff_shape_of_len_lt (by simpa using e)]
    exact sh
  by_cases h : ShapedFacts.Shape zs l
  case neg => exact iff_of_false (fun k => h (fact_shape k)) (fun k => h (sh.mpr (fact_shape k)))
  have ne : zs ≠ [] := by intro k; simp [k] at e
  let z := zs.getLast ne
  let a := zs[0]'(by omega)
  let b := zs[l]'(by omega)
  have last : zs.getLast? = some z := List.getLast?_eq_some_getLast ne
  have last' : (zs.map f).getLast? = some (f z) := by rw [List.getLast?_map,last]; rfl
  have e' : l+2 ≤ (zs.map f).length := by simpa using e
  have iz := sub _ (List.getLast_mem ne)
  have ia : a ∈ G := sub _ (List.getElem_mem _)
  have ib : b ∈ G := sub _ (List.getElem_mem _)
  have ab : a < b := List.pairwise_iff_getElem.mp h.1 _ _ _ _ h.2.1
  have bz : b < z := by
    unfold z;rw [List.getLast_eq_getElem ne]
    exact List.pairwise_iff_getElem.mp h.1 _ _ _ _ (by omega)
  have eq := tr _ ia _ ib _ iz ab bz
  by_cases k : Fact [a,b,z] 1
  case neg =>
    refine iff_of_false (fun q => k (pivot_triple q e last)) (fun q => k (eq.mp ?_))
    have v := pivot_triple q e' last'
    rw [List.getElem_map,List.getElem_map] at v
    exact v
  obtain ⟨far,close⟩ := r _ ia _ ib _ iz k
  obtain ⟨n,u⟩ := before_crest close
  obtain ⟨m,_,w⟩ := run_index bz u
  have w' := ((t.offset _ ib _ iz _).mp w.symm).symm
  have l₀ : zs.getLast? = some (run reg b (m+1)) := by rw [w];exact last
  have l₁ : (zs.map f).getLast? = some (run reg ((zs.map f)[l]'(by omega)) (m+1)) := by
    rw [List.getElem_map,w'];exact last'
  have bad : run reg a (m+1) ≠ b := ((run_lt_crest reg _ _).trans_le far).ne
  by_cases s : Suitable zs l
  · have v : Suitable (zs.map f) l := by simpa [Suitable] using s
    refine iff_of_false (fun q => bad (finite_completion_adjacent q s l₀)) ?_
    intro q
    have j := finite_completion_adjacent q v l₁
    rw [List.getElem_map,List.getElem_map] at j
    exact bad ((t.offset _ ia _ ib _).mpr j.symm).symm
  have v : ¬Suitable (zs.map f) l := by simpa [Suitable] using s
  rw [finite_row_iff h e l₀ s,finite_row_iff (sh.mp h) e' l₁ v,
    List.getElem_map,List.getElem_map]
  have p : Width reg m (f a) (f b) ↔ Width reg m a b := by
    rw [width_iff,width_iff,w,w'];exact eq
  exact and_congr p.symm (and_congr (t.aligned_iff sub ia ib).symm (by simp))

end StepCopy


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StepCopy.aligned_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StepCopy.signed


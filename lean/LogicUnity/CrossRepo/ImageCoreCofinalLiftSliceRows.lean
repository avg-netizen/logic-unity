import LogicUnity.CrossRepo.ImageCoreCofinalLiftSliceTriples

/-!
# Preserving all finite rows under a slice

The matched offsets in a non-completion row are unchanged. A true
completion row with finite upper gap is already confined to one
successor segment by the request and reply bounds.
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

variable {reg : Reg Ω} {i : Ω → ℕ} {B Q : Ω → Ω}

namespace SliceMap
variable (v : SliceMap reg G n B i Q f)
include v

theorem aligned_iff (sub : ∀ x ∈ zs, x ∈ G) (ia : a ∈ G) (ib : b ∈ G) (u : m ≤ n) :
    Aligned reg (zs.map f) l m (f a) (f b) ↔ Aligned reg zs l m a b := by
  have mem (k x) (j : zs.dropLast[k]? = some x) :=
    sub _ (List.mem_of_mem_dropLast (List.mem_of_getElem? j))
  constructor
  · intro h k x y j p
    obtain ⟨r,t,e,d⟩ := h k (f x) (f y)
      (by rw [← List.map_dropLast,List.getElem?_map,j];rfl)
      (by rw [← List.map_dropLast,List.getElem?_map,p];rfl)
    have w := t.trans (u.trans (Nat.le_succ n))
    exact ⟨_,t,(v.offset ia (mem _ _ j) w).mpr e,(v.offset ib (mem _ _ p) w).mpr d⟩
  intro h k x y j p
  simp only [← List.map_dropLast,List.getElem?_map,Option.map_eq_some_iff] at j p
  obtain ⟨z,s,rfl⟩ := j
  obtain ⟨q,w,rfl⟩ := p
  obtain ⟨r,t,e,d⟩ := h k _ _ s w
  have bnd := t.trans (u.trans (Nat.le_succ n))
  exact ⟨_,t,(v.offset ia (mem _ _ s) bnd).mp e,(v.offset ib (mem _ _ w) bnd).mp d⟩

theorem connected (sub : ∀ x ∈ zs, x ∈ G) (sh : ShapedFacts.Shape zs l)
    (last : zs.getLast? = some z)
    (t : B (zs[0]'(by have := sh.2.2;omega)) = B z) :
    Fact (zs.map f) l ↔ Fact zs l := by
  have len := sh.2.2
  have ne : zs ≠ [] := by intro e; simp [e] at last
  have e := last
  rw [List.getLast?_eq_some_getLast ne] at e
  have eq := Option.some.inj e
  have iz := sub _ (List.mem_of_getLast? last)
  have ih := sub _ (List.getElem_mem (n:=0) (by omega))
  apply v.segment (B z) sub
  intro x j
  have low : zs[0]'(by omega) ≤ x := by
    obtain ⟨r,p,rfl⟩ := List.mem_iff_getElem.mp j
    exact low_of_at sh.1 p (Nat.zero_le _) le_rfl
  have up : x ≤ z := by
    rw [← eq,List.getLast_eq_getElem ne]
    obtain ⟨r,p,rfl⟩ := List.mem_iff_getElem.mp j
    rcases (Nat.le_sub_one_of_lt p).eq_or_lt with e|e
    · subst r;exact le_rfl
    exact (List.pairwise_iff_getElem.mp sh.1 _ _ _ _ e).le
  exact (v.seg.mono (sub _ j) iz up).antisymm
    (t.symm.le.trans (v.seg.mono ih (sub _ j) low))


theorem finite (sub : ∀ x ∈ zs, x ∈ G) (sh : ShapedFacts.Shape zs l)
    (len : l+2 ≤ zs.length) (last : zs.getLast? = some z)
    (close : z < crest reg (zs[l]'(by omega))) :
    Fact (zs.map f) l ↔ Fact zs l := by
  let a := zs[0]'(by omega)
  let b := zs[l]'(by omega)
  have ia : a ∈ G := sub _ (List.getElem_mem _)
  have ib : b ∈ G := sub _ (List.getElem_mem _)
  have iz := sub _ (List.mem_of_getLast? last)
  have ab : a < b := List.pairwise_iff_getElem.mp sh.1 _ _ _ _ sh.2.1
  have bz : b < z := by
    have ne : zs ≠ [] := by intro e; simp [e] at last
    have h := last
    rw [List.getLast?_eq_some_getLast ne] at h
    rw [← Option.some.inj h,List.getLast_eq_getElem ne]
    exact List.pairwise_iff_getElem.mp sh.1 _ _ _ _ (by omega)
  have same := v.seg.same ib iz bz.le close
  obtain ⟨m,u,e⟩ := run_index bz (v.seg.in_segment ib iz same)
  have eq := ((v.offset ib iz (Nat.succ_le_succ u.le)).mp e.symm).symm
  have sh' := (shape_map_iff_of_strictMonoOn (h:=f) (l:=l)
    (fun _ j _ k t => v.strict j k t) sub).mp sh
  have len' : l+2 ≤ (zs.map f).length := by simpa using len
  have last₀ : zs.getLast? = some (run reg b (m+1)) := by rw [e];exact last
  have last₁ : (zs.map f).getLast? = some (run reg ((zs.map f)[l]'(by omega)) (m+1)) := by
    rw [List.getElem_map,List.getLast?_map,last]
    exact congrArg some eq.symm
  have suit : Suitable zs l ↔ Suitable (zs.map f) l := by simp [Suitable]
  by_cases t : Suitable zs l
  · have joint (p : run reg a (m+1) = b) : Fact (zs.map f) l ↔ Fact zs l := by
      apply v.connected sub sh last
      exact (v.seg.same ia ib ab.le (p.symm.trans_lt (run_lt_crest reg _ _))).trans same
    constructor
    · intro h
      have q := finite_completion_adjacent h (suit.mp t) last₁
      rw [List.getElem_map,List.getElem_map] at q
      exact (joint ((v.offset ia ib (Nat.succ_le_succ u.le)).mpr q.symm).symm).mp h
    intro h
    exact (joint (finite_completion_adjacent h t last₀)).mpr h
  have tri : Width reg m (f a) (f b) ↔ Width reg m a b := by
    rw [width_iff,width_iff,e,eq,v.triple_iff ia ib iz ab bz]
    exact and_iff_left close
  rw [finite_row_iff sh' len' last₁ (mt suit.mpr t),finite_row_iff sh len last₀ t,
    List.getElem_map,List.getElem_map]
  exact and_congr tri (and_congr (v.aligned_iff sub ia ib u.le) (by simp))

end SliceMap

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.aligned_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.connected
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.finite

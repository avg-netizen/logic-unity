import LogicUnity.CrossRepo.BOPathIntervalBlocks

/-!
# Reflection across independent bounded intervals
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


namespace Blocks
variable (B : Blocks)

theorem reflect : Answers B.Relation B.rule := by
  classical
  intro xs top l r F e
  obtain ⟨i,o,k⟩ := r
  have p : B.InBlock i top := o _ (by simp)
  have c (x) (m : x∈xs) : B.base i<x := (o _ (List.mem_append_left _ m)).1
  let b := B.base i
  let G := (F.filter fun y=>b<y).image (down b)
  have mem (y) (w : y∈F) (h : b<y) : down b y∈G :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨w,h⟩)
  have low : ∀ z∈G,z<down b top := by
    intro z hz
    obtain ⟨y,w,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,t⟩ := Finset.mem_filter.mp w
    exact B.down_lt t (e _ v)
  rw [List.map_append,List.map_singleton] at k
  obtain ⟨g,s,m,t,j,w⟩ := B.available i _ _ _ k G low
  have high (x : O) (h : b<x) : B.act i g x=up b (g (down b x)) := if_pos h
  have result (x : O) (u : x∈F) (h : b<x) :
      B.act i g x ≤ B.base (i+1) ∧ B.rule top (B.act i g x) := by
    have q := s _ (mem _ u h) ((raise p.1).trans_le p.2)
    rw [raise p.1] at q
    rw [high _ h]
    exact q
  have small (x : O) (u : x∈F) : B.rule top (B.act i g x) := by
    by_cases h : b<x
    · exact (result x u h).2
    simpa only [act, if_neg (show ¬ B.base i<x from h)] using B.accepts_lt (e x u)
  refine ⟨B.act i g,small,?_,?_,?_,?_⟩
  · intro x u y v l
    by_cases h : b<x
    · rw [high _ h,high _ (h.trans l)]
      exact strict _ (m _ (mem _ u h) _ (mem _ v (h.trans l)) (B.down_lt h l))
    rw [act,if_neg h]
    by_cases d : b<y
    · rw [high _ d]
      exact (le_of_not_gt h).trans_lt (above ..)
    rwa [act,if_neg d]
  · intro x u v
    by_cases h : b<x
    · rw [high _ h,t _ (mem _ u h) ?_,raise h]
      intro z hz
      obtain ⟨y,r,rfl⟩ := List.mem_map.mp hz
      exact B.down_lt h (v _ r)
    exact if_neg h
  · intro n x y u v h
    have a := c _ (List.mem_of_getElem? u)
    have d := c _ (List.mem_of_getElem? v)
    rw [high _ d,j n (down b x) _ (by simp [b,u]) (by simp [b,v]) (mem _ h d),raise a]
  · intro ys q R M
    refine B.preserve p e R M ?_ ?_
    · intro y v t
      exact ⟨by rw [high _ t];exact above ..,(result _ v t).1⟩
    · intro zs l z h
      refine w _ _ z ?_
      intro x u
      obtain ⟨y,a,d,rfl⟩ := h _ u
      exact mem _ a d

noncomputable def system : Sys O where
  Fact := B.Relation
  reflect := by
    intro xs y l r F e
    obtain ⟨g,_,u⟩ := B.reflect _ _ _ r F e
    exact ⟨g,u⟩
  pointer := B.ptr
end Blocks


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.reflect
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.system

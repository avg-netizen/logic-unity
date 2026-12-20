import LogicUnity.CrossRepo.ImageCoreCofinalLiftParameterGap

/-!
# Lowering just the cut point

For any restriction-closed class of positive copies at a global
separation, it suffices to lower just the point a, leaving all other
images unbounded. Otherwise take the first point d that some finite
diagram can force to stay high. All tests through d can be copied
with the earlier arguments low and d high. Reset the image of d to
a to obtain a pin from a to d. But the pin itself can be included
in the test, contradicting separation at a.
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


variable {K : Finset Ω → (Ω → Ω) → Prop}

def HoldsUp (a : Ω) (K : Finset Ω → (Ω → Ω) → Prop) (d : Ω) : Prop :=
  ∃ F : Finset Ω, d ∈ F ∧ ∀ f, K F f → a ≤ f d

structure CopyClass (a : Ω) (K : Finset Ω → (Ω → Ω) → Prop) : Prop where
  positive : ∀ {F f}, K F f → PosCopy a F f
  restrict : ∀ {F G f}, K G f → F ⊆ G → K F f

theorem CopyClass.first_split (v : CopyClass a K)
    (free : ∀ F, ∃ f, K F f) (t : HoldsUp a K d)
    (u : ∀ x < d, ¬ HoldsUp a K x) (F : Finset Ω) :
    ∃ f, K F f ∧ a ≤ f d ∧ ∀ x ∈ F, x < d → f x < a := by
  obtain ⟨G,h,j⟩ := t
  let H := F ∪ G
  let L := F.filter (· < d)
  have sf : F ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have choose : ∃ f, K H f ∧ ∀ x ∈ L, f x < a := by
    rcases L.eq_empty_or_nonempty with b|b
    · obtain ⟨f,k⟩ := free H
      exact ⟨f,k,by simp [b]⟩
    have m := Finset.mem_filter.mp (L.max'_mem b)
    have e : ¬∀ f, K H f → a ≤ f (L.max' b) := fun k => u _ m.2 ⟨H,sf m.1,k⟩
    push Not at e
    obtain ⟨f,k,l⟩ := e
    refine ⟨f,k,?_⟩
    intro x i
    rcases (L.le_max' x i).lt_or_eq with q|q
    · exact ((v.positive k).1 _ (sf (Finset.mem_filter.mp i).1) _ (sf m.1) q).trans l
    rw [q]; exact l
  obtain ⟨f,k,b⟩ := choose
  exact ⟨f,v.restrict k sf,j _ (v.restrict k sg),
    fun _ i e => b _ (Finset.mem_filter.mpr ⟨i,e⟩)⟩

theorem Separates.reset (s : Separates a Set.univ) (v : PosCopy a F f)
    (top : ∀ x ∈ F, x ≤ d) (up : a ≤ f d) (low : ∀ x ∈ F, x < d → f x < a) :
    ∃ g, PosCopy a F g ∧ g d = a ∧ ∀ x ∈ F, g x ≤ a := by
  let H := (F.erase d).image f
  have bound (x) (i : x ∈ H) : x < a := by
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨e,j⟩ := Finset.mem_erase.mp k
    exact low _ j ((top _ j).lt_of_ne e)
  have sub (x) (i : x ∈ F) : f x ∈ insert (f d) H := by
    rcases (top _ i).lt_or_eq with e|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨e.ne,i⟩))
    exact Finset.mem_insert_self _ _
  have test : Tests H (f d) a := fun _ _ t =>
    ⟨t.1,(s.terminal (fun _ i => bound _ (t.1 _ i)) up trivial le_rfl trivial).mp t.2⟩
  have w := test.endpoint (fun _ i => (bound _ i).trans_le up) bound
  have k : PosCopy a (insert (f d) H) (endpoint (f d) a) :=
    ⟨w.1,fun _ i l => w.2.1 _ i (l.trans_le up),w.2.2⟩
  refine ⟨endpoint (f d) a ∘ f,posCopy_comp le_rfl v sub k,endpoint_eq,?_⟩
  intro x i
  rcases (top _ i).lt_or_eq with e|rfl
  · rw [Function.comp_apply,endpoint_fix ((low _ i e).trans_le up)]
    exact (low _ i e).le
  exact endpoint_eq.le

theorem CopyClass.force_base (reg : Reg Ω) (v : CopyClass a K) (s : Separates a Set.univ)
    (free : ∀ F, ∃ f, K F f) (u : ∃ d, HoldsUp a K d) : HoldsUp a K a := by
  let A := {d | HoldsUp a K d}
  let d := wellFounded_lt.min A u
  have t : HoldsUp a K d := wellFounded_lt.min_mem A u
  have lower (x) (l : x < d) : ¬HoldsUp a K x :=
    fun h => wellFounded_lt.not_lt_min A h l
  have split := v.first_split free t lower
  rcases lt_trichotomy a d with ad|ad|ad
  · have step := cov_step reg d
    have h : Fact [a,d,run reg d 1] 1 := by
      apply (triple_iff ad step.1).mpr
      intro F _ low
      obtain ⟨f,k,b,c⟩ := split F
      obtain ⟨g,w,e,z⟩ := s.reset (v.positive k)
        (fun _ i => le_of_not_gt (fun q => step.2 q (low _ i))) b c
      exact ⟨g,w,e,fun _ i => (z _ i).trans_lt (ad.trans step.1)⟩
    obtain ⟨f,k,b,c⟩ := split {a,d,run reg d 1}
    have r := (v.positive k).2.2 [a,d,run reg d 1] 1 (by simp) h
    have t := s.below (fun _ _ => trivial) r (by simp)
      ⟨f a,by simp,c _ (by simp) ad⟩ (f d) (by simp)
    exact (b.not_gt t).elim
  · exact (congrArg (HoldsUp a K) ad).mpr t
  obtain ⟨f,k,b,_⟩ := split {d}
  exact (b.not_gt (((v.positive k).2.1 _ (by simp) ad).trans_lt ad)).elim

theorem CopyClass.one_point (reg : Reg Ω) (v : CopyClass a K)
    (s : Separates a Set.univ) (move : ∀ F, ∃ f, K F f ∧ f a < a) :
    ∀ F, ∃ f, K F f ∧ ∀ x ∈ F, f x < a := by
  by_contra! bad
  obtain ⟨F,h⟩ := bad
  have free (G) : ∃ f, K G f := (move G).imp fun _ j => j.1
  have ne : F.Nonempty := by
    obtain ⟨f,k⟩ := free F
    obtain ⟨x,i,_⟩ := h f k
    exact ⟨x,i⟩
  have held : HoldsUp a K (F.max' ne) := by
    refine ⟨F,F.max'_mem ne,?_⟩
    intro f k
    obtain ⟨x,i,b⟩ := h f k
    rcases (F.le_max' x i).lt_or_eq with e|e
    · exact b.trans ((v.positive k).1 _ i _ (F.max'_mem ne) e).le
    rwa [← e]
  obtain ⟨G,_,k⟩ := v.force_base reg s free ⟨_,held⟩
  obtain ⟨f,t,m⟩ := move G
  exact m.not_ge (k _ t)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.reset
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CopyClass.force_base
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CopyClass.one_point

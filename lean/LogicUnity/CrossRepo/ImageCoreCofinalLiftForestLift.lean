import LogicUnity.CrossRepo.ImageCoreCofinalLiftForestDiagrams

/-!
# High signed lifting for arbitrary ordered forests

The free vertices may branch and have arbitrarily many roots.
The resulting lift also meets all finite positive parameter tests
and has no internal pair producing a triple at the core.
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

variable {P : Ω → Ω → Prop}

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem ForestDiagram.clearLift (k : ForestDiagram G P) (high : ∀ x ∈ G, D ≤ x) :
    ClearLift D G := by
  intro F low b v
  obtain ⟨a,da,ba,scr⟩ := ((least_blocks reg).stopped reg).screen v low
  obtain ⟨g,s⟩ := k.forest.supply reg low da
  obtain ⟨f,c,t⟩ := k.embed reg s high
  have clear : Clear D (G.image f) := by
    intro x i y _ h
    obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨r,l,w⟩ := leastPosCoreI_isLimit reg (triple_shape h).2
    exact ((t _ j).1.triple_covBy h).2 l w
  obtain ⟨h,u,m,w,z⟩ := clear_of_tests reg scr da high c
    (fun _ i => ⟨(t _ i).2.1,(t _ i).2.2.1⟩) (fun _ i => (t _ i).2.2.2) clear
  exact ⟨h,u,m,fun _ i => ⟨ba.trans_lt (w _ i).1,(w _ i).2⟩,z⟩

theorem ForestDiagram.signed (k : ForestDiagram G P) (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,v,u⟩ := (k.clearLift reg high).lift ∅ (by simp) b bd
  exact ⟨f,⟨v.1,fun x _ q => ((botI_le reg x).not_gt q).elim,v.2.2⟩,u⟩

theorem ForestDiagram.no_loss (k : ForestDiagram G P) : ¬ HighLoss D F G := by
  intro t
  exact (k.clearLift reg t.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) t

/-- A roof over a separated initial segment with no nontrivial triple
from its complement accepts every strict reaching head in the complement. -/
theorem pin_of_blank (s : Separates d Set.univ) (da : d ≤ a) (ab : a < b) (e : b ⋖ c)
    (t : Reach a b) (u : ∀ x, d ≤ x → ∀ y, ¬ Fact [x,y,b] 1) : Pin a b := by
  classical
  refine ⟨_,(triple_iff ab e.1).mpr ?_⟩
  intro F _ hb
  have v (x) (i : x ∈ F) : x ≤ b := le_of_not_gt fun l => e.2 l (hb x i)
  have lt (x) (i : x ∈ F.erase b) : x < b :=
    (v _ (Finset.mem_erase.mp i).2).lt_of_ne (Finset.mem_erase.mp i).1
  obtain ⟨g,k,w⟩ := t.2 _ lt
  let f (x) := if x = b then a else g x
  have at_b : f b = a := if_pos rfl
  have below (x) (i : x ∈ F) (l : x < b) : f x < a := by
    rw [show f x = g x from if_neg l.ne]
    exact w _ (Finset.mem_erase.mpr ⟨l.ne,i⟩)
  have fix (x) (i : x ∈ F) (l : x < a) : f x = x :=
    (show f x = g x from if_neg (l.trans ab).ne).trans
      (k.2.1 _ (Finset.mem_erase.mpr ⟨(l.trans ab).ne,i⟩) l)
  have mono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y := by
    intro x hx y hy xy
    have xb := xy.trans_le (v _ hy)
    rcases (v _ hy).lt_or_eq with yb|rfl
    · simp only [f,if_neg xb.ne,if_neg yb.ne]
      exact k.1 _ (Finset.mem_erase.mpr ⟨xb.ne,hx⟩) _
        (Finset.mem_erase.mpr ⟨yb.ne,hy⟩) xy
    exact (below x hx xb).trans_eq at_b.symm
  refine ⟨f,⟨mono,fix,?_⟩,at_b,?_⟩
  · intro zs l mem h
    obtain ⟨top,edge⟩ := top_exists h
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp edge
    have last : top ∈ ys ++ [top] := by simp
    rcases (v _ (mem _ last)).lt_or_eq with m|m
    · have away (x) (i : x ∈ ys ++ [top]) : x ≠ b := by
        rcases List.mem_append.mp i with j|j
        · exact ((before_last h _ j).trans m).ne
        exact ((List.mem_singleton.mp j).trans_lt m).ne
      rw [List.map_congr_left (g:=g) (fun x i => if_neg (away x i))]
      exact k.2.2 _ _ (fun x i => Finset.mem_erase.mpr ⟨away x i,mem _ i⟩) h
    subst top
    rcases lt_or_ge (ys ++ [b]).length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        ((shape_map_iff_of_strictMonoOn mono mem).mp (fact_shape h))
    have low : (ys ++ [b])[0]'(by omega) < d := lt_of_not_ge fun ge =>
      u _ ge _ (pivot_triple h n List.getLast?_concat)
    have small (x) (i : x ∈ ys) : x < d := s.below (fun _ _ => trivial) h n
      ⟨_,List.getElem_mem _,low⟩ _ (by simpa)
    have eq : ys.map f = ys :=
      (List.map_congr_left (g:=id) (fun x j => fix _ (mem _ (List.mem_append_left _ j))
        ((small _ j).trans_le da))).trans (List.map_id _)
    rw [List.map_append,eq,List.map_singleton,at_b]
    exact (s.terminal small (da.trans ab.le) trivial da trivial).mp h
  intro x hx
  rcases (v _ hx).lt_or_eq with xb|rfl
  · exact (below _ hx xb).trans (ab.trans e.1)
  exact at_b.trans_lt (ab.trans e.1)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ForestDiagram.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ForestDiagram.no_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pin_of_blank


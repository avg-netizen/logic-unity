import LogicUnity.CrossRepo.ImageCoreCofinalLiftReducedTests

/-!
# The signed normal form of a generated short diagram

A free vertex is exactly a point with no incoming triple from the
full upper interval. At an edge, every head other than D is read off
from the strict reach forest on the free vertices. A pivot which is
also a marked roof has D as its unique head. Consecutive marked
edges are the only obstruction to the forest description.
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

variable {reg : Reg Ω}

theorem Generated.blank (u : Generated reg d G) (i : x ∈ G) :
    Free G x ↔ BlankAt d x := by
  constructor
  · intro k
    rcases (u.high _ i).eq_or_lt with e|e
    · intro a h b t
      exact (h.trans (triple_shape t).1.le).not_gt ((triple_shape t).2.trans_eq e.symm)
    rcases u.step _ i e with v|⟨a,j,b,l,w⟩
    · exact v.2.2
    exact (k _ l ⟨_,j,w⟩).elim
  rintro t a _ ⟨b,j,w⟩
  exact t _ (u.high _ j) _ w

theorem ShortEdges.free_head (s : ShortEdges G)
    (i : x ∈ G) (p : Pin x y) : Free G x := by
  rintro a j ⟨b,m,h⟩
  exact p.no_prev _ (s _ m _ j _ i h)

theorem Generated.edge_start (u : Generated reg d G) (i : x ∈ G)
    (dx : d < x) (v : Free G x) :
    stepUp reg x ∈ G ∧ Fact [d,x,stepUp reg x] 1 := by
  rcases u.step _ i dx with k|⟨a,j,b,l,w⟩
  · exact ⟨k.2.1,k.1.at_succ (cov_step reg _)⟩
  exact (v _ l ⟨_,j,w⟩).elim

theorem sparse_cap (s : Sparse d) (reg : Reg Ω) : Cap reg 0 d := by
  rintro y ⟨_,m,h⟩
  exact (s.triple_covBy h).2 (cov_step reg _).1 m

theorem Generated.forest_rule (u : Generated reg d G) (s : ShortEdges G)
    (sep : Separates d Set.univ) (sp : Sparse d) (i : x ∈ G)
    (j : y ∈ G) (l : z ∈ G) (e : Edge G y z) (xy : x < y) :
    Fact [x,y,z] 1 ↔ x = d ∨ (Free G x ∧ Free G y ∧ Reach x y) := by
  constructor
  · intro h
    rcases (u.high _ i).eq_or_lt with a|a
    · exact .inl a.symm
    have p : Pin x y := ⟨_,h⟩
    refine .inr ⟨s.free_head i p,?_,p.reach⟩
    intro b k v
    exact p.no_sparse_roof a sp _ (u.mark s k j v)
  rintro (rfl|⟨_,w,t⟩)
  · exact u.mark s j l e
  have cov := s _ u.root _ j _ l (u.mark s j l e)
  exact (pin_of_blank sep (u.high _ i) xy cov t ((u.blank j).mp w)).at_succ cov

theorem Generated.forest_iff (u : Generated reg d G) (s : ShortEdges G)
    (sep : Separates d Set.univ) (sp : Sparse d) :
    (∃ P, ForestDiagram G P) ↔ ∀ x ∈ G, ¬Continues G x := by
  constructor
  · rintro ⟨P,k⟩ x i ⟨y,j,e,z,l,h⟩
    exact (k.pred j l h).1 |> mem_vertices.mp |>.2 x i e
  intro no
  refine ⟨Desc,desc_forest _,s.near,?_,?_⟩
  · intro x i y j z l t
    exact ⟨s.free_head i (show Pin x y from ⟨_,t⟩),fun a m h =>
      no _ m ⟨y,j,h,z,l,x,i,t⟩⟩
  intro x i y j z l a v h
  refine ⟨fun k => ⟨a,triple k⟩,fun r => ?_⟩
  exact (u.forest_rule s sep sp i j l h a).mpr
    (.inr ⟨v,fun p m q => no _ m ⟨y,j,q,z,l,h⟩,r.2⟩)

variable (reg)
local notation "D" => leastPosCoreI reg

theorem Generated.repeat_of_failure (u : Generated reg D G) (s : ShortEdges G)
    (h : ¬ClearLift D G) : ∃ x ∈ G, Continues G x := by
  by_contra! n
  obtain ⟨_,t⟩ := (u.forest_iff s (separates_D reg)
    (sparse_of_stopped ((least_blocks reg).stopped reg))).mpr n
  exact h (t.clearLift reg u.high)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.forest_rule
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.forest_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.repeat_of_failure

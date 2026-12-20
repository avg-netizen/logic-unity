import LogicUnity.CrossRepo.ImageCoreCofinalLiftForestLift

/-!
# Blank pivots give exact signed copies

If all roofs are immediate successors and no pivot itself terminates
a triple from the high interval, strict reach describes the full
signed diagram on free vertices. In particular the no-contact case
allows all such diagrams whose pivots are pinned by D.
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


def Desc (x y : Ω) := x < y ∧ Reach x y

theorem desc_forest (G : Finset Ω) : Forest G Desc :=
  ⟨fun _ _ _ _ h => h.1,fun _ _ _ _ _ _ h k => ⟨h.1.trans k.1,h.2.trans k.2⟩,
    fun _ _ _ _ _ _ u v h => ⟨u,h.2.trim u.le v.le⟩⟩

def ShortEdges (G : Finset Ω) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → y ⋖ z

def BlankAt (d y : Ω) : Prop := ∀ x, d ≤ x → ∀ z, ¬ Fact [x,z,y] 1

def BlankPivots (d : Ω) (G : Finset Ω) : Prop :=
  ∀ y ∈ G, ∀ z ∈ G, Edge G y z → BlankAt d y

theorem ShortEdges.near (t : ShortEdges G) : Near G :=
  fun _ i _ j _ k h _ _ l => le_of_not_gt fun u => (t _ i _ j _ k h).2 l u

theorem ShortEdges.of_sparse (t : ∀ x ∈ G, Sparse x) : ShortEdges G :=
  fun _ i _ _ _ _ h => (t _ i).triple_covBy h

theorem BlankPivots.diagram (s : Separates d Set.univ)
    (u : ∀ x ∈ G, d ≤ x) (t : ShortEdges G) (k : BlankPivots d G) :
    ForestDiagram G Desc := by
  refine ⟨desc_forest _,t.near,?_,?_⟩
  · intro x i y j z l h
    constructor
    · rintro a p ⟨b,q,w⟩
      exact no_triple_succ (t _ q _ p _ i w) _ _ h
    rintro a p ⟨b,q,w⟩
    exact k _ j _ l ⟨_,i,h⟩ b (u b q) a w
  intro x i y j z l xy _ v
  refine ⟨fun h => ⟨xy,triple h⟩,?_⟩
  intro w
  have r := k _ j _ l v
  obtain ⟨p,m,h⟩ := v
  have e := t _ m _ j _ l h
  exact (pin_of_blank s (u _ i) xy e w.2 r).at_succ e

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem blank_iff_pin (w : ¬Contact D) (v : D < y) :
    BlankAt D y ↔ Pin D y :=
  (pin_iff_no_triple reg ((least_blocks reg).stopped reg) (mt (mark_two_iff_contact reg).mp w)
    v ⟨v.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩).symm

theorem blank_iff_low_heads (w : ¬Contact D) (u : ∀ x ∈ G, D ≤ x) :
    BlankPivots D G ↔
      ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → x = D ∨ Pin D x := by
  constructor
  · intro k x i y j z l h
    rcases (u x i).eq_or_lt with e|e
    · exact Or.inl e.symm
    have p := (blank_iff_pin reg w (e.trans (triple_shape h).1)).mp (k _ j _ l ⟨_,i,h⟩)
    exact Or.inr (p.ancestor e (triple h))
  rintro k y j z l ⟨x,i,h⟩
  have p : Pin x y := ⟨_,h⟩
  apply (blank_iff_pin reg w ((u _ i).trans_lt p.lt)).mpr
  rcases k _ i _ j _ l h with e|e
  · rwa [← e]
  exact e.trans p

theorem blank_clear (high : ∀ x ∈ G, D ≤ x) (t : ShortEdges G) (k : BlankPivots D G) :
    ClearLift D G :=
  (k.diagram (separates_D reg) high t).clearLift reg high

theorem loss_long_or_nested (v : HighLoss D F G) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, Fact [x,y,z] 1 ∧
      (¬ y ⋖ z ∨ ∃ u, D ≤ u ∧ ∃ p, Fact [u,p,y] 1) := by
  by_contra! h
  have short : ShortEdges G := by
    intro x i y j z l m
    exact (h _ i _ j _ l m).1
  have k : BlankPivots D G := by
    rintro y j z l ⟨x,i,m⟩
    exact (h _ i _ j _ l m).2
  exact (k.diagram (separates_D reg) v.2.1 short).no_loss reg v

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BlankPivots.diagram
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.blank_iff_low_heads
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.blank_clear
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_long_or_nested

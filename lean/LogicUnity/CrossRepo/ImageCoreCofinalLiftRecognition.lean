import LogicUnity.CrossRepo.ImageCoreCofinalLiftBlankPivots

/-!
# Recognizing signed forests from the finite diagram alone

Extend each head's relation down to every intervening label before its
last pivot. These spans form the least possible ordered forest whenever
one exists. The recognition test needs only triples on the input.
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

def Fires (G : Finset Ω) (x y : Ω) := ∃ z ∈ G, Fact [x,y,z] 1

def Span (G : Finset Ω) (x y : Ω) :=
  x < y ∧ ∃ v ∈ G, y ≤ v ∧ Fires G x v

structure RegularEdges (G : Finset Ω) : Prop where
  near : Near G
  first : ∀ x ∈ G, ∀ y ∈ G, Fires G x y → Free G x ∧ Free G y
  fill : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Span G x y → Edge G y z → Fact [x,y,z] 1
  extend : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Span G x y → Fires G y z → Fires G x z

theorem Fires.lt (t : Fires G x y) : x < y := by
  obtain ⟨_,_,h⟩ := t
  exact (triple_shape h).1

theorem Fires.span (t : Fires G x y) (j : y ∈ G) : Span G x y := ⟨t.lt,y,j,le_rfl,t⟩

theorem ForestDiagram.span (t : ForestDiagram G P)
    (i : x ∈ G) (j : y ∈ vertices G) (k : Span G x y) :
    x ∈ vertices G ∧ P x y := by
  obtain ⟨xy,v,m,e,z,u,h⟩ := k
  obtain ⟨a,b⟩ := t.first _ i _ m _ u h
  have q := mem_vertices.mpr ⟨i,a⟩
  have p := (t.rel _ i _ m _ u (xy.trans_le e) a ⟨_,i,h⟩).mp h
  refine ⟨q,?_⟩
  rcases e.eq_or_lt with w|w
  · rwa [w]
  exact t.forest.contig _ q _ j _ (mem_vertices.mpr ⟨m,b⟩) xy w p

theorem ForestDiagram.regular (t : ForestDiagram G P) : RegularEdges G := by
  have first (i) (m : i ∈ G) (j) (n : j ∈ G) (v : Fires G i j) : Free G i ∧ Free G j := by
    obtain ⟨_,w,h⟩ := v
    exact t.first _ m _ n _ w h
  refine ⟨t.near,first,?_,?_⟩
  · intro i m j n k o h e
    obtain ⟨q,r⟩ := t.span m (t.pred n o e).1 h
    exact (t.rel _ m _ n _ o h.1 (mem_vertices.mp q).2 e).mpr r
  intro i m j n k o h f
  obtain ⟨a,b⟩ := first _ n _ o f
  have v := mem_vertices.mpr ⟨n,a⟩
  obtain ⟨q,r⟩ := t.span m v h
  obtain ⟨z,u,h'⟩ := f
  have e : Edge G k z := ⟨j,n,h'⟩
  have jk := (triple_shape h').1
  have p := (t.rel _ n _ o _ u jk a e).mp h'
  exact ⟨z,u,(t.rel _ m _ o _ u (h.1.trans jk) (mem_vertices.mp q).2 e).mpr
    (t.forest.trans _ q _ v _ (mem_vertices.mpr ⟨o,b⟩) r p)⟩

theorem RegularEdges.forest (t : RegularEdges G) : Forest G (Span G) := by
  refine ⟨fun _ _ _ _ k => k.1,?_,?_⟩
  · rintro i m j n k _ h ⟨jk,v,u,kv,w⟩
    exact ⟨h.1.trans jk,v,u,kv,t.extend _ m _ n _ u h w⟩
  rintro _ _ _ _ _ _ ij jk ⟨_,v,u,kv,w⟩
  exact ⟨ij,v,u,jk.le.trans kv,w⟩

theorem RegularEdges.diagram (t : RegularEdges G) : ForestDiagram G (Span G) := by
  refine ⟨t.forest.subset (fun _ m => (mem_vertices.mp m).1),t.near,
    fun _ i _ j _ l h => t.first _ i _ j ⟨_,l,h⟩,?_⟩
  intro x i y j z l _ _ e
  exact ⟨fun h => (show Fires G x y from ⟨_,l,h⟩).span j,fun h => t.fill _ i _ j _ l h e⟩

theorem regular_iff_forest : RegularEdges G ↔ ∃ P, ForestDiagram G P :=
  ⟨fun h => ⟨_,h.diagram⟩,fun ⟨_,h⟩ => h.regular⟩

theorem ShortEdges.extend (t : ShortEdges G) (j : y ∈ G) (k : z ∈ G)
    (h : Span G x y) (w : Fires G y z) : Fires G x z ∨ ∃ v ∈ G, z < v ∧ Fires G x v := by
  obtain ⟨xy,v,u,yv,e⟩ := h
  rcases lt_or_ge z v with l|l
  · exact Or.inr ⟨v,u,l,e⟩
  obtain ⟨p,_,m⟩ := e
  obtain ⟨q,r,n⟩ := w
  have a : Pin x v := ⟨_,m⟩
  have b : Pin y z := ⟨_,n⟩
  exact Or.inl ⟨_,r,(a.interlace b xy yv l).2.at_succ (t _ j _ k _ r n)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ForestDiagram.regular
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RegularEdges.diagram
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.regular_iff_forest

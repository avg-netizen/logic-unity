import LogicUnity.CrossRepo.ImageCoreCofinalLiftSegmentLift

/-!
# Detecting a width loss from the actual successor lengths

A vertex needs room for its own segment and for every used upper
gap of an outgoing triple. Take the smallest weight meeting those
demands. A missing edge in the resulting reach forest is witnessed
by an explicit earlier or outgoing gap of at least the missing size,
unless even the immediate edge fails.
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


variable {reg : Reg Ω} {B : Ω → Ω} {i w : Ω → ℕ}

def UsesLength (G : Finset Ω) (B : Ω → Ω) (x z : Ω) :=
  B z = x ∨ ∃ p ∈ G, Fact [x,p,z] 1

def DropAt (G : Finset Ω) (B : Ω → Ω) (i : Ω → ℕ) (x y z : Ω) :=
  B x = x ∧ B y = y ∧ B z = y ∧ Desc x y ∧ y < z ∧ ¬ Fact [x,y,z] 1 ∧
    (i z ≤ 1 ∨ ∃ u ∈ G, UsesLength G B x u ∧ i z ≤ i u)

theorem length_weights (G : Finset Ω) (B : Ω → Ω) (i : Ω → ℕ) :
    ∃ w : Ω → ℕ, (∀ x, ∀ z ∈ G, UsesLength G B x z → i z ≤ w x + 1) ∧
      ∀ x m, m ≤ w x + 1 → 1 < m → ∃ z ∈ G, UsesLength G B x z ∧ m ≤ i z := by
  classical
  let H x := G.filter (UsesLength G B x)
  let S x := insert 1 ((H x).image i)
  have ne (x) : (S x).Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let v x := (S x).max' (ne x)
  have pos (x) : 1 ≤ v x := (S x).le_max' _ (Finset.mem_insert_self _ _)
  refine ⟨fun x => v x - 1,?_,?_⟩
  · intro x z j h
    have u : i z ≤ v x := (S x).le_max' _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem i (Finset.mem_filter.mpr ⟨j,h⟩)))
    change i z ≤ (v x - 1) + 1
    omega
  intro x m l r
  change m ≤ (v x - 1) + 1 at l
  have p := pos x
  have q : v x ∈ S x := (S x).max'_mem _
  have t : v x ∈ (H x).image i := (Finset.mem_insert.mp q).resolve_left (by omega)
  obtain ⟨z,j,e⟩ := Finset.mem_image.mp t
  exact ⟨z,(Finset.mem_filter.mp j).1,(Finset.mem_filter.mp j).2,by omega⟩

theorem Segments.forest_iff (s : Segments reg G n B i) :
    (∃ w, SegmentForest reg G n B i w Desc) ↔
      (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → B y = y ∧ B z = y) ∧
      ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, ¬DropAt G B i x y z := by
  constructor
  · rintro ⟨w,t⟩
    constructor
    · intro x j y k z h u
      have v := (t.row _ j _ k _ h (triple_shape u).1 (triple_shape u).2).mp u
      exact ⟨v.2.1,v.2.2.2.1⟩
    rintro x j y k z h ⟨u,v,e,l,r,q,m⟩
    apply q
    apply (t.row _ j _ k _ h l.1 r).mpr
    refine ⟨u,v,l,e,?_⟩
    rcases m with m|⟨p,pj,a,b⟩
    · omega
    apply b.trans
    rcases a with a|⟨o,oj,b⟩
    · exact a ▸ t.bound _ pj
    exact ((t.row _ j _ oj _ pj (triple_shape b).1 (triple_shape b).2).mp b).2.2.2.2
  rintro ⟨closed,no⟩
  obtain ⟨w,len,force⟩ := length_weights G B i
  refine ⟨w,s,desc_forest _,fun _ j => len _ _ j (.inl rfl),?_⟩
  intro x j y k z h xy yz
  constructor
  · intro t
    have v := closed _ j _ k _ h t
    exact ⟨s.head j (show Pin x y from ⟨_,t⟩).no_prev,v.1,⟨xy,(show Pin x y from ⟨_,t⟩).reach⟩,v.2,
      len _ _ h (.inr ⟨_,k,t⟩)⟩
  rintro ⟨u,v,l,e,m⟩
  by_contra q
  exact no _ j _ k _ h ⟨u,v,e,l,yz,q,or_iff_not_imp_left.mpr
    (fun r => force _ _ m (lt_of_not_ge r))⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.length_weights
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Segments.forest_iff

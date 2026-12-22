import LogicUnity.CrossRepo.JointPinsWellorderDemandHoles

/-!
# Comparison for a countable family with finitely many unrestricted positions
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
variable {r : X → ℕ}

theorem put_over (K : Finset X) (y : Height z X) :
    ∃ F, ∃ a, K ⊆ F ∧ (R).put F a = y := by
  obtain ⟨F,a,rfl⟩ := (R).full y
  exact ⟨F ∪ K,_,Finset.subset_union_right,(R).move Finset.subset_union_left a⟩

section
variable [WellFoundedLT X] [Countable X]

theorem keep_respect (s : Available z T a) (t : Available z T b) (u : K ⊆ F) (v : K ⊆ G)
    (p : Outside z K r ((R).put F a)) (q : Outside z K r ((R).put G b))
    (l : (R).put F a < (R).put G b) :
    keep z K r T F a < keep z K r T G b := by
  obtain ⟨i,h⟩ := insertions_exist (show F ⊆ F ∪ G from Finset.subset_union_left)
  obtain ⟨j,g⟩ := insertions_exist (show G ⊆ F ∪ G from Finset.subset_union_right)
  rw [← put_word z h,← put_word z g,put_lt] at l
  rw [← keep_word z h u p s,← keep_word z g v q t]
  exact walk_strict z (fun _ _ w => pos_mono K w) (s _) (t _)
    (outside_admits z (u.trans h.sub) (outside_word z h p))
    (outside_admits z (v.trans g.sub) (outside_word z g q)) l

theorem keep_realize {I : Type*} [Countable I] (y : I → Height z X)
    (h : ∀ i, Outside z K r (y i)) :
    ∃ f : I → O, ∀ i j, y i < y j → f i < f j := by
  choose F a u e using fun i => put_over z K (y i)
  let S := ⋃ i, Set.range fun w => routeAt w (a i)
  have s : S.Countable := Set.countable_iUnion fun _ => Set.countable_range _
  let T : SmallSet O := ⟨S,s⟩
  have p (i) : Outside z K r ((R).put (F i) (a i)) := by rw [e]; exact h _
  have t (i) : Available z T (a i) := fun w => Set.mem_iUnion.mpr ⟨i,w,rfl⟩
  exact ⟨fun i => keep z K r T (F i) (a i),fun i j l =>
    keep_respect z (t i) (t j) (u i) (u j) (p i) (p j) (by rwa [e,e])⟩
end

variable [WellFoundedLT X]

def CappedOff (K : Finset X) (ρ : X → O) (a : Height z X) :=
  ∀ c ∉ K, need z a c ≤ ρ c

theorem keep_on {I : Type*} [Countable I] (y : I → Height z X)
    (h : ∀ i, CappedOff z K ρ (y i)) :
    ∃ f : I → O, ∀ i j, y i < y j → f i < f j := by
  classical
  choose r g using fun c => orbit_cofinal z (ρ c)
  obtain ⟨S,s,a,e⟩ := countable_support z y
  letI := s.to_subtype
  have t (i) : Outside z (K.subtype (· ∈ S)) (r ∘ (OrderEmbedding.subtype (· ∈ S))) (a i) := by
    intro c l
    rw [← need_push z (OrderEmbedding.subtype (· ∈ S)),e]
    exact (h i c.val (by simpa using l)).trans (g _).le
  obtain ⟨f,w⟩ := keep_realize z a t
  refine ⟨f,fun i j l => w i j ((height_push z (OrderEmbedding.subtype (· ∈ S))).lt_iff_lt.mp ?_)⟩
  rwa [e,e]

theorem order_off (K : Finset X) (ρ : X → O) :
    WellFoundedLT {a : Height z X // CappedOff z K ρ a} := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨y,h⟩
  obtain ⟨f,t⟩ := keep_on z (fun i => (y i).val) (fun i => (y i).prop)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α:=O))).false ⟨f,fun i => t _ _ (h i)⟩

#print axioms put_over
#print axioms keep_respect
#print axioms keep_realize
#print axioms keep_on
#print axioms order_off

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

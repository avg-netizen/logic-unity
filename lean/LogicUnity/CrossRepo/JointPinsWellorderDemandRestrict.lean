import LogicUnity.CrossRepo.JointPinsWellorderDemandCompare
import LogicUnity.CrossRepo.JointPinsWellorderDirectPrefix

/-!
# Preserving demand profiles on arbitrary suborders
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

theorem need_push (e : X ↪o Y) (a : Height z X) (x : X) :
    need z ((heights z).push e a) (e x) = need z a x := by
  obtain ⟨F,i,rfl⟩ := (R).full a
  rw [Insertion.push_put,need_put,need_put,profile,profile,pos_map]
  have t : e x ∈ F.map e.toEmbedding ↔ x ∈ F := by simp [Finset.mem_map]
  simp only [t]

theorem need_off (e : X ↪o Y) (a : Height z X) {y : Y} (p : y ∉ Set.range e) :
    need z ((heights z).push e a) y = origin := by
  obtain ⟨F,i,rfl⟩ := (R).full a
  rw [Insertion.push_put]
  apply need_outside
  intro m
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp m
  exact p ⟨x,rfl⟩

theorem countable_support {I : Type*} [Countable I] (y : I → Height z X) :
    ∃ S : Set X, S.Countable ∧
      ∃ a : I → Height z S, ∀ i, (heights z).push (OrderEmbedding.subtype (· ∈ S)) (a i) = y i := by
  classical
  choose F d p using fun i => (R).full (y i)
  let S := ⋃ i, (↑(F i) : Set X)
  have u (i) : ∀ b ∈ F i, b ∈ S := fun _ l => Set.mem_iUnion.mpr ⟨i,l⟩
  refine ⟨S,Set.countable_iUnion fun i => (F i).countable_toSet,
    fun i => (ordinals z S).put ((F i).subtype (· ∈ S)) (d i),fun i => ?_⟩
  rw [Insertion.push_put,show ((F i).subtype (· ∈ S)).map
    (OrderEmbedding.subtype (· ∈ S)).toEmbedding = F i from Finset.subtype_map_of_mem (u i)]
  exact p i

variable [WellFoundedLT X]

theorem realize_on {I : Type*} [Countable I] (y : I → Height z X)
    (h : ∀ i, need z (y i) ≤ ρ) :
    ∃ f : I → O, ∀ i j, y i < y j → f i < f j := by
  obtain ⟨S,s,a,e⟩ := countable_support z y
  letI := s.to_subtype
  have t (i) : need z (a i) ≤ ρ ∘ (OrderEmbedding.subtype (· ∈ S)) := by
    intro c
    rw [← need_push z (OrderEmbedding.subtype (· ∈ S)),e]
    exact h i _
  obtain ⟨f,w⟩ := realize z a t
  refine ⟨f,fun i j l => w i j ((height_push z (OrderEmbedding.subtype (· ∈ S))).lt_iff_lt.mp ?_)⟩
  rwa [e,e]

#print axioms need_push
#print axioms need_off
#print axioms countable_support
#print axioms realize_on

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

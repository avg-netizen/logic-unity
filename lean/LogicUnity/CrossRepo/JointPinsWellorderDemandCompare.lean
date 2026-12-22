import LogicUnity.CrossRepo.JointPinsWellorderDemandProfile

/-!
# Reconstructing comparisons of a countable family with pointwise bounds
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
variable [WellFoundedLT X] [Countable X]

def Available (T : SmallSet O) (a : O) := ∀ w, routeAt w a ∈ T.val

omit [WellFoundedLT X] [Countable X] in
theorem fits_word (l : Insertions F G w) (t : FitsAt z ρ F a) :
    FitsAt z ρ G (routeAt w a) := by
  induction l with
  | nil => exact t
  | next _ m ih => exact (fits_move z m).mpr ih

theorem value_word (l : Insertions F G w) (t : FitsAt z ρ F a) (s : Available z T a) :
    value z ρ T G (routeAt w a) = value z ρ T F a := by
  induction l with
  | nil => rfl
  | next v m ih => exact (splice z m (s _) (fits_word z v t)).trans ih

theorem respect (s : Available z T a) (t : Available z T b) (p : FitsAt z ρ F a)
    (q : FitsAt z ρ G b) (l : (R).put F a < (R).put G b) :
    value z ρ T F a < value z ρ T G b := by
  obtain ⟨v,r⟩ := insertions_exist (show F ⊆ F ∪ G from Finset.subset_union_left)
  obtain ⟨w,u⟩ := insertions_exist (show G ⊆ F ∪ G from Finset.subset_union_right)
  rw [← put_word z r,← put_word z u,put_lt] at l
  rw [← value_word z r p s,← value_word z u q t]
  exact strict z _ (s _) (t _) (fits_word z r p) (fits_word z u q) l

theorem realize {I : Type*} [Countable I] (y : I → Height z X)
    (h : ∀ i, need z (y i) ≤ ρ) :
    ∃ f : I → O, ∀ i j, y i < y j → f i < f j := by
  choose F a e using fun i => (R).full (y i)
  let S := ⋃ i, Set.range fun w => routeAt w (a i)
  have s : S.Countable := Set.countable_iUnion fun _ => Set.countable_range _
  let T : SmallSet O := ⟨S,s⟩
  have p (i) : FitsAt z ρ (F i) (a i) := (need_iff z _ _ _).mp (by rw [e]; exact h _)
  have t (i) : Available z T (a i) := fun w => Set.mem_iUnion.mpr ⟨i,w,rfl⟩
  exact ⟨fun i => value z ρ T (F i) (a i),fun i j l =>
    respect z (t i) (t j) (p i) (p j) (by rwa [e,e])⟩

#print axioms fits_word
#print axioms value_word
#print axioms respect
#print axioms realize

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

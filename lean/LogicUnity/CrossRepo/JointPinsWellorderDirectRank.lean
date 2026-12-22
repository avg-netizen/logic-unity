import LogicUnity.CrossRepo.JointPinsWellorderDirectElementary
import LogicUnity.CrossRepo.JointPinsWellorderIterateTransitive
import LogicUnity.CrossRepo.JointPinsRankReindexWords

/-!
# The finite-support iteration of the full membership structure
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

noncomputable def objects : Insertion (Space o) where
  jump i := (D i).val.val
  diamond h x := congrFun (Reindex.commute z h).symm x

noncomputable abbrev system (X : Type) [LinearOrder X] := (objects z).diagram X
abbrev Stage (X : Type) [LinearOrder X] := (system z X).Total

theorem strong (F G : Finset X) : Strong ((system z X).send F G) := by
  induction G using Finset.induction_on with
  | empty =>
    change Strong (fun x => ((objects z).grow ∅ (F,x)).2)
    simp only [Insertion.empty]
    exact fun _ _ => Iff.rfl
  | insert a G _ ih =>
    change Strong (fun x => ((objects z).diagram X).send F (insert a G) x)
    simp only [Insertion.action_eq]
    by_cases h : a ∈ G ∪ F
    · simp only [if_pos h]
      exact ih
    simp only [if_neg h]
    intro t v
    exact (ih t v).trans ((D (pos (G ∪ F) a)).prop t ((system z X).send F G ∘ v))

noncomputable def send (F G : Finset X) : RankEmbedding o :=
  Strong.embedding (strong z F G)

theorem compatible (X : Type) [LinearOrder X] :
    (system z X).Compatible (system z X) (fun _ => Mem) :=
  fun F G _ x y => propext (map_mem (send z F G) x y).symm

noncomputable instance structureStage (X : Type) [LinearOrder X] :
    membership.Structure (Stage z X) where
  funMap f _ := Empty.elim f
  RelMap r x := match r with
    | .member => (compatible z X).desc (x 0) (x 1)

theorem stage_mem (F : Finset X) (x y : Space o) :
    Mem ((system z X).put F x) ((system z X).put F y) ↔ Mem x y :=
  Iff.of_eq ((compatible z X).put F x y)

noncomputable def copy (F : Finset X) : Space o ↪[membership] Stage z X where
  toFun := (system z X).put F
  inj' := (system z X).injective (fun S T _ => (send z S T).injective) F
  map_fun' f _ := Empty.elim f
  map_rel' := by
    intro n r x
    cases r
    exact stage_mem z F (x 0) (x 1)

theorem coverage (X : Type) [LinearOrder X] : Covers (copy z (X:=X)) := by
  intro F t
  obtain ⟨G,x,rfl⟩ := (system z X).full t
  exact ⟨F ∪ G,_,send z F (F ∪ G),(system z X).move Finset.subset_union_right x,
    fun c => (system z X).move Finset.subset_union_left c⟩

noncomputable def place (F : Finset X) : Space o ↪ₑ[membership] Stage z X :=
  (coverage z X).elementary F

theorem place_eq (F : Finset X) (x : Space o) : place z F x = (system z X).put F x := rfl

theorem place_move (h : F ⊆ G) (x : Space o) : place z G (send z F G x) = place z F x :=
  (system z X).move h x

theorem place_full (x : Stage z X) : ∃ F y, place z F y = x :=
  (system z X).full x

theorem place_two (x y : Stage z X) : ∃ F u v, place z F u = x ∧ place z F v = y :=
  (system z X).together _ x y

#print axioms objects
#print axioms strong
#print axioms compatible
#print axioms stage_mem
#print axioms coverage
#print axioms place
#print axioms place_move
#print axioms place_full
#print axioms place_two

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

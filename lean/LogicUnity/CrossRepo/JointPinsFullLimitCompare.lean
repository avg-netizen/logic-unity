import LogicUnity.CrossRepo.JointPinsFullLimitUnion

/-!
# Exact comparison on finite unions

The comparison is independent of the chosen common enlargement.
Inserting any number of points leaves the predecessor class unchanged.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}


def Less (x y : State X) :=
  (grow z (x.1 ∪ y.1) x).2 < (grow z (x.1 ∪ y.1) y).2

def Sound (z : D.A) : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFounded (Less (X:=X) z)

theorem same_iff (G : Finset X) (h : x.1 = y.1) :
    (grow z G x).2 < (grow z G y).2 ↔ x.2 < y.2 := by
  rcases x with ⟨E,i⟩
  rcases y with ⟨F,j⟩
  change E = F at h
  subst F
  exact (mono z E G).lt_iff_lt

theorem common (l : x.1 ⊆ F) (r : y.1 ⊆ F) :
    Less z x y ↔ (grow z F x).2 < (grow z F y).2 := by
  let G := x.1 ∪ y.1
  have u : G ⊆ F := Finset.union_subset l r
  have m : (grow z G x).1 = (grow z G y).1 := by
    rw [support,support,Finset.union_eq_left.mpr (show x.1 ⊆ G from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show y.1 ⊆ G from Finset.subset_union_right)]
  have j := same_iff z F m
  rw [twice z u,twice z u] at j
  exact j.symm

theorem fiber (F : Finset X) (i j : ℕ) : Less z (F,i) (F,j) ↔ i < j := by
  rw [common z (F:=F) (Finset.Subset.refl _) (Finset.Subset.refl _)]
  exact (mono z F F).lt_iff_lt

theorem left (G : Finset X) (x y : State X) : Less z (grow z G x) y ↔ Less z x y := by
  let F := G ∪ (x.1 ∪ y.1)
  have h : G ⊆ F := Finset.subset_union_left
  have l : x.1 ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have r : y.1 ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  have k : (grow z G x).1 ⊆ F := by rw [support];exact Finset.union_subset h l
  rw [common z k r,twice z h,common z l r]

theorem right (G : Finset X) (x y : State X) : Less z x (grow z G y) ↔ Less z x y := by
  let F := G ∪ (x.1 ∪ y.1)
  have h : G ⊆ F := Finset.subset_union_left
  have l : x.1 ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have r : y.1 ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  have k : (grow z G y).1 ⊆ F := by rw [support];exact Finset.union_subset h r
  rw [common z l k,twice z h,common z l r]

theorem add_iff (a : X) (x y : State X) : Less z x (add z y a) ↔ Less z x y := by
  have e := right z (insert a ∅) x y
  rwa [insert_any,empty] at e

theorem trans (l : Less z x y) (r : Less z y t) : Less z x t := by
  let F := x.1 ∪ (y.1 ∪ t.1)
  have u : x.1 ⊆ F := Finset.subset_union_left
  have v : y.1 ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have w : t.1 ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  exact (common z u w).mpr (((common z u v).mp l).trans ((common z v w).mp r))

theorem refl_false (x : State X) : ¬Less z x x := lt_irrefl _

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.fiber
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.add_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.trans

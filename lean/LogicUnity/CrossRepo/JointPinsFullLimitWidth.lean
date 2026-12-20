import LogicUnity.CrossRepo.JointPinsFullLimitCare
import LogicUnity.CrossRepo.JointPinsFullLimitTwin

/-!
Bounded names and invariance of the essential set

A name is bounded if all its relevant positions lie in the finite
part. Extending a support keeps this condition unchanged.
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

variable {e d : X ↪o Y}

def Bounded (x : State X) := x.2 < ax x.1.card

theorem bounded_add (x : State X) (a : X) : Bounded z (add z x a) ↔ Bounded z x := by
  rcases x with ⟨F,n⟩
  by_cases h : a ∈ F
  · rw [present z h]
  have q := (increasing z (pos F a)).lt_iff_lt (a:=n) (b:=ax F.card)
  rw [base,skipAt,if_neg (limit_pos F a).not_gt] at q
  rw [fresh z h]
  change step z _ n < ax (insert a F).card ↔ _
  rw [Finset.card_insert_of_notMem h]
  exact q

theorem bounded_grow (F : Finset X) (x : State X) : Bounded z (grow z F x) ↔ Bounded z x := by
  induction F using Finset.induction_on with
  | empty => rw [empty]
  | insert a F _ ih => rw [insert_any,bounded_add,ih]

theorem bounded_map (e : X ↪o Y) (x : State X) : Bounded z (map e x) ↔ Bounded z x := by
  change x.2 < ax (x.1.map e.toEmbedding).card ↔ _
  rw [Finset.card_map]
  rfl

theorem active_sub (x : State X) : active z x ⊆ x.1 := Finset.filter_subset _ _

variable {z}

theorem Twin.active_eq (v : Twin z x y) : active z x = active z y := by
  have a := (twin_common z (F:=x.1 ∪ y.1) Finset.subset_union_left Finset.subset_union_right).mp v
  rw [←active_grow z (x.1 ∪ y.1) x,a,active_grow]

theorem Twin.bounded (v : Twin z x y) : Bounded z x ↔ Bounded z y := by
  have a := (twin_common z (F:=x.1 ∪ y.1) Finset.subset_union_left Finset.subset_union_right).mp v
  rw [←bounded_grow z (x.1 ∪ y.1) x,a,bounded_grow]

theorem map_eq_at (l : F.map e.toEmbedding = F.map d.toEmbedding) (h : a ∈ F) :
    e a = d a := by
  have m : d a ∈ F.map e.toEmbedding := by rw [l];exact Finset.mem_map.mpr ⟨a,h,rfl⟩
  by_contra t
  have q : pos (F.map e.toEmbedding) (d a) = pos (F.map e.toEmbedding) (e a) := by
    rw [pos_map,l,pos_map]
  rcases lt_or_gt_of_ne t with r|r
  · exact (pos_less (show e a ∈ F.map e.toEmbedding from Finset.mem_map.mpr ⟨a,h,rfl⟩) r).ne q.symm
  exact (pos_less m r).ne q

theorem Twin.agree (h : Twin z (map e x) (map d x)) :
    ∀ a ∈ active z x, e a = d a := by
  have l := h.active_eq
  rw [active_map,active_map] at l
  exact fun a ha => map_eq_at l ha

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bounded_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bounded_grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.bounded_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Twin.active_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Twin.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.map_eq_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Twin.agree

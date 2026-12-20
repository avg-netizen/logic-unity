import LogicUnity.CrossRepo.JointPinsWellorderHeightCriterion

/-!
# The sampled comparison criterion for arbitrary well-orders

An ordinal is safe exactly when order-valued functions into a
well-order of this type have well-founded sampled comparisons.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Terms

theorem safe_type (Y : Type (u+1)) [LinearOrder Y] [WellFoundedLT Y] :
    Safe z (typeLT Y) ↔ Preserves z Y := by
  constructor
  · intro h f x m
    let r := fun i => typein (α:=Y) (· < ·) ∘ f i
    have t : Descends z r x :=
      fun n => (m n).mono z fun _ _ e => (typein_lt_typein (· < ·)).mpr e
    exact h _ (Descending z t 0) (SeedAll z _ _ fun _ => typein_lt_type _ _)
  intro h y s v
  classical
  obtain ⟨g,rfl,m⟩ := s
  have t (n : ℕ) : Terms.Below z (g n) (typeLT Y) := Starts.down z m v n
  obtain ⟨a,l⟩ := Seed.witness z v
  letI : Nonempty Y := ⟨Ordinal.enum (α:=Y) (· < ·) ⟨_,l⟩⟩
  let f (b : Ordinal.{u+1}) : Y :=
    if l : b < typeLT Y then Ordinal.enum (α:=Y) (· < ·) ⟨b,l⟩ else Classical.arbitrary Y
  have u (b) (e : b < typeLT Y) : typein (α:=Y) (· < ·) (f b) = b := by
    simp only [f,dif_pos e,typein_enum]
  apply h (fun n => f ∘ (g n).val) (Term.arg ∘ g)
  intro n
  have k := Pair.reverse z ((m n).pair z)
  refine ((k.first z (t n)).last z (t (n+1))).mono z ?_
  rintro p q ⟨⟨i,e⟩,w⟩
  change f ((g (n+1)).val q) < f ((g n).val p)
  rw [←typein_lt_typein (α:=Y) (· < ·),u _ w,u _ i]
  exact e

theorem safe_lift (X : Type) [LinearOrder X] [WellFoundedLT X] :
    Safe z (Ordinal.lift.{u+1} (typeLT X)) ↔ Preserves z X := by
  rw [←Ordinal.type_lt_ulift,safe_type]
  constructor
  · intro h f x m
    exact h (fun n => ULift.up ∘ f n) x m
  intro h f x m
  exact h (fun n => ULift.down ∘ f n) x m

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.safe_type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.safe_lift

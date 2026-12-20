import LogicUnity.CrossRepo.JointPinsWellorderPairFusion

/-!
# Closure under a countably generated family of ordinal functions

A stable function can be applied at any term in the well-founded
part. Countable iteration over a varying ordinal stays in this part
because the witnessing finite list can be chosen at a pair of seeds.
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


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {x y v : Term o} {P : Term o → Prop}
variable {f : Ordinal.{u+1} → Ordinal.{u+1}}
variable {ι : Type*} {F : ι → Ordinal.{u+1} → Ordinal.{u+1}}

def Stable (f : Ordinal.{u+1} → Ordinal.{u+1}) :=
  ∀ x, Good z x → Good z (x.map f)

theorem Safe.apply (h : Safe z α) (t : Stable z f) : Safe z (f α) :=
  (constant_iff z (κ 0) _).mp (t _ ((constant_iff z _ _).mpr h))

theorem Stable.id : Stable z _root_.id := fun _ h => h

theorem Stable.then_map {g : Ordinal.{u+1} → Ordinal.{u+1}}
    (h : Stable z f) (t : Stable z g) : Stable z (g ∘ f) :=
  fun _ r => t _ (h _ r)

theorem Stable.fold (h : ∀ i, Stable z (F i)) (l : List ι) :
    Stable z (fun a => l.foldr F a) := by
  induction l with
  | nil => exact Stable.id z
  | cons i l ih => exact ih.then_map z (h i)

theorem Stable.nfpFamily [Countable ι] [Small.{u+1} ι] (h : ∀ i, Stable z (F i)) :
    Stable z (Ordinal.nfpFamily F) := by
  intro x m t
  obtain ⟨y,w,r⟩ := t.prior z
  let T := fun (l : List ι) (a b : O) => y.val a < l.foldr F (x.val b)
  obtain ⟨l,v⟩ := pair_pick z T
    ((w.pair z).mono z (fun _ _ l => Ordinal.lt_nfpFamily_iff.mp l))
  exact Stable.fold z h l x m (r.after z v)

theorem Stable.nfp (h : Stable z f) : Stable z (Ordinal.nfp f) :=
  Stable.nfpFamily z (F:=fun _ : Unit => f) (fun _ => h)

end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Safe.apply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Stable.nfpFamily
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Stable.nfp

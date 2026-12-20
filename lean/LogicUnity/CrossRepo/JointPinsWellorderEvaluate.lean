import LogicUnity.CrossRepo.JointPinsWellorderSeedPair

/-!
# Every ordinal-valued unary term has a value

The function need not have bounded range. At one fixed target
coordinate, countable fusion selects a critical bound on the
function values. A larger cut then represents the bounded term by
one ordinal.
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

theorem evaluate (f : O → O) (x : O) : ∃ y, Pair z x y (fun a b => f a = b) := by
  obtain ⟨n,u⟩ := orbit_cofinal z x
  let d := κ n
  let p : Set.Iio ((j) d) := ⟨x,u.trans_le (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨x,u⟩⟩
  obtain ⟨k,w⟩ := pick_one z p (fun k t => f t < κ k)
    ((Main d).large_univ.mono fun _ _ => orbit_cofinal z _)
  let b := max d (κ k)
  have l : d ≤ b := le_max_left ..
  let y : Set.Iio b := ⟨x,u.trans_le l⟩
  letI : Nonempty (Set.Iio b) := ⟨y⟩
  let v := widen (a:=z.val) l p
  let g (t : Set.Iio b) : Set.Iio b := if h : f t.val < b then ⟨_,h⟩ else y
  obtain ⟨q,m⟩ := (Main b).represents z.prop (fun c : Unit → Set.Iio b => g (c ()))
    (fun _ => v)
  have r := raise_one z (Q := fun t => f t < κ k) l p w
  refine ⟨q.val,b,inferInstance,v,q,rfl,rfl,(r.inter m).mono ?_⟩
  rintro s ⟨c,t⟩
  have h : f (s v).val < b := (show f (s v).val < κ k from c).trans_le (le_max_right ..)
  have e : s q = g (s v) := t
  change f (s v).val = (s q).val
  simp only [e,g,dif_pos h]


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.evaluate

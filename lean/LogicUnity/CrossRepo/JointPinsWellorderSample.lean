import LogicUnity.CrossRepo.JointPinsRankNative
import LogicUnity.CrossRepo.JointPinsRankSampleBack

/-!
# Testing a bounded graph of an application by ordinal samples

On a bounded domain, the image of a code for an arrow computes its
left application. Applying a sample to both arguments of an image
equation therefore gives the source equation almost everywhere.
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
local notation "j" => EmbeddingAlgebra.act A z
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


variable {b : Set.Iio o} [Nonempty (Set.Iio b)]

theorem large (w : Ar) (p q : Set.Iio (Horizon.index z.val b)) (r : (A).act ((A).app z w) p.val = q.val) :
    (Strong.initial (a := z.val) z.prop b).Large {s | (A).act w (s p).val = (s q).val} := by
  letI : Nonempty (Set.Iio (Horizon.index z.val b)) := ⟨p⟩
  obtain ⟨c,h⟩ := Horizon.code w.val b
  let t : Frame o (Set.Iio (Horizon.index z.val b)) :=
    ⟨Fin 3,inferInstance,![.inl c,.inr p,.inr q],fun v _ =>
      read (v 0) (v 1) = v 2,Form.value _ _ _⟩
  have u : t.Holds z.val.val (fun x => V x.val) := by
    change (horizon ho).eval (z.val.val c) (V p.val) = V q.val
    refine ((represented z.val w.val) _ _ h _ (level_lt.mpr p.prop)).trans ?_
    exact (point_index ((A).app z w).val p.val).symm.trans (congrArg V r)
  have v := ((Strong.initial (a := z.val) z.prop b).criterion z.prop t).mp u
  refine v.mono ?_
  intro s hs
  change (horizon ho).eval c (V (s p).val) = V (s q).val at hs
  exact (V).injective ((point_index w.val _).trans ((h _ (level_lt.mpr (s p).prop)).symm.trans hs))

theorem shift_large (i : ℕ) (p q : Set.Iio (Horizon.index z.val b)) (r : (U) (i+1) p.val = q.val) :
    (Strong.initial (a := z.val) z.prop b).Large {s | (U) i (s p).val = (s q).val} :=
  large z (D i) p q r

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.shift_large

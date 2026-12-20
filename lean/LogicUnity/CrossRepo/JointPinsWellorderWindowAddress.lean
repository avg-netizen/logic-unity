import LogicUnity.CrossRepo.JointPinsWellorderWindowSample
import LogicUnity.CrossRepo.JointPinsRankFullNames

/-!
# Reading an ordinal coordinate from a bounded name

A single level name can code a sequence. Each coordinate read
below the same image cutoff is a generated unary value.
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
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

local notation "slot" => Strong.slot (a:=z.val) z.prop
local notation "Main" => Strong.initial (a:=z.val) z.prop

theorem double_value {I J : Type} (c i t q : I) : Form (o:=o) (J:=J)
    (fun v _ => read (read (v c) (v i)) (v t) = v q) := by
  have u : Form (o:=o) (J:=J) (fun v _ =>
      ∃ y, read (v c) (v i) = y ∧ read y (v t) = v q) := by
    apply Form.exObj
    exact Form.conj (Form.value _ _ _) (Form.value _ _ _)
  exact u.congr fun _ _ => by simp

theorem address_generates [Nonempty (Set.Iio d)] (c : Space o) (n : ℕ)
    (p q : Set.Iio ((j) d))
    (t : read (read (z.val.val c) (levels o p.val)) ((slot) n) = levels o q.val) :
    Generates z p.val q.val := by
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  letI : Nonempty O := ⟨p.val⟩
  let v : Frame o (Set.Iio ((j) d)) :=
    ⟨Fin 4,inferInstance,![.inl c,.inr p,.inl ((slot) n),.inr q],
      fun w _ => read (read (w 0) (w 1)) (w 2) = w 3,double_value _ _ _ _⟩
  have u : v.Holds z.val.val (Main d).dst := by
    change read (read (z.val.val c) (levels o p.val)) (z.val.val ((slot) n)) = levels o q.val
    rw [Strong.slot_fixed]
    exact t
  let f := fun a => Function.invFun (levels o) (read (read c (levels o a)) ((slot) n))
  refine ⟨f,d,inferInstance,p,q,rfl,rfl,(((Main d).criterion z.prop v).mp u).mono ?_⟩
  intro s m
  change read (read c (levels o (s p).val)) ((slot) n) = levels o (s q).val at m
  exact (congrArg (Function.invFun (levels o)) m).trans
    (Function.leftInverse_invFun (levels o).injective _)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.double_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.address_generates

import LogicUnity.CrossRepo.JointPinsWellorderWindowRootMove

/-!
# The first nonimage minimum at each occupied endpoint

Taking the minimum over comparison graphs at a fixed endpoint
is possible as soon as that endpoint is occupied. Every weak
dependency to another occupied endpoint transports this lower
bound at least as far as the supremum action.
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

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

def Occupied (d : O) := ∃ p, GapMinimum z p d

open scoped Classical

noncomputable def lower (d : O) : O :=
  if t : Occupied z d then wellFounded_lt.min {p | GapMinimum z p d} t else d

theorem lower_spec (h : Occupied z d) : GapMinimum z (lower z d) d := by
  rw [lower,dif_pos h]
  exact wellFounded_lt.min_mem {p | GapMinimum z p d} h

theorem lower_le (t : GapMinimum z p d) : lower z d ≤ p := by
  rw [lower,dif_pos (show Occupied z d from ⟨p,t⟩)]
  exact wellFounded_lt.min_le (show p ∈ {p | GapMinimum z p d} from t)

theorem lower_step (h : Occupied z b) (u : ExactCut z d (some k) b) :
    derived z (k+1) (lower z d) ≤ lower z b := by
  have v := lower_le z ((lower_spec z h).inverse z u)
  apply derived_le
  intro a t
  exact lt_of_not_ge (fun w => t.not_ge (v.trans (inverse_le z w)))

theorem lower_image_lt (h : Occupied z b) (u : ExactCut z d (some k) b)
    (t : p < lower z d) : (U) (k+1) p < lower z b :=
  (lt_derived z t).trans_le (lower_step z h u)

theorem minimum_gap (v : R.Feasible TailAct) (i : ℕ)
    (t : Gap z (Bounds.Problem.least v i) d) : GapMinimum z (Bounds.Problem.least v i) d :=
  ⟨t,R,_,i,Bounds.Problem.solves_least v,fun _ w => Bounds.Problem.minimum v w i,rfl⟩

theorem GapMinimum.least_solution (h : GapMinimum z p d) :
    ∃ (R : Bounds.Problem) (x : ℕ → O) (i : ℕ), R.Solves TailAct x ∧
      (∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l) ∧ x i = p := by
  obtain ⟨R,v,i,rfl⟩ := h.global z
  exact ⟨R,_,i,Bounds.Problem.solves_least v,fun _ w => Bounds.Problem.minimum v w,rfl⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_image_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.GapMinimum.least_solution

import LogicUnity.CrossRepo.JointPinsWellorderWindowSync

/-!
# A synchronized base strictly above all old lower bounds

Taking one successor is legitimate in a gap. The action
commutes with the successor, so the resulting intervals can
still be translated along every exact edge.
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

noncomputable def after (a : O) : O := ⟨succ a.val,ho.succ_lt a.prop⟩

theorem before_after (a : O) : a < after (ho:=ho) a := lt_succ a.val

theorem after_le (t : a < b) : after (ho:=ho) a ≤ b := succ_le_iff.mpr (show a.val < b.val from t)

theorem after_image (a : O) :
    (j) (after (ho:=ho) a) = after (ho:=ho) ((j) a) := by
  apply (after_le (ho:=ho) (Horizon.index_strict z.val (before_after (ho:=ho) a))).antisymm'
  by_contra! l
  obtain ⟨b,h,v⟩ := ((seed_above z (before_after (ho:=ho) ((j) a))).both z
    (seed_below z l)).witness z
  exact v.not_ge (after_le h)

noncomputable def start (T : Set O) (d : O) := after (ho:=ho) (margin T d)

local notation "first" => start (ho:=ho) T

theorem start_lt (h : Gap z p d) (v : T.Countable) : first d < d := by
  obtain ⟨_,t,c⟩ := h.big z (fun _ => low d) (fun _ => margin_lt z h v)
  exact (after_le (c 0)).trans_lt t

theorem Synced.start_map (h : Synced z x T) (r : a ∈ T) (t : a < d)
    (c : ExactCut z d (some k) b) : (U) k (first d) = first b := by
  exact (after_image (D k) _).trans (congrArg (after (ho:=ho)) (h.map z r t c))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.after_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.start_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Synced.start_map

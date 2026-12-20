import LogicUnity.CrossRepo.JointPinsWellorderWindowBlocks

/-!
# Long blocks give automatic slack for low labels

A point in the block based at p is compared first by p and then
by its offset. In a broad gap the block remains below the same
ceiling. Each weak image dominates the appropriate image block.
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

variable {g h m r : Set.Iio o → Set.Iio o}

variable {F : Set.Iio o → Set.Iio o → Set.Iio o}

local notation "sumAt" => liftBinary z (plus z)
local notation "mulAt" => liftBinary z (times z)

noncomputable def block (n : ℕ) (p a : O) :=
  plus z (times z (κ (n+2)) p) a

theorem block_le (n : ℕ) (p a : O) : p ≤ block z n p a :=
  (show p ≤ times z (κ (n+2)) p from
    Ordinal.le_mul_right p.val (kappa_pos z _)).trans (plus_left z _ _)

theorem block_step (m : a < H) (e : p < q) :
    block z n p a < times z H q :=
  (plus_strict z _ m).trans_le (times_step z _ e)

theorem block_lt (m : a < H) (e : p < q) (b : O) : block z n p a < block z n q b :=
  (block_step z m e).trans_le (plus_left z _ _)

theorem block_strict (n : ℕ) (p : O) : StrictMono (block z n p) :=
  fun _ _ h => plus_strict z _ h

theorem block_below (h : Broad (κ (n+3)) d) (e : p < d) (m : a < H) :
    block z n p a < d :=
  (block_step z m e).trans_eq (Subtype.ext (broad_block z h))

theorem block_image (n k : ℕ) (p a : O) :
    block z n ((U) k p) ((U) k a) ≤ (U) k (block z n p a) := by
  have u : (κ (n+2)).val ≤ ((U) k (κ (n+2))).val := ((A).act_strictMono (D k)).le_apply
  have m : (κ (n+2)).val * ((U) k p).val ≤ ((U) k (times z (κ (n+2)) p)).val :=
    (mul_le_mul_left u _).trans (times_image (D k) _ _)
  exact (add_le_add_left m ((U) k a).val).trans (plus_image (D k) _ _)

theorem block_move (m : b < H) (u : q ≤ (U) k p)
    (w : q = (U) k p → b ≤ (U) k a) :
    block z n q b ≤ (U) k (block z n p a) := by
  apply le_trans _ (block_image z _ _ _ _)
  rcases u.eq_or_lt with e|e
  · rw [e]
    exact (block_strict z _ _).monotone (w e)
  exact (block_lt z m e _).le

theorem offset_free (m : b < H) (u : L ≤ a) (v : k ≤ n+1) : b ≤ (U) k a := by
  have h : (U) k L = H := by
    change (A).act (D k) L = H
    rw [orbit_shift,if_neg (not_lt_of_ge v)]
  exact m.le.trans (h.ge.trans (((A).act_strictMono (D k)).monotone u))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.block_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.block_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.block_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.offset_free

import LogicUnity.CrossRepo.JointPinsWellorderWindowCriterion
import LogicUnity.CrossRepo.JointPinsWellorderConstant

/-!
# Sampling countably many constraints on bounded generators

The values can be unbounded. Each test on them pulls back to a
test on two bounded generators. All the pulled-back tests then
hold at a single sample on a common initial segment.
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

local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {ι : Type*} [Countable ι] [Nonempty ι]

theorem pulled {r s : O} {g h : O → O} {Q : O → O → Prop}
    (m : Pair z p r (fun a b => g a = b)) (t : Pair z q s (fun a b => h a = b))
    (w : Pair z r s Q) : Pair z p q (fun a b => Q (g a) (h b)) := by
  have v : Pair z p s (fun a b => Q (g a) b) := m.compose z w (fun _ _ _ e b => e.symm ▸ b)
  exact v.compose z (t.reverse z) (fun _ _ _ b e => e.symm ▸ b)

theorem generated_sample (y : ι → O) (h : ∀ i, FromBelow z d (y i))
    (Q : ι → ι → Option ℕ → O → O → Prop) (r : ∀ i l k, Pair z (y i) (y l) (Q i l k)) :
    ∃ g : ι → O, ∀ i l k, Q i l k (g i) (g l) := by
  unfold FromBelow Generates at h
  choose a u f w using h
  obtain ⟨n,t⟩ := orbit_cofinal z d
  let e := κ n
  let m (i : ι) : Set.Iio ((j) e) :=
    ⟨a i,((u i).trans_lt t).trans_le (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio e) := ⟨⟨d,t⟩⟩
  letI : Nonempty (Set.Iio ((j) e)) := ⟨m (Classical.arbitrary ι)⟩
  let S := fun v : ι × ι × Option ℕ => {s : Set.Iio ((j) e) → Set.Iio e |
    Q v.1 v.2.1 v.2.2 (f v.1 (s (m v.1)).val) (f v.2.1 (s (m v.2.1)).val)}
  have b (v : ι × ι × Option ℕ) : (Main e).Large (S v) := by
    obtain ⟨i,l,k⟩ := v
    exact pair_at z (Q:=fun t w => Q i l k (f i t) (f l w)) (m i) (m l)
      (pulled z (w i) (w l) (r i l k))
  obtain ⟨s,c⟩ := (Pres e).fusion' S b
  exact ⟨fun i => f i (s (m i)).val,fun i l k => c (i,l,k)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pulled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.generated_sample

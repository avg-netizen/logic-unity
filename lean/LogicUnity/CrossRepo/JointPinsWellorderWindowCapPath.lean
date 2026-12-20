import LogicUnity.CrossRepo.JointPinsWellorderWindowTravelPath

/-!
# Discarding all low labels at a minimal coordinate

A single coordinate minimal among shifted solutions suffices.
Above any critical seed bound containing its value, every label
remaining after the first strict omission is already high.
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

theorem drop_high (h : sameDrop l i) (m : R.Solves TailAct x) (b : ¬Origin z n (x i))
    {r : ℕ} (v : r+1 ≤ n) : Drop z r restricted x P l i := by
  obtain ⟨s,t,e,w,u,c⟩ := h
  exact ⟨s,tie_high z t m b v,e,⟨w,c⟩,u⟩

theorem cap_path (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (b : x i < L) :
    ∃ p : ℕ → ℕ, ∀ l, EqualDrop z R x (Reach z R x i) caps (p (l+1)) (p l) := by
  obtain ⟨T,w⟩ := close z x
  exact infinite_ties z (cap_envelope z m _ n) (region z m t w) u .refl
    (fun l => (cap_spec z n _).1.bound z)
    ((cap_le z (Origin.small z b) le_rfl).trans_lt t.top)

theorem cap_high_path (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (b : x i < L) {r : ℕ} (e : r+1 ≤ n) :
    ∃ g, HighPath z r restricted x (Reach z R x i) g ∧
      ∀ l, ¬ Origin z n (x (g l)) := by
  obtain ⟨p,v⟩ := cap_path z m t u b
  have w (l) := drop_missing z (v l) m
  refine ⟨fun l => p (l+1),⟨solves_filter z m _,?_,?_⟩,w⟩
  · exact fun l => along_gap z ((v (l+1)).split z).1 m t
  exact fun l => drop_high z (v (l+1)) m (w l) e

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_path
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cap_high_path

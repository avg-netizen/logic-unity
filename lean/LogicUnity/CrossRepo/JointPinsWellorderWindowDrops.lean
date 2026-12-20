import LogicUnity.CrossRepo.JointPinsWellorderWindowHigh
import LogicUnity.CrossRepo.JointPinsWellorderWindowNoOffset

/-!
# A broad least gap forces a path using only high labels

Bounded labels move the entire interval of ranks above itself.
For larger labels monotonicity of the rank suffices. Hence a
well-founded high-edge relation would give small offsets.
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

theorem high_accepted (h : WellFounded (Drop z n R x P)) :
    ∃ g : ℕ → O, Accept z R x P g ∧ ∀ i, L ≤ g i ∧ g i < H := by
  obtain ⟨r,u,t⟩ := high_ranks z h
  obtain ⟨g,w,v⟩ := pack z n r
  refine ⟨g,⟨fun i l b e d => (v l i).mp (u _ _ b e d),?_⟩,w⟩
  intro i k l b e d
  rcases le_or_gt k (n+1) with c|c
  · have m : (U) k L = H := by
      change (A).act (D k) L = H
      rw [orbit_shift,if_neg (not_lt_of_ge c)]
    exact (w l).2.le.trans (m.ge.trans (((A).act_strictMono (D k)).monotone (w i).1))
  have a := t _ _ ⟨b,k,c,e,d⟩
  exact (le_of_not_gt fun q => a.not_gt ((v i l).mpr q)).trans
    ((A).act_strictMono (D k)).le_apply

theorem infinitely_many_drops (m : R.Solves TailAct x) (v : Marked z n (x i))
    (u : ∀ y, R.Solves TailAct y → x i ≤ y i) :
    ∃ p : ℕ → ℕ, ∀ l, Drop z n R x (Reach z R x i) (p (l+1)) (p l) := by
  by_contra t
  have b : WellFounded (Drop z n R x (Reach z R x i)) := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    exact ⟨fun w => t ⟨w.val,w.prop⟩⟩
  obtain ⟨g,q,w⟩ := high_accepted z b
  obtain ⟨T,e⟩ := close z x
  obtain ⟨l,a,h⟩ := oversized z m v.1 u e q
  exact h (((along_marked z a m v).site z e).fits z (w l).1 (w l).2)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.high_accepted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.infinitely_many_drops

import LogicUnity.CrossRepo.JointPinsWellorderWindowOffsets

/-!
# A local assignment between the chosen lower and upper endpoints

Once all the exact comparisons have a ground solution in their
intervals, mapping these points by J lowers the shifted assignment
at each of the selected vertices.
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

variable {g y : ℕ → Set.Iio o}

structure Region (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (T : Set O) : Prop where
  solves : R.Solves TailAct x
  gap : ∀ i, P i → Gap z (x i) (ceil (x i))
  next : ∀ i l, P i → Step z R x i l → P l
  closed : Closed z x T

structure Accept (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (g : ℕ → O) : Prop where
  strict : ∀ i l, P i → R.lt l i → ceil (x l) = ceil (x i) → g l < g i
  weak : ∀ i k l, P i → R.move k i l → ExactCut z (ceil (x i)) (some k) (ceil (x l)) →
    g l ≤ (U) k (g i)

structure Inside (R : Bounds.Problem) (x : ℕ → O) (P : ℕ → Prop) (T : Set O)
    (g : ℕ → O) : Prop extends Region z R x P T, Accept z R x P g where
  bounds : ∀ i, P i → margin T (ceil (x i)) < g i ∧ g i < ceil (x i)

local notation "lowered" => adjust z x (fun _ => g) P

theorem Inside.less (h : Inside z R x P T g) (b : P i) : lowered i < x i := by
  rw [adjusted z b]
  exact under z (h.bounds _ b).2

theorem Inside.le (h : Inside z R x P T g) (i : ℕ) : lowered i ≤ x i := by
  by_cases b : P i
  · exact (h.less z b).le
  exact (unchanged z b).le

theorem Inside.solution (h : Inside z R x P T g) : R.Solves TailAct lowered := by
  constructor
  · intro l i t
    have u := h.solves.1 _ _ t
    by_cases b : P i
    · rw [adjusted z b]
      rcases (upper_mono z u.le).eq_or_lt with m|m
      · rw [adjusted z (h.next _ _ b (.inl ⟨t,m⟩))]
        exact Horizon.index_strict z.val (h.strict _ _ b t m)
      have a := (le_margin (h.closed.contains l) m).trans_lt (h.bounds _ b).1
      exact ((h.le z l).trans (le_upper z _)).trans_lt (Horizon.index_strict z.val a)
    exact ((h.le z l).trans_lt u).trans_eq (unchanged z b).symm
  intro k i l t
  have u := h.solves.2 _ _ _ t
  change lowered l ≤ (U) (k+1) (lowered i)
  by_cases b : P i
  · rw [adjusted z b,shift_constant]
    rcases lands z (h.gap i b) (k:=k) u with w|⟨_,w⟩
    · have a := (h.closed.reach z w).trans
        (((A).act_strictMono (D k)).monotone (h.bounds _ b).1.le)
      exact ((h.le z l).trans (le_upper z _)).trans ((Horizon.index_strict z.val).monotone a)
    rw [adjusted z (h.next _ _ b (.inr ⟨k,t,w⟩))]
    exact (Horizon.index_strict z.val).monotone (h.weak _ _ _ b t w)
  rw [unchanged z b]
  exact (h.le z l).trans u


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Inside.less
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Inside.solution

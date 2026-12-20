import LogicUnity.CrossRepo.JointPinsWellorderWindowPath

/-!
# Offsets in an interval below the ceiling

The first point with a prescribed interval width is canonical.
These points preserve strict comparisons of offsets. Across an
exact weak edge they respect the ground action on offsets.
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

theorem Span.split (h : Span u a d) (t : v < u) :
    ∃ b < d, Span v a b := by
  obtain ⟨f,g⟩ := h.initial
  exact ⟨f ⟨v,t⟩,(g.2 ⟨v,t⟩).2.1,(g.2 ⟨v,t⟩).2.2.1⟩

theorem Span.starts (h : Span u a d) (t : v < u) : a < d := by
  obtain ⟨f⟩ := h.get
  exact (f ⟨v,t⟩).prop.1.trans_lt (f ⟨v,t⟩).prop.2

def Fits (T : Set O) (d a : O) :=
  (∃ v, v < a) ∧ ∃ b < d, Span a (margin T d) b

structure First (T : Set O) (d a b : O) : Prop where
  inside : margin T d < b ∧ b < d
  width : Span a (margin T d) b
  least : ∀ e, Span a (margin T d) e → b ≤ e

theorem Fits.first (h : Fits T d a) : ∃ b, First T d a b := by
  obtain ⟨⟨v,t⟩,b,l,r⟩ := h
  let S := {b | Span a (low d) b}
  have m : S.Nonempty := ⟨b,r⟩
  have w : Span a (low d) (wellFounded_lt.min S m) := wellFounded_lt.min_mem S m
  have p : ∀ e, Span a (low d) e → wellFounded_lt.min S m ≤ e :=
    fun e v => wellFounded_lt.min_le (show e ∈ S from v)
  exact ⟨_,⟨w.starts t,(p b r).trans_lt l⟩,w,p⟩

theorem First.strict (h : First T d a p) (m : First T d b q) (l : a < b) : p < q := by
  obtain ⟨e,t,k⟩ := m.width.split l
  exact (h.least _ k).trans_lt t

theorem First.weak (h : First T d a p) (m : First T e b q)
    (t : Closed z x T) (r : ExactCut z d (some k) e) (w : b ≤ (U) k a) :
    q ≤ (U) k p := by
  have u : Span ((U) k a) ((U) k (low d)) ((U) k p) := h.width.image (D k)
  exact m.least _ ((u.shorter w).enlarge (t.next z r) le_rfl)

theorem Site.fits (h : Site z n T d) (t : L ≤ a) (r : a < H) : Fits T d a :=
  ⟨⟨_,(kappa_lt_succ A z n).trans_le t⟩,(h.2 _ h.1).split r⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Fits.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.First.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.First.weak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Site.fits

import LogicUnity.CrossRepo.JointPinsWellorderWindowShift

/-!
# Choosing simultaneous representatives below the ceilings

One countable order of indices suffices for every broad gap. These
points preserve strict comparisons inside each gap. Every bounded
weak label carries the whole target list below the source image.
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

def Site (n : ℕ) (T : Set O) (d : O) :=
  margin T d < d ∧ Broad (κ (n+2)) d

structure Places (n : ℕ) (T : Set O) (x : ℕ → O) (f : O → ℕ → O) : Prop where
  inside : ∀ d, Site z n T d → ∀ i, margin T d < f d i ∧ f d i < d
  large : ∀ d, Site z n T d → ∀ i, Span (κ (n+1)) (margin T d) (f d i)
  small : ∀ d, Site z n T d → ∀ i, ¬ Span (κ (n+2)) (margin T d) (f d i)
  strict : ∀ d, Site z n T d → ∀ i l, x i < x l ↔ f d i < f d l

theorem places (n : ℕ) (T : Set O) (x : ℕ → O) : ∃ f, Places z n T x f := by
  have m (d : O) : ∃ f, Site z n T d → Initial (κ (n+2)) (margin T d) d f := by
    by_cases h : Site z n T d
    · obtain ⟨f,u⟩ := (h.2 _ h.1).initial
      exact ⟨f,fun _ => u⟩
    exact ⟨fun _ => d,fun u => (h u).elim⟩
  choose f w using m
  obtain ⟨t,u,r⟩ := indices z n x
  let g := fun i => (⟨t i,(u i).2⟩ : Set.Iio (κ (n+2)))
  have a (d : O) (v : Site z n T d) (i : ℕ) :
      Span (κ (n+1)) (margin T d) (f d (g i)) :=
    ((w d v).2 (g i)).2.2.1.shorter (u i).1
  exact ⟨fun d i => f d (g i),
    fun d v i => ⟨(a d v i).pos z,((w d v).2 (g i)).2.1⟩,a,
    fun d v i => ((w d v).2 (g i)).2.2.2,
    fun d v i l => (r i l).trans ((w d v).1.lt_iff_lt (a:=g i) (b:=g l)).symm⟩

theorem Closed.site (h : Closed z x T) (w : Gap z p d) (v : Broad H d) : Site z n T d :=
  ⟨margin_lt z w h.small,v⟩

theorem Places.cross (m : Places z n T x f) (h : Closed z x T)
    (u : Site z n T d) (v : Site z n T b) (e : ExactCut z d (some k) b)
    (c : k ≤ n+1) (i l : ℕ) : f b l < (U) k (f d i) :=
  span_lt z (m.large _ u i) c (h.next z e) (m.small _ v l)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.places
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Closed.site
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Places.cross

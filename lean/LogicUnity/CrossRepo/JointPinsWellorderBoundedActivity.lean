import LogicUnity.CrossRepo.JointPinsWellorderSqueeze
import LogicUnity.CrossRepo.JointPinsWellorderSquareOrder

/-!
# Pure rank reflection for every bounded set of active labels

Solutions may be unbounded. When upward comparisons use bounded
labels, the interval between two successive critical points is large
enough for the entire high part of a solution. A bounded ordinal
sample then pulls the solution back.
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


open Bounds SubtleOmega

variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {a : Set.Iio o} {r : ℕ}

theorem interval {b d : O} (h : b < d) (M : NormalMeasure (Set.Iio d)) :
    Uncountable (Set.Ico b d) := by
  let T := Set.Ico b d
  haveI : Nonempty T := ⟨⟨b,le_rfl,h⟩⟩
  constructor
  intro c
  obtain ⟨f,u⟩ := exists_surjective_nat T
  let q : ℕ → Set.Iio d := fun n => ⟨(f n).val,(f n).prop.2⟩
  obtain ⟨y,v,l⟩ := M.above (M.countable (fun n => Set.Ioi (q n)) (fun _ => M.tail _)) ⟨b,h⟩
  let t : T := ⟨y.val,l.le,y.prop⟩
  obtain ⟨n,e⟩ := u t
  have w : (f n).val < t.val := Set.mem_iInter.mp v n
  exact w.ne (congrArg Subtype.val e)

theorem wide (n : ℕ) : Uncountable (Set.Ico (κ n) (κ (n+1))) := by
  have m := (Strong.measured (a := z.val) z.prop (n+1))
  rw [←orbit_eq] at m
  exact interval (kappa_lt_succ A z n) m.some

theorem bounded (h : R.Solves (Bounds.tail (Bounds.actions A z)) x)
    (b : BddAbove (Set.range x)) (l : x r ≤ (j) a) :
    R.AtMost (Bounds.actions A z) r a := by
  obtain ⟨d,t⟩ := b
  let m := max a d
  have v : BddAbove (Bounds.request (Bounds.actions A z) x a) := by
    refine ⟨(j) m,?_⟩
    rintro y (rfl|rfl|⟨i,rfl⟩|w)
    · exact (le_max_left ..).trans (Horizon.index_strict z.val).le_apply
    · exact (Horizon.index_strict z.val).monotone (le_max_left ..)
    · exact (t (Set.mem_range_self i)).trans
        ((le_max_right ..).trans (Horizon.index_strict z.val).le_apply)
    obtain ⟨k,i,rfl⟩ := Set.mem_iUnion.mp w
    exact (decreasing z (x i) (Nat.zero_le (k+1))).trans
      ((Horizon.index_strict z.val).monotone ((t (Set.mem_range_self i)).trans (le_max_right ..)))
  obtain ⟨s,p⟩ := fits_bounded z _ (Bounds.requested x a) v
  exact p.pull h l

theorem bounded_activity (h : R.Solves (Bounds.tail (Bounds.actions A z)) x)
    (n : ℕ) (v : Bounds.BoundedActivity R x n) (l : x r ≤ (j) a) :
    R.AtMost (Bounds.actions A z) r a := by
  obtain ⟨y,t⟩ := Bounds.squeeze x _ _ (wide z (n+1))
  have w (k : ℕ) (p : k ≤ n) : κ (n+1+1) ≤ Bounds.tail (Bounds.actions A z) k (κ (n+1)) := by
    change _ ≤ (A).act (D (k+1)) _
    rw [orbit_shift,if_neg (by omega : ¬n+1 < k+1)]
  have s := t.solves h n v (fun k => (A).act_strictMono (D (k+1))) w
  refine bounded z s ⟨κ (n+1+1),?_⟩ ((t.lower r).trans l)
  rintro _ ⟨i,rfl⟩
  exact (t.bound i).le

theorem bounded_labels (n : ℕ) (v : ∀ k i q, R.move k i q → k ≤ n) :
    R.AtMost (Bounds.actions A z) r a ↔ R.AtMost (Bounds.tail (Bounds.actions A z)) r ((j) a) := by
  refine ⟨Bounds.push_bound A z,?_⟩
  rintro ⟨x,h,l⟩
  exact bounded_activity z h n (fun _ _ _ m _ => v _ _ _ m) l

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.wide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.bounded_activity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.bounded_labels

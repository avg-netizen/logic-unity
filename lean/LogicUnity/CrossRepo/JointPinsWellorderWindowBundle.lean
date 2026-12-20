import LogicUnity.CrossRepo.JointPinsWellorderWindowAddress

/-!
# One seed for countably many bounded generators

At a critical cutoff a countable sequence of smaller labels has
a code still below the cutoff. A full list of the preceding
critical rank therefore supplies a single seed from which all
of them are generated.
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

local notation "slot" => Strong.slot (a:=z.val) z.prop
local notation "Main" => Strong.initial (a:=z.val) z.prop

open SubtleOmega

theorem critical_gap (n : ℕ) : Gap (D n) (κ n) (κ n) := by
  rw [←crit_uWord]
  exact ⟨(A).crit_lt _,fun a h => ((A).crit_fix _ _ h).trans_lt h⟩

theorem bounded_code (n : ℕ) (h : ∀ i, x i < κ n) :
    ∃ c, objMem c (levels o (κ n)) ∧ ∀ i, read c ((slot) i) = levels o (x i) := by
  obtain ⟨b,v,t⟩ := (critical_gap z n).big _ x h
  let p := max ω b.val
  have r : p < (κ n).val := by
    apply max_lt _ (show b.val < (κ n).val from v)
    rw [←crit_uWord]
    exact Strong.above_omega (a:=(D n).val) (D n).prop
  have l : IsSuccPrelimit (κ n).val := by
    rw [←crit_uWord]
    exact Strong.prelimit (a:=(D n).val) (D n).prop
  let C' := ZFSet.range fun i => pair ((slot) i).val (levels o (x i)).val
  have u : C'.rank ≤ succ (succ (succ p)) := by
    refine rank_le_iff.mpr fun y m => ?_
    obtain ⟨i,rfl⟩ := mem_range.mp m
    have s : ((slot) i).val.rank ≤ p :=
      (rank_lt.mp (Strong.slot_lt (a:=z.val) z.prop i)).le.trans (le_max_left ..)
    exact (pair_bound s ((rank_lt.mp (level_lt.mpr (t i))).le.trans (le_max_right ..))).trans_lt
      (lt_succ _)
  have q : C'.rank < (κ n).val := u.trans_lt (l.succ_lt (l.succ_lt (l.succ_lt r)))
  refine ⟨⟨C',mem_vonNeumann.mpr (q.trans (κ n).prop)⟩,rank_lt.mpr q,fun i => ?_⟩
  refine read_eq ?_ ?_
  · unfold Eval
    change pair ((slot) i).val (levels o (x i)).val ∈ C'
    exact mem_range.mpr ⟨i,rfl⟩
  intro y hy
  change pair ((slot) i).val y.val ∈ C' at hy
  obtain ⟨a,k⟩ := mem_range.mp hy
  obtain rfl := Strong.slot_inj (a:=z.val) z.prop
    (Subtype.ext (pair_inj.mp k).1 : (slot) a = (slot) i)
  exact Subtype.ext (pair_inj.mp k).2.symm

theorem bundle (n : ℕ) (h : ∀ i, x i < κ (n+1)) :
    ∃ p < κ (n+1), ∀ i, Generates z p (x i) := by
  obtain ⟨c,t⟩ := full_names (D n)
  rw [crit_uWord] at t
  haveI : Nonempty (Set.Iio (κ n)) := by rw [←crit_uWord]; exact crit_nonempty _
  obtain ⟨b,m,v⟩ := bounded_code z (n+1) h
  obtain ⟨p,u⟩ := (t.move z).hit m
  refine ⟨_,p.prop,fun i => address_generates z (d:=κ n) c i p ⟨x i,h i⟩ ?_⟩
  exact (congrArg (fun y => read y ((slot) i)) u).trans (v i)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.bounded_code
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.bundle

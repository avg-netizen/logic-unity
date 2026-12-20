import LogicUnity.CrossRepo.JointPinsWellorderCoreDepth
import LogicUnity.CrossRepo.JointPinsWellorderWindowExactPlus

/-!
# The seed evaluation of ordinal multiplication is exact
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

local notation "mulAt" => liftBinary z (times z)

theorem inside_multiple (h : d < times z a b) :
    ∃ c < b, d < plus z (times z a c) a := by
  have m : a.val ≠ 0 := by
    intro v
    have w : d.val < a.val * b.val := h
    rw [v,zero_mul] at w
    exact (not_lt_of_ge bot_le) w
  have v := (lt_mul_iff_div_lt m).mp (show d.val < a.val * b.val from h)
  let c : O := ⟨d.val / a.val,v.trans b.prop⟩
  refine ⟨c,v,?_⟩
  change d.val < a.val * c.val + a.val
  rw [←Ordinal.mul_succ]
  exact Ordinal.lt_mul_succ_div _ m

theorem inside_eval (h : d < mulAt a b) : ∃ c < b, d < plus z (mulAt a c) a := by
  classical
  obtain ⟨p,f,g,r,u,v,w⟩ := triple z a b d
  let P := fun x c => c < g x ∧ r x < plus z (times z (f x) c) (f x)
  let s := fun x => if l : ∃ c, P x c then l.choose else x
  have m := (w.lt z (lift_value z (times z) u v)).mp h
  have t : Seed z p (fun x => P x (s x)) := by
    refine m.mono z ?_
    intro x e
    have y : ∃ c, P x c := inside_multiple z e
    rw [show s x = _ from dif_pos y]
    exact y.choose_spec
  obtain ⟨c,l⟩ := Value.total z p s
  refine ⟨_,(l.lt z v).mpr (t.mono z (fun _ b => b.1)),?_⟩
  rw [←exact_sum]
  exact (w.lt z (lift_value z (plus z) (lift_value z (times z) u l) u)).mpr
    (t.mono z (fun _ b => b.2))

theorem exact_times (a b : O) : mulAt a b = times z a b := by
  induction b using (wellFounded_lt (α:=O)).induction with
  | h b ih =>
    refine le_antisymm ?_ (mul_dominates z a b)
    by_contra! h
    obtain ⟨c,l,m⟩ := inside_eval z h
    rw [ih c l] at m
    exact m.not_ge (times_step z a l)

theorem image_times (a b : O) : (j) (times z a b) = times z ((j) a) ((j) b) :=
  (lift_constant z (times z) a b).symm.trans (exact_times z _ _)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.inside_eval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_times
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_times

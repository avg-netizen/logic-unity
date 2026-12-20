import LogicUnity.CrossRepo.JointPinsWellorderCoreRebase
import LogicUnity.CrossRepo.JointPinsWellorderCoreRowMinimum

/-!
# Adding one earlier coordinate by evaluation at the critical seed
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}

local notation "row" => lowerRow z y χ

local notation "growAt" => @Limit.grow (Set.Iio o) _ (initial L) (root L)
local notation "addAt" => @Limit.add (Set.Iio o) _ (initial L) (root L)


theorem Earlier.largeSet (h : Earlier (c₀) F) : large (fun x => Earlier x F) := by
  have t (i : F) : large (fun x => i.val < x) :=
    seed_above z ((show (j) i.val = i.val from (A).crit_fix _ _ (h _ i.prop)).trans_lt
      (h _ i.prop))
  exact (large_forall z (fun i : F => fun x => i.val < x) t).mono z
    (fun _ r i m => r ⟨i,m⟩)

theorem rebase_prefix (h : Earlier (c₀) F) (x : O) (n : ℕ) :
    (F ∪ Limit.prior (κ) (n+1)).image (dropFirst z x) =
      insert x F ∪ Limit.prior (κ) n := by
  have m : F.image (dropFirst z x) = F :=
    (Finset.image_congr (g:=id) (fun _ t => if_pos (h _ t))).trans Finset.image_id
  rw [Finset.image_union,m,rebase_prior,Finset.union_insert,Finset.insert_union]

theorem rebase_height (h : validAt) (w : Earlier (c₀) F) (n i : ℕ) :
    Value z (c₀) (fun x => heightAt z h n (insert x F ∪ Limit.prior (κ) n,i))
      (heightAt z h (n+1) (F ∪ Limit.prior (κ) (n+1),i)) := by
  have m (a) (e : a ∈ F ∪ Limit.prior (κ) (n+1)) :
      Value z (c₀) (fun x => dropFirst z x a) a := by
    apply Early.lower
    rcases Finset.mem_union.mp e with l|l
    · exact .inl (w a l)
    obtain ⟨k,_,rfl⟩ := Limit.prior_iff.mp l
    exact .inr ⟨k,rfl⟩
  have t := (height_scale z h n).relabel z (height_scale z h (n+1)) (dropFirst z) m i
  simp only [rebase_prefix z w] at t
  exact t


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earlier.largeSet
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rebase_prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rebase_height

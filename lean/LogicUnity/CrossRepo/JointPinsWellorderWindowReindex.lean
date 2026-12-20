import LogicUnity.CrossRepo.JointPinsWellorderWindowStrictDiagram
import LogicUnity.CrossRepo.JointPinsRankReindexLaws

/-!
# Shift through the genuine reindexing embeddings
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

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

local notation "level" => grade z

open Reindex
variable {σ τ : ℕ → ℕ}

def prepend (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => σ i + 1

theorem mono_prepend (h : StrictMono σ) : StrictMono (prepend σ) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|i)
  · exact Nat.zero_lt_succ _
  exact Nat.succ_lt_succ (h (Nat.lt_succ_self _))

theorem prepend_skip (k : ℕ) (σ : ℕ → ℕ) :
    prepend (skipAt k ∘ σ) = skipAt (k+1) ∘ prepend σ := by
  funext i
  cases i with
  | zero => simp [prepend,skipAt]
  | succ i =>
    simp only [Function.comp_apply,prepend,skipAt,Nat.succ_lt_succ_iff]
    split <;> rfl

theorem prepend_route (w : List ℕ) : prepend (route w) = route (w.map Nat.succ) := by
  induction w with
  | nil => funext i; cases i <;> rfl
  | cons k w ih => rw [List.map_cons,route,route,prepend_skip,ih]

theorem ground_shift (w : List ℕ) (a : O) :
    ground z (w.map Nat.succ) a = product z w a := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [List.map_cons,ground,ih,product]

theorem ground_levels (w : List ℕ) (a : O) :
    (V) (ground z w a) = onRank z w ((V) a) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [onRank,Function.comp_apply,←ih]
    exact point_index (D k).val _

noncomputable def liftIndex (h : StrictMono σ) : O → O :=
  fun a => (Horizon.Logical.point (Strong.logical ho (extend_strong z h)) a).choose

theorem lift_levels (h : StrictMono σ) (a : O) :
    (V) (liftIndex z h a) = Reindex.elementary z h ((V) a) :=
  (Horizon.Logical.point (Strong.logical ho (extend_strong z h)) a).choose_spec

theorem lift_ground (w : List ℕ) (a : O) :
    liftIndex z (strict w) a = ground z w a := by
  apply (V).injective
  rw [ground_levels,←Reindex.finite z w]
  exact lift_levels z (strict w) _

theorem lift_product (w : List ℕ) (a : O) :
    liftIndex z (mono_prepend (strict w)) a = product z w a := by
  rw [←ground_shift,←lift_ground]
  exact (congrArg (fun s : {t : ℕ → ℕ // StrictMono t} => liftIndex z s.prop a)
    (show (⟨_,mono_prepend (strict w)⟩ : {t : ℕ → ℕ // StrictMono t}) =
      ⟨_,strict (w.map Nat.succ)⟩ from Subtype.ext (prepend_route w)))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.prepend_route
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_ground
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_product

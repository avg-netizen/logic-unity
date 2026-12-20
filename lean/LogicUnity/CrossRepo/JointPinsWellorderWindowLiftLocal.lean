import LogicUnity.CrossRepo.JointPinsWellorderWindowReindex

/-!
# An exact reduction to simultaneous bounded prefixes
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

theorem lift_agree (h : StrictMono σ) (l : StrictMono τ) (t : ∀ i < n, σ i = τ i)
    (m : a < κ n) : liftIndex z h a = liftIndex z l a := by
  apply (V).injective
  rw [lift_levels,lift_levels]
  exact (finite_agreement z h l _).mpr t _ (level_lt.mpr m)

theorem lift_together (h : StrictMono σ) (l : StrictMono τ) (t : ∀ i < n, σ i = τ i)
    (m : max a b < κ n) :
    liftIndex z (mono_prepend h) a = liftIndex z (mono_prepend l) a ∧
    liftIndex z h b = liftIndex z l b := by
  refine ⟨lift_agree z _ _ ?_ (max_lt_iff.mp m).1,
    lift_agree z _ _ t (max_lt_iff.mp m).2⟩
  rintro (_|i) w
  · rfl
  exact congrArg Nat.succ (t _ (lt_trans (Nat.lt_succ_self i) w))

theorem lift_word (h : StrictMono σ) (a b : O) :
    ∃ w, liftIndex z (mono_prepend h) a = product z w a ∧
      liftIndex z h b = ground z w b := by
  obtain ⟨n,m⟩ := orbit_cofinal z (max a b)
  obtain ⟨w,t⟩ := approximate h n
  obtain ⟨e,r⟩ := lift_together z (strict w) h (fun i v => t i v.le) m
  exact ⟨w,e.symm.trans (lift_product z w a),r.symm.trans (lift_ground z w b)⟩

theorem Projection.lift (h : Projection z f) (l : StrictMono σ) (a : O) :
    f (liftIndex z (mono_prepend l) a) ≤ liftIndex z l (f a) := by
  obtain ⟨w,e,r⟩ := lift_word z l a (f a)
  rw [e,r]
  exact h.word z _ _


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_together
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lift_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Projection.lift

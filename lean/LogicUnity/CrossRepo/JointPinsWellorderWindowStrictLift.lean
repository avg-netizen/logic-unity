import LogicUnity.CrossRepo.JointPinsWellorderWindowLiftLocal

/-!
# Strict comparisons under an arbitrary dense family of lifts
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
variable {P Q : (ℕ → ℕ) → Prop}

def PrefixComplete (P : (ℕ → ℕ) → Prop) :=
  ∀ σ, StrictMono σ → ∀ n : ℕ, ∃ τ, StrictMono τ ∧ P τ ∧ ∀ i < n, σ i = τ i

structure StrictLift (P : (ℕ → ℕ) → Prop) (S : Set O) (f : O → O) : Prop where
  below : ∀ a ∈ S, (j) (f a) ≤ a
  compare : ∀ σ, ∀ h : StrictMono σ, P σ → ∀ a ∈ S, ∀ b ∈ S,
    b < liftIndex z (mono_prepend h) a → f b < liftIndex z h (f a)

def StrictLifts (P : (ℕ → ℕ) → Prop) :=
  ∀ S : Set O, S.Countable → ∃ f, StrictLift z P S f

theorem StrictLift.all (v : StrictLift z P S f) (d : PrefixComplete P) :
    StrictLift z Q S f := by
  refine ⟨v.below,?_⟩
  intro σ h _ a e b r t
  obtain ⟨n,m⟩ := orbit_cofinal z (max a (f a))
  obtain ⟨τ,l,u,w⟩ := d σ h n
  obtain ⟨c,g⟩ := lift_together z h l w m
  exact (v.compare _ l u _ e _ r (t.trans_eq c)).trans_eq g.symm

theorem StrictLift.words (v : StrictLift z P S f) (d : PrefixComplete P)
    (e : a ∈ S) (r : b ∈ S) (t : b < product z w a) : f b < ground z w (f a) := by
  rw [←lift_product] at t
  rw [←lift_ground]
  exact (v.all z (Q:=fun _ => True) d).compare _ (strict w) trivial _ e _ r t

theorem StrictLift.diagram (v : StrictLift z P S f) (d : PrefixComplete P)
    (u : ∀ a ∈ S, κ 1 ≤ a) : StrictDiagram z S f := by
  refine ⟨?_,v.below,fun _ e _ r _ _ => v.words z d e r⟩
  intro a e
  have s := grade_spec z (u _ e)
  refine ⟨?_,(Horizon.index_strict z.val).lt_iff_lt.mp ((v.below _ e).trans_lt s.2)⟩
  have m : a < product z [level a] a :=
    slice_lt z s (slice_move z s (le_refl _)) (Nat.lt_succ_self _)
  have t : f a < (U) (level a) (f a) := v.words z d e e m
  by_contra! b
  exact t.ne' ((A).crit_fix _ _ (b.trans_eq (crit_uWord _ _ _).symm))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.StrictLift.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.StrictLift.diagram

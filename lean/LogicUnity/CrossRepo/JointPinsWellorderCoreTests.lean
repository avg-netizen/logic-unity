import LogicUnity.CrossRepo.JointPinsWellorderCoreUnpack

/-!
# Exact pullback tests on one countable set of inputs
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


structure Passes (S : Set O) (x : O) : Prop where
  low : x < c₀
  monotone : ∀ a ∈ S, InHull z a → ∀ b ∈ S, InHull z b → a < b → unpack z a x < unpack z b x
  absorb : ∀ a ∈ S, InHull z a → unpack z ((j) a) x = a
  shift : ∀ a ∈ S, InHull z a → ∀ k,
    unpack z ((U) (k+1) a) x = (U) k (unpack z a x)

theorem large_each {P : O → O → Prop} (c : S.Countable)
    (t : ∀ a, InHull z a → large (P a)) :
    large (fun x => ∀ a ∈ S, InHull z a → P a x) := by
  let T := {a ∈ S | InHull z a}
  have b : T.Countable := c.mono (fun _ e => e.1)
  letI := b.to_subtype
  exact (large_forall z (fun a : T => P a.val) (fun a => t a.val a.prop.2)).mono z
    (fun _ h a l w => h ⟨a,l,w⟩)

theorem large_passes (c : S.Countable) : large (Passes z S) := by
  have t : large (fun x => ∀ a ∈ S, InHull z a → ∀ b ∈ S, InHull z b →
      a < b → unpack z a x < unpack z b x) := by
    apply large_each z c
    intro a h
    apply large_each z c
    intro b m
    by_cases e : a < b
    · exact (((h.value z).lt z (m.value z)).mp e).mono z (fun _ u _ => u)
    exact (base_seed z).mono z (fun _ _ l => (e l).elim)
  have u : large (fun x => ∀ a ∈ S, InHull z a → unpack z ((j) a) x = a) := by
    apply large_each z c
    intro a h
    exact (((h.action z 0).value z).eq z (Value.constant z (c₀) a)).mp rfl
  have v : large (fun x => ∀ a ∈ S, InHull z a → ∀ k,
      unpack z ((U) (k+1) a) x = (U) k (unpack z a x)) := by
    apply large_each z c
    intro a h
    apply large_forall z
    intro k
    exact (((h.action z (k+1)).value z).eq z ((h.value z).comp z (Value.shift z a k))).mp rfl
  exact ((base_seed z).both z (t.both z (u.both z v))).mono z
    (fun _ r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩)

theorem Passes.le (t : Passes z S p) (u : a ∈ S) (v : InHull z a)
    (h : b ∈ S) (w : InHull z b) (m : a ≤ b) : unpack z a p ≤ unpack z b p :=
  m.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun e => (t.monotone _ u v _ h w e).le)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_each
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_passes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Passes.le

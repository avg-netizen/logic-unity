import LogicUnity.CrossRepo.JointPinsWellorderArrows

/-!
# Countable existential reflection for one left translation

An injective self-homomorphism of application preserves and reflects
all equations and inequations between terms. We use the full semantic
class of relations invariant under these embeddings. Parameters and
witnesses may each form an arbitrary countable family.

First we show a stronger extension property. Every countable part
of left translation by J extends to a self-embedding whose image
contains an arbitrary prescribed countable set.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

namespace Reflection

def LDMap (B : EmbeddingAlgebra.{v,w} α) (e : B.A → B.A) : Prop :=
  Function.Injective e ∧ ∀ a b, e (B.app a b) = B.app (e a) (e b)

def Extends (B : EmbeddingAlgebra.{v,w} α) (J : B.A) : Prop :=
  ∀ S U : Set B.A, S.Countable → U.Countable →
    ∃ e, LDMap B e ∧ Set.EqOn e (B.app J) S ∧ U ⊆ Set.range e

def Invariant (B : EmbeddingAlgebra.{v,w} α) {ι η : Type w}
    (R : (ι → B.A) → (η → B.A) → Prop) : Prop :=
  ∀ e, LDMap B e → ∀ p q, R (e ∘ p) (e ∘ q) ↔ R p q

def Reflects (B : EmbeddingAlgebra.{v,w} α) (J : B.A) : Prop :=
  ∀ (ι η : Type w) [Countable ι] [Countable η]
    (R : (ι → B.A) → (η → B.A) → Prop), Invariant B R →
    ∀ p, (∃ q, R (B.app J ∘ p) q) → ∃ q, R p q

theorem left_cancel (h : Function.Injective B.act) (a : B.A) :
    Function.Injective (B.app a) := by
  intro b c t
  apply h
  funext x
  apply (B.act_strictMono a).injective
  rw [←B.act_app a b,←B.act_app a c,t]

theorem extends_of_divides (h : Function.Injective B.act) (d : DividesCountably B J) :
    Extends B J := by
  intro S U s u
  obtain ⟨g,r,w⟩ := d (S ∪ U) (s.union u)
  refine ⟨B.app g,⟨left_cancel h g,B.ld g⟩,?_,Set.Subset.trans Set.subset_union_right w⟩
  intro a p
  obtain ⟨b,rfl⟩ := w (.inl p)
  exact (B.ld g g b).trans (by rw [r])

theorem Extends.reflects (v : Extends B J) : Reflects B J := by
  rintro ι η _ _ R i p ⟨q,t⟩
  obtain ⟨e,m,s,u⟩ := v _ _ (Set.countable_range p) (Set.countable_range q)
  choose w d using fun j => u (Set.mem_range_self j)
  refine ⟨w,(i e m p w).mp ?_⟩
  have a : e ∘ p = B.app J ∘ p := funext fun j => s (Set.mem_range_self j)
  have b : e ∘ w = q := funext d
  rwa [a,b]

/-- The one relation needed for the converse. The distinguished
coordinate records the square equation. -/
def Pattern (B : EmbeddingAlgebra.{v,w} α) {ι : Type w} (p q : Option ι → B.A) : Prop :=
  B.app (q none) (q none) = p none ∧ ∀ i : ι, B.app (q none) (q (some i)) = p (some i)

theorem pattern_invariant (B : EmbeddingAlgebra.{v,w} α) (ι : Type w) :
    Invariant B (Pattern B (ι:=ι)) := by
  intro e m p q
  simp only [Pattern,Function.comp_apply,←m.2,m.1.eq_iff]

theorem Reflects.divides (h : Reflects B J) : DividesCountably B J := by
  intro S small
  haveI : Countable S := small.to_subtype
  let p : Option S → B.A := fun i => i.elim J Subtype.val
  have w : Pattern B (B.app J ∘ p) p := ⟨rfl,fun _ => rfl⟩
  obtain ⟨q,r,t⟩ := h (Option S) (Option S) (Pattern B) (pattern_invariant B S) p ⟨p,w⟩
  exact ⟨q none,r,fun a ha => ⟨q (some ⟨a,ha⟩),t ⟨a,ha⟩⟩⟩

theorem Reflects.critical (h : Reflects B J) : Critical := h.divides.critical

theorem equivalence (h : Function.Injective B.act) :
    DividesCountably B J ↔ Reflects B J :=
  ⟨fun d => (extends_of_divides h d).reflects,Reflects.divides⟩

end Reflection

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.extends_of_divides
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Extends.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Reflects.divides
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Reflects.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.equivalence

import LogicUnity.CrossRepo.JointPinsWellorderReflect

/-!
# Positive equations suffice for countable reflection

A matrix is indexed by the same countable type as its variables.
One half of the variables are parameters and the others are unknowns.
The special matrix x₀ · xᵢ = pᵢ includes i = 0.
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

inductive Expr (ι : Type w) where
  | par (i : ι)
  | var (i : ι)
  | dot (s t : Expr ι)

variable {ι : Type w}

def Expr.eval (B : EmbeddingAlgebra.{v,w} α) (p q : ι → B.A) : Expr ι → B.A
  | .par i => p i
  | .var i => q i
  | .dot s t => B.app (s.eval B p q) (t.eval B p q)

theorem Expr.map {e : B.A → B.A} (h : LDMap B e) (p q : ι → B.A) (s : Expr ι) :
    s.eval B (e ∘ p) (e ∘ q) = e (s.eval B p q) := by
  induction s with
  | par => rfl
  | var => rfl
  | dot s t u v => rw [eval,u,v,eval,h.2]

def Solves (B : EmbeddingAlgebra.{v,w} α) (s t : ι → Expr ι) (p q : ι → B.A) :=
  ∀ i, (s i).eval B p q = (t i).eval B p q

theorem invariant_solves (B : EmbeddingAlgebra.{v,w} α) (s t : ι → Expr ι) :
    Invariant B (Solves B s t) := by
  intro e h p q
  simp only [Solves,Expr.map h,h.1.eq_iff]

def Equations (B : EmbeddingAlgebra.{v,w} α) (J : B.A) :=
  ∀ (ι : Type w) [Countable ι] (s t : ι → Expr ι) (p : ι → B.A),
    (∃ q, Solves B s t (B.app J ∘ p) q) → ∃ q, Solves B s t p q

theorem Reflects.equations (h : Reflects B J) : Equations B J :=
  fun ι _ s t => h ι ι _ (invariant_solves B s t)

theorem Equations.divides (h : Equations B J) : DividesCountably B J := by
  intro S small
  haveI : Countable S := small.to_subtype
  let p : Option S → B.A := fun i => i.elim J Subtype.val
  let s : Option S → Expr (Option S) := fun i => .dot (.var none) (.var i)
  have w : Solves B s Expr.par (B.app J ∘ p) p := fun _ => rfl
  obtain ⟨q,t⟩ := h (Option S) s Expr.par p ⟨p,w⟩
  exact ⟨q none,t none,fun a ha => ⟨q (some ⟨a,ha⟩),t (some ⟨a,ha⟩)⟩⟩

theorem Equations.critical (h : Equations B J) : Critical := h.divides.critical

theorem equations_iff (h : Function.Injective B.act) :
    Equations B J ↔ Reflects B J :=
  ⟨fun a => (equivalence h).mp a.divides,Reflects.equations⟩

end Reflection

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Reflects.equations
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Equations.divides
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.Equations.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.equations_iff

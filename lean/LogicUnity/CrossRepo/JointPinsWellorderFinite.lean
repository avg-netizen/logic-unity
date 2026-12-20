import LogicUnity.CrossRepo.JointPinsWellorderFirst

/-!
# Finite existential reflection is exactly the first iteration

The first iteration requires only the finite-variable restriction of
reflection. On the critical model, left cancellation descends from
the embedding of its initial algebra into the faithful table algebra.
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

def FiniteReflection (B : EmbeddingAlgebra.{v,w} α) (J : B.A) : Prop :=
  ∀ (ι η : Type w) [Finite ι] [Finite η]
    (R : (ι → B.A) → (η → B.A) → Prop), Invariant B R →
    ∀ p, (∃ q, R (B.app J ∘ p) q) → ∃ q, R p q

def FiniteEquations (B : EmbeddingAlgebra.{v,w} α) (J : B.A) :=
  ∀ (ι : Type w) [Finite ι] (s t : ι → Expr ι) (p : ι → B.A),
    (∃ q, Solves B s t (B.app J ∘ p) q) → ∃ q, Solves B s t p q

theorem finite_reflects (h : ∀ a, Function.Injective (B.app a)) (d : DividesFinite B J) :
    FiniteReflection B J := by
  classical
  rintro ι η _ _ R i p ⟨q,t⟩
  let S := (Set.finite_range p).toFinset
  let U := (Set.finite_range q).toFinset
  obtain ⟨g,r,v⟩ := d (S ∪ U)
  have s : B.app g ∘ p = B.app J ∘ p := by
    funext j
    have m : p j ∈ S := Set.Finite.mem_toFinset _ |>.mpr (Set.mem_range_self j)
    obtain ⟨a,u⟩ := v _ (Finset.mem_union_left U m)
    simp only [Function.comp_apply,←u]
    exact (B.ld g g a).trans (by rw [r])
  have z (j : η) : ∃ a, B.app g a = q j := by
    have m : q j ∈ U := Set.Finite.mem_toFinset _ |>.mpr (Set.mem_range_self j)
    exact v _ (Finset.mem_union_right S m)
  choose w u using z
  have e : B.app g ∘ w = q := funext u
  refine ⟨w,(i _ ⟨h g,B.ld g⟩ p w).mp ?_⟩
  rwa [s,e]

theorem FiniteReflection.equations (v : FiniteReflection B J) : FiniteEquations B J :=
  fun ι _ s t => v ι ι _ (invariant_solves B s t)

theorem FiniteEquations.divides (h : FiniteEquations B J) : DividesFinite B J := by
  intro S
  let p : Option S → B.A := fun i => i.elim J Subtype.val
  let s : Option S → Expr (Option S) := fun i => .dot (.var none) (.var i)
  have w : Solves B s Expr.par (B.app J ∘ p) p := fun _ => rfl
  obtain ⟨q,t⟩ := h (Option S) s Expr.par p ⟨p,w⟩
  exact ⟨q none,t none,fun a ha => ⟨q (some ⟨a,ha⟩),t (some ⟨a,ha⟩)⟩⟩

theorem cancel_initial (L : Leveled) (a : (initial L).A) :
    Function.Injective ((initial L).app a) := by
  open RealizeQiUniversality in
    let j : (system L).A := gen L
    let v := RealizeQiUniversality.laws L
    intro b c h
    apply RealizeQiUniversality.injective L j v
    have f : Function.Injective (system L).act := fun _ _ e => Subtype.ext e
    apply left_cancel f (RealizeQiUniversality.realize L j v a)
    obtain ⟨a,rfl⟩ := RealizeQiUniversality.generated L a
    obtain ⟨b,rfl⟩ := RealizeQiUniversality.generated L b
    obtain ⟨c,rfl⟩ := RealizeQiUniversality.generated L c
    have p := congrArg (RealizeQiUniversality.realize L j v) h
    change RealizeQiUniversality.realize L j v (RealizeQiUniversality.build L (.app a b)) =
      RealizeQiUniversality.realize L j v (RealizeQiUniversality.build L (.app a c)) at p
    simp only [RealizeQiUniversality.eval_realize] at p ⊢
    exact p

theorem cancel_limit (z : D.A) [WellFoundedLT (Position z X)]
    (h : ∀ a, Function.Injective (D.app a)) (a : (algebra X z).A) :
    Function.Injective ((algebra X z).app a) := by
  have c : (arrows z X).Cancel := (maps z).cancel (fun _ => h _)
  intro b e w
  obtain ⟨F,a,b,e,rfl,rfl,rfl⟩ := (arrows z X).three (arrows z X) (arrows z X) a b e
  change app z _ _ = app z _ _ at w
  rw [app_put,app_put] at w
  exact congrArg ((arrows z X).put F) (h a ((arrows z X).injective c F w))

end Reflection

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.finite_reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.FiniteEquations.divides
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.cancel_initial
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Reflection.cancel_limit

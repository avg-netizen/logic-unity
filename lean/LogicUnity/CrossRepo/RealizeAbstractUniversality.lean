import LogicUnity.CrossRepo.RealizeAbstractRecovery
import LogicUnity.CrossRepo.LaverDoughertyJech

/-!
# The generator and its critical points in every well-ordered model

The threshold test identifies the exact role of F-total in arbitrary
order type. On the naturals it is equivalent to the existence of a
nonempty Track A embedding algebra. The canonical representation then
maps uniquely and injectively into every pointed embedding algebra.
-/

namespace LogicUnity.CrossRepo.RealizeAbstractTables
open LogicUnity.TrackA LaverFBridge AppDyadicCritical LaverDoughertyJech

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem u_eval (k : ℕ) : term E j (uL k) = uWord E j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [uL,term,ih]; rfl

theorem u_test (k n : ℕ) :
    evalL n (uL k) ≠ 2^n ↔ kappa E j k < gamma E j n := by
  rw [ne_eq,at_top E j,u_eval,crit_uWord,not_le]

theorem cofinal_iff : FTotal ↔ ∀ k, ∃ n, kappa E j k < gamma E j n := by
  simp only [FTotal,u_test E j]

theorem le_iff : Leveled ↔ ∀ a, ∃ n, E.crit (term E j a) < gamma E j n := by
  simp only [Leveled,laver_val_ne_zero,ne_eq,at_top E j,not_le]

theorem omega_forces (A : EmbeddingAlgebra ℕ) (a : A.A) : FTotal := by
  rw [cofinal_iff A a]
  exact fun k => ⟨kappa A a k + 1, (Nat.lt_succ_self _).trans_le (strict A a).le_apply⟩

/-- This formulation even permits an abstract carrier with repeated actions. -/
theorem omega_iff : FTotal ↔ ∃ A : EmbeddingAlgebra.{0,0} ℕ, Nonempty A.A := by
  constructor
  · intro f
    exact ⟨canonicalAlgebra (leveled_of_F f), ⟨Quotient.mk termSetoid .gen⟩⟩
  · rintro ⟨A,⟨a⟩⟩
    exact omega_forces A a

/-- The same equivalence with a faithful representation by maps. -/
theorem omega_faithful_iff :
    FTotal ↔ ∃ A : EmbeddingAlgebra.{0,0} ℕ, Nonempty A.A ∧ Function.Injective A.act := by
  constructor
  · intro f
    exact ⟨RealizeDyadicSlots.algebra (leveled_of_F f),⟨Quotient.mk termSetoid .gen⟩,
      RealizeDyadicSlots.slots_injective _⟩
  · rintro ⟨A,⟨a⟩,_⟩
    exact omega_forces A a

theorem rewrite_step {a b : LTerm} (s : LDStep a b) : term E j a = term E j b := by
  induction s with
  | dist => exact E.ld _ _ _
  | left _ _ ih => rw [term,term,ih]
  | right _ _ ih => rw [term,term,ih]

theorem rewrite_eq {a b : LTerm} (s : LDEq a b) : term E j a = term E j b := by
  induction s with
  | rel _ _ r => exact rewrite_step E j r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ia ib => exact ia.trans ib

variable (H : Leveled)

theorem free_tables (h : Leveled) : AInfFree :=
  dj_iv_to_i (dj_v_to_iv (dj_vi_to_v (fun a =>
    let ⟨n,e⟩ := h a
    ⟨n,(laver_val_ne_zero (n:=n) (t:=a)).mp e⟩)))

include H in
theorem free (a b : LTerm) :
    term E j a = term E j b ↔ LDEq a b :=
  ⟨fun h => free_tables H _ _ (faithful E j h),rewrite_eq E j⟩

def interpret : Canonical → E.A :=
  Quotient.lift (term E j) (fun a b h => rewrite_eq E j (free_tables H a b h))

theorem interpret_dot (a b : Canonical) :
    interpret E j H (canonDot a b) = E.app (interpret E j H a) (interpret E j H b) :=
  Quotient.inductionOn₂ a b (fun _ _ => rfl)

theorem interpret_inj : Function.Injective (interpret E j H) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b eq
  exact Quotient.sound (faithful E j (a:=a) (b:=b) eq)

theorem interpret_unique (f : Canonical → E.A) (base : f (Quotient.mk termSetoid .gen) = j)
    (prod : ∀ a b, f (canonDot a b) = E.app (f a) (f b)) :
    f = interpret E j H := by
  funext a
  refine Quotient.inductionOn a ?_
  intro w
  induction w with
  | gen => exact base
  | dot x y ix iy =>
    change f (canonDot (Quotient.mk termSetoid x) (Quotient.mk termSetoid y)) =
      interpret E j H (canonDot (Quotient.mk termSetoid x) (Quotient.mk termSetoid y))
    rw [prod,ix,iy,interpret_dot]

theorem interpret_crit (a : Canonical) :
    E.crit (interpret E j H a) = gamma E j (canonSig H a) :=
  Quotient.inductionOn a (identifies E j H)

theorem interpret_act (a : Canonical) (k : ℕ) :
    E.act (interpret E j H a) (gamma E j k) = gamma E j (canonAction H a k) :=
  Quotient.inductionOn a (fun w => acts E j H w k)

theorem image : Set.range (interpret E j H) = Set.range (term E j) := by
  ext a
  constructor
  · rintro ⟨t,rfl⟩
    exact Quotient.inductionOn t (fun w => ⟨w,rfl⟩)
  · rintro ⟨t,rfl⟩
    exact ⟨Quotient.mk termSetoid t,rfl⟩

include H in
theorem critical_image : Set.range (E.crit ∘ term E j) = Set.range (gamma E j) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(identifies E j H t).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨dyadic n,rfl⟩

include H in
theorem critical_order (a b : LTerm) :
    E.crit (term E j a) < E.crit (term E j b) ↔ sig H a < sig H b := by
  rw [identifies E j H,identifies E j H,(strict E j).lt_iff_lt]

end LogicUnity.CrossRepo.RealizeAbstractTables

#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.cofinal_iff
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.omega_iff
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.omega_faithful_iff
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.free
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.interpret_inj
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.interpret_unique
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.critical_image
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.interpret_act

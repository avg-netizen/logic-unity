import LogicUnity.CrossRepo.GenLos
import LogicUnity.CrossRepo.JointPinsInvariance

/-!
# Testing joint pins in an arbitrary presentation

The pointwise interpretation depends on finitely many coordinates. A
countable family of points therefore has a countable list of tests
ensuring agreement in both directions at all widths.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace RowLos

open GenLos JointPins
open CompletionLos (Keeps)

universe v w z

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {X : Type v} {D : Type w} [SemilatticeSup D] [OrderBot D]
  {P : Type z} [LinearOrder P]
  (G : Pres Ω X D P)

def point (n : ℕ) (x y : ℕ → P) : Prop :=
  G.AE {s | E n (vals G x s) (vals G y s)}

theorem supported [WellFoundedLT P] (n : ℕ) (x y : ℕ → P) :
    G.Supp (arv G x (n+1) ⊔ arv G y (n+1)) {s | E n (vals G x s) (vals G y s)} :=
  fun _ _ a h => E.congr h
    (fun i hi => vals_supp G x _ (G.agr_mono le_sup_left a) i (Nat.lt_succ_of_le hi))
    (fun i hi => vals_supp G y _ (G.agr_mono le_sup_right a) i (Nat.lt_succ_of_le hi))

theorem point.congr {n} {x y a b : ℕ → P} (h : point G n x y)
    (e : ∀ i ≤ n, x i = a i) (f : ∀ i ≤ n, y i = b i) : point G n a b :=
  G.ae_mono h fun s t => E.congr t
    (fun i hi => congrArg (G.val · s) (e i hi)) (fun i hi => congrArg (G.val · s) (f i hi))

theorem signed [WellFoundedLT P] (n : ℕ) (x y : ℕ → P) :
    G.AE {s | point G n x y ↔ E n (vals G x s) (vals G y s)} := by
  rcases G.supp_dich (supported G n x y) with h|h
  · exact h.mono fun _ t => iff_of_true h t
  exact h.mono fun _ t => iff_of_false (fun e => GenLos.Pres.AE.not_compl e h) t

abbrev Trial (A : Type*) := Σ n : ℕ, (Fin (n+1) → A) × (Fin (n+1) → A)

def read {A B : Type*} (f : A → B) {n : ℕ} (x : Fin (n+1) → A) : ℕ → B :=
  fun i => f (x ⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem read_up_to {A : Type*} {n : ℕ} {x : ℕ → A} {B : A → Prop}
    (h : ∀ i ≤ n, B (x i)) :
    ∃ u : Fin (n+1) → Subtype B, ∀ i ≤ n, read Subtype.val u i = x i := by
  refine ⟨fun i => ⟨x i,h i (Nat.le_of_lt_succ i.isLt)⟩,fun i hi => ?_⟩
  exact congrArg x (min_eq_left hi)

def tests {A : Type*} (f : A → P) (t : Trial A) : Set X :=
  {s | point G t.1 (read f t.2.1) (read f t.2.2) ↔
    E t.1 (vals G (read f t.2.1) s) (vals G (read f t.2.2) s)}

theorem tests_ae [WellFoundedLT P] {A : Type*} (f : A → P) (t : Trial A) : G.AE (tests G f t) :=
  signed G _ _ _

end RowLos

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.point.congr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.read_up_to
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.RowLos.tests_ae

import LogicUnity.CrossRepo.PointerCoverGrade

/-!
# All positions in the moving compiler retain the BO seed
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)
variable {S : ℕ → Pat}

namespace Four

def High (a : Four) := ∀ {T : ℕ → Pat} {F : K → K}, Jumps T F → coreBound ≤ a.val F

def Safe : Four → Prop
  | .atom _ => True
  | .branch i a b c => Safe a ∧ Safe b ∧ Safe c ∧ (i=2 → High a)

theorem safe_expand {a : Four} {m : ℕ → Leaf Four}
    (u : Safe a) (v : ∀ i, Safe (m i).2) (s : Script) : Safe (plug (expand a m s)) := by
  induction s generalizing m with
  | nil => trivial
  | say i =>
    rw [expand]
    have p := v i
    generalize m i = w at *
    obtain ⟨j,y⟩ := w
    rw [plug]
    split_ifs <;> trivial
  | seq s t p q => exact ⟨p v,q v,trivial,fun h => absurd h (by decide)⟩
  | loop s t p q =>
    rw [expand]
    split
    · exact ⟨p v,q (m:=fun _ => (1,a)) (fun _ => u),trivial,fun h => absurd h (by decide)⟩
    trivial

theorem safe_weighted {η : ℕ → Four} (v : ∀ i, Safe (η i)) (d : ℕ) (w : Word) :
    Safe (plug (weighted d η w)) := by
  apply safe_expand (v 0)
  intro i
  rw [symbols]
  split <;> exact v _

end Four

theorem Mixed.rooted (p : Mixed) : Four.High p.shape ∧ Four.Safe p.shape := by
  induction p with
  | seed => exact ⟨fun _ => le_rfl,trivial⟩
  | raise t a =>
    exact ⟨fun g => (a.1 g).trans (Four.parts g 3 _ _ _).2.2,
      trivial,trivial,a.2,fun h => absurd h (by decide)⟩
  | move p q d kids w a b c =>
    refine ⟨fun g => (a.1 g).trans (Four.parts g 2 _ _ _).1,a.2,b.2,?_,fun _ => a.1⟩
    apply Four.safe_weighted
    intro i
    rw [Diagram.fill]
    split
    · exact (c _).2
    trivial

#print axioms Four.safe_weighted
#print axioms Mixed.rooted

end
end LogicUnity.CrossRepo.PointerCover.Stack

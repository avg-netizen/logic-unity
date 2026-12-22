import LogicUnity.CrossRepo.PointerCoverSubstitution
import LogicUnity.CrossRepo.PointerCoverAll

/-!
# Rank-preserving expansion to binary terms with weighted leaves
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

/-- The three kinds of leaves are zero, one and a block label. -/
abbrev Leaf (A : Type u) := Fin 3 × A

def amountOf (f : A → K) (p : Leaf A) : K :=
  if p.1 = 0 then 0 else if p.1 = 1 then 1 else f p.2

def expand (a : A) (m : ℕ → Leaf A) : Script → Term (Leaf A)
  | .nil => .atom (0,a)
  | .say p => .atom (m p)
  | .seq s t => .pair 0 (expand a m s) (expand a m t)
  | .loop s t => if s.live then .pair 1 (expand a m s) (expand a (fun _ => (1,a)) t)
    else .atom (0,a)

theorem vanishes (m : ℕ → K) (x : Script) (l : x.live = false) :
    eval m x = 0 := by
  induction x with
  | nil => rfl
  | say p => contradiction
  | seq s t h k =>
    obtain ⟨v,w⟩ := Bool.or_eq_false_iff.mp l
    change eval m s + eval m t = 0
    rw [h v,k w,zero_add]
  | loop s a h _ =>
    rw [eval,h l,up,rep_ord,zero_mul]

theorem grows {m : ℕ → K} (g : ∀ i, 0 < m i) (x : Script) (l : x.live = true) :
    0 < eval m x := by
  induction x with
  | nil => contradiction
  | say p => exact g p
  | seq s t h k =>
    rcases Bool.or_eq_true_iff.mp l with v|w
    · exact (h v).trans_le (first ..)
    exact (k w).trans_le (last ..)
  | loop s a h _ => exact (h l).trans_le (into ..)

theorem expansion (a : A) (m : ℕ → Leaf A) (g : ∀ i, 0 < amountOf f (m i)) (x : Script) :
    (expand a m x).value (amountOf f) = eval (amountOf f ∘ m) x := by
  induction x generalizing m with
  | nil | say => rfl
  | seq s t h k => rw [expand,Term.value,h _ g,k _ g];rfl
  | loop s t h k =>
    rw [expand]
    cases p : live s with
    | false => rw [eval,vanishes _ s p,up,rep_ord,zero_mul];rfl
    | true =>
      have w : 1 ≤ eval (amountOf f ∘ m) s := by
        simpa using Order.succ_le_iff.mpr (grows (m:=amountOf f ∘ m) g s p)
      have v := k (fun _ => (1,a)) (fun _ => show (0:K) < 1 from zero_lt_one)
      change _ = eval (fun _ => (1:K)) t at v
      rw [eval_one] at v
      simp only [if_true,Term.value,h _ g,v,Term.op,one_ne_zero,if_false,max_eq_right w,
        eval,up,rep_ord]

def symbols (d : ℕ) (η : ℕ → A) (p : ℕ) : Leaf A :=
  if p < d then (2,η p) else (1,η 0)

def weighted (d : ℕ) (η : ℕ → A) (w : Word) : Term (Leaf A) :=
  expand (η 0) (symbols d η) (read d w)

theorem weighted_val (g : ∀ p < d, 0 < f (η p)) (w : Word) :
    (weighted d η w).value (amountOf f) = amount (f ∘ η) d w := by
  have e : amountOf f ∘ symbols d η = rates d (f ∘ η) := by
    funext p
    unfold Function.comp symbols rates
    split <;> rfl
  have pos (p : ℕ) : 0 < amountOf f (symbols d η p) := by
    rw [←Function.comp_apply (f:=amountOf f),e,rates]
    split
    · exact g p (by assumption)
    exact zero_lt_one
  rw [weighted,expansion _ _ pos,e]
  rfl

#print axioms expansion
#print axioms weighted_val

end
end LogicUnity.CrossRepo.PointerCover.Stack

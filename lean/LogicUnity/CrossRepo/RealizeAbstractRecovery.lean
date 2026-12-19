import LogicUnity.CrossRepo.RealizeAbstractTables
import LogicUnity.CrossRepo.RealizeDyadicSlots

/-!
# Recovering a table from one critical-point test

Starting with a, repeatedly apply the current element to j. The first
time its critical point is at least γₙ is exactly 2ⁿ minus the value of
a in the nth table. In particular the local quotient is exact on all
words in the generator, including in transfinite models.
-/

namespace LogicUnity.CrossRepo.RealizeAbstractTables
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeAbstractRestriction RealizeDyadicSlots

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

theorem at_top (n : ℕ) (w : LTerm) :
    evalL n w = 2^n ↔ gamma E j n ≤ E.crit (term E j w) := by
  constructor
  · intro e
    by_contra! l
    have a := table E j n l w
    rw [e] at a
    exact l.ne (a.crit (.inl le_rfl))
  · intro h
    obtain ⟨p,b⟩ := evalL_range n w
    rcases b.eq_or_lt with e|l
    · exact e
    have u := ladder E j n _ p l
    exact (u.not_ge ((table E j n u w).crit (.inr le_rfl) ▸ h)).elim

def spin (a : LTerm) : ℕ → LTerm
  | 0 => a
  | k+1 => .dot (spin a k) .gen

theorem spin_read (n : ℕ) (a : LTerm) (k : ℕ) (h : k ≤ 2^n - evalL n a) :
    evalL n (spin a k) = evalL n a + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change value (2^n) (evalL n (spin a k)) 1 = _
    rw [ih (by omega),(value_source _).first (by have := evalL_range n a; omega) (by omega)]
    omega

theorem first_cross (n : ℕ) (a : LTerm) :
    IsLeast {k | gamma E j n ≤ E.crit (term E j (spin a k))} (2^n - evalL n a) := by
  have b := (evalL_range n a).2
  constructor
  · exact (at_top E j _ _).mp ((spin_read n a _ le_rfl).trans (Nat.add_sub_of_le b))
  · intro k h
    by_contra! l
    have d := (at_top E j n _).mpr h
    rw [spin_read n a k l.le] at d
    omega

theorem spin_back (n k : ℕ) {a b : LTerm}
    (e : evalL n (spin a k) = evalL n (spin b k)) : evalL n a = evalL n b := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (first_injective (t := spin a k) (w := spin b k) e)

theorem spin_agree {γ : α} {a b : LTerm}
    (e : Agree E γ (term E j a) (term E j b)) (k : ℕ) :
    Agree E γ (term E j (spin a k)) (term E j (spin b k)) := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih.right j

theorem exact_table (n : ℕ) (a b : LTerm) :
    evalL n a = evalL n b ↔
      ∀ γ < gamma E j n, Agree E γ (term E j a) (term E j b) := by
  refine ⟨fun h _ l => equal E j n l h, ?_⟩
  intro e
  let k := 2^n - evalL n a
  have h : gamma E j n ≤ E.crit (term E j (spin a k)) := (first_cross E j n a).1
  have d : gamma E j n ≤ E.crit (term E j (spin b k)) := by
    by_contra! l
    exact l.not_ge (h.trans_eq ((spin_agree E j (e _ l) k).crit (.inr le_rfl)))
  exact spin_back n k (((at_top E j _ _).mpr h).trans ((at_top E j _ _).mpr d).symm)

theorem faithful {a b : LTerm} (e : term E j a = term E j b) : Observes a b :=
  fun n => (exact_table E j n _ _).mpr fun _ _ => by rw [e]; exact .refl _ _

theorem first_table (n : ℕ) (w : LTerm)
    (z : evalL n w = 2^n) (nz : evalL (n+1) w ≠ 2^(n+1)) :
    evalL (n+1) w = 2^n := by
  obtain ⟨p,b⟩ := evalL_range (n+1) w
  obtain ⟨k,e⟩ := (eval_dvd w (Nat.le_succ n)).mpr z
  have h : k < 2 := by
    by_contra! g
    have t := Nat.mul_le_mul_left (2^n) g
    rw [← e,← pow_succ] at t
    exact nz (b.antisymm t)
  have ne : k ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at e
    exact p.ne' e
  rw [e,show k = 1 by omega,Nat.mul_one]

theorem exact_at (n : ℕ) (w : LTerm)
    (z : evalL n w = 2^n) (nz : evalL (n+1) w ≠ 2^(n+1)) :
    E.crit (term E j w) = gamma E j n := by
  have l := strict E j (Nat.lt_succ_self n)
  have a := table E j (n+1) l w
  rw [first_table n w z nz] at a
  exact a.crit (.inr le_rfl)

theorem identifies (H : Leveled) (w : LTerm) :
    E.crit (term E j w) = gamma E j (sig H w) := by
  apply exact_at
  · exact (sig_zero H _ _).mpr le_rfl
  · exact fun h => (Nat.not_succ_le_self _) ((sig_zero H _ _).mp h)

theorem acts (H : Leveled) (w : LTerm) (k : ℕ) :
    E.act (term E j w) (gamma E j k) = gamma E j (action H w k) := by
  rw [action,← identifies E j H,term,E.crit_app]
  rfl

end LogicUnity.CrossRepo.RealizeAbstractTables

#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.at_top
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.first_cross
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.exact_table
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.faithful
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.identifies
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.acts

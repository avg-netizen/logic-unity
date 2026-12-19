import LogicUnity.CrossRepo.RealizeAbstractRestriction

/-!
# The finite Laver tables inside an abstract embedding algebra

Dougherty–Jech, Propositions 5.7, 8.2 and 8.3. No assumption on the
order type, no freeness assumption, no use of F-total.
-/

namespace LogicUnity.CrossRepo.RealizeAbstractTables

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeAbstractRestriction

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

def term : LTerm → E.A
  | .gen => j
  | .dot a b => E.app (term a) (term b)

def num (m : ℕ) : E.A := term E j (shiftWord (m-1))

def gamma (n : ℕ) : α := E.crit (num E j (2^n))

theorem one : num E j 1 = j := rfl

theorem succ {m : ℕ} (p : 0 < m) : num E j (m+1) = E.app (num E j m) j := by
  cases m with
  | zero => contradiction
  | succ m => rfl

theorem kappa_app (a b : E.A) (n : ℕ) :
    kappa E (E.app a b) n = E.act a (kappa E b n) := by
  induction n with
  | zero => exact E.crit_app a b
  | succ n ih => rw [kappa,ih,E.act_app]; rfl

theorem kappa_term (a : LTerm) (n : ℕ) : kappa E j n ≤ kappa E (term E j a) n := by
  induction a with
  | gen => exact le_rfl
  | dot a b _ ib =>
    rw [term,kappa_app]
    exact ib.trans (E.act_strictMono _).le_apply

theorem app_bound (a b : E.A) (δ : α) :
    E.act (E.app a b) δ ≤ E.act a (E.act b δ) := by
  rw [← E.act_app]
  exact (E.act_strictMono _).monotone (E.act_strictMono _).le_apply

def size : LTerm → ℕ
  | .gen => 1
  | .dot a b => size b + size a

theorem term_bound (a : LTerm) (n : ℕ) :
    E.act (term E j a) (kappa E j n) ≤ kappa E j (n + size a) := by
  induction a generalizing n with
  | gen => exact le_rfl
  | dot a b ia ib =>
    rw [term,size,← Nat.add_assoc]
    exact (app_bound E _ _ _).trans (((E.act_strictMono _).monotone (ib n)).trans (ia _))

theorem crit_bound (a : LTerm) :
    E.crit (term E j a) < kappa E j (size a) := by
  induction a with
  | gen => exact E.crit_lt j
  | dot a b _ ib =>
    rw [term,E.crit_app,size]
    exact ((E.act_strictMono _) ib).trans_le (term_bound E j a _)

theorem moves (a b : LTerm) (le : E.crit (term E j a) ≤ E.crit (term E j b)) :
    E.crit (term E j b) < E.act (term E j a) (E.crit (term E j b)) := by
  by_contra! h
  have u (n : ℕ) : kappa E (term E j a) n ≤ E.crit (term E j b) := by
    induction n with
    | zero => exact le
    | succ n ih => exact ((E.act_strictMono _).monotone ih).trans h
  exact (crit_bound E j b).not_ge ((kappa_term E j a _).trans (u _))

variable {γ : α}

/-- The multiplication table follows from the defining row recursion.
No residue computation at any particular finite size is required. -/
theorem table_mul (N : ℕ) (high : γ < E.crit (num E j N))
    (a b : ℕ) (ap : 0 < a) (aN : a ≤ N) (bp : 0 < b) (bN : b ≤ N) :
    Agree E γ (E.app (num E j a) (num E j b)) (num E j (value N a b)) := by
  rcases aN.eq_or_lt with eq|lt
  · subst a
    rw [(value_source N).top bp bN]
    exact drop high _
  · cases b with
    | zero => contradiction
    | succ b =>
      by_cases bz : b = 0
      · subst b
        rw [(value_source N).first ap lt,succ E j ap,one]
        exact .refl _ _
      have pos : 0 < b := Nat.pos_of_ne_zero bz
      have bl : b < N := bN
      obtain ⟨p,u,g⟩ := value_range ap lt.le pos bl.le
      rw [succ E j pos,E.ld,(value_source N).next ap lt pos bl,← succ E j ap]
      apply ((table_mul N high a b ap lt.le pos bl.le).right _).trans
      exact table_mul N high _ _ p u (by omega) lt
termination_by (N - a, b)
decreasing_by
  · omega
  · have := g lt
    omega

theorem table (n : ℕ) (high : γ < gamma E j n) (w : LTerm) :
    Agree E γ (term E j w) (num E j (evalL n w)) := by
  induction w with
  | gen => exact .refl _ _
  | dot a b ia ib =>
    exact (ia.app ib).trans (table_mul E j (2^n) high _ _
      (evalL_range n a).1 (evalL_range n a).2 (evalL_range n b).1 (evalL_range n b).2)

theorem equal (n : ℕ) (high : γ < gamma E j n) {a b : LTerm}
    (eq : evalL n a = evalL n b) : Agree E γ (term E j a) (term E j b) :=
  (table E j n high a).trans (by rw [eq]; exact (table E j n high b).symm)

theorem upper (n : ℕ) (small : ∀ m, 0 < m → m < 2^n → E.crit (num E j m) < gamma E j n)
    (m : ℕ) (p : 0 < m) (l : m < 2^n) :
    E.crit (num E j (2^n+m)) < gamma E j n := by
  have h := small m p l
  have e : evalL n (shiftWord (2^n+m-1)) = m := by
    rw [shiftWord_eval,Nat.sub_add_cancel (by omega)]
    unfold PositiveResidue
    rw [show 2^n+m-1 = 2^n+(m-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    omega
  have d := table E j n h (shiftWord (2^n+m-1))
  rw [e] at d
  exact (d.crit (.inr le_rfl)).trans_lt h

theorem wrap (n : ℕ) (small : ∀ m, 0 < m → m < 2^n → E.crit (num E j m) < gamma E j n)
    (m : ℕ) (p : 0 < m) (l : m ≤ 2^n) :
    Agree E (gamma E j n) (num E j (2^n+m)) (E.app (num E j (2^n)) (num E j m)) := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [← Nat.add_assoc,succ E j (by have := Nat.two_pow_pos n; omega)]
    by_cases z : m = 0
    · subst m
      exact .refl _ _
    have mp : 0 < m := Nat.pos_of_ne_zero z
    have g : gamma E j n < E.act (num E j (2^n+m)) (gamma E j n) :=
      moves E j _ _ (upper E j n small m mp l).le
    have big : gamma E j n < E.crit (E.app (num E j (2^n+m)) (num E j (2^n))) := by
      rw [E.crit_app]
      exact g
    rw [succ E j mp,E.ld]
    refine Agree.trans ?_ ((ih mp (by omega)).right _)
    rw [E.ld]
    exact (drop big _).symm

theorem ladder (n : ℕ) :
    ∀ m, 0 < m → m < 2^n → E.crit (num E j m) < gamma E j n := by
  induction n with
  | zero => intro m p l; simp at l; omega
  | succ n ih =>
    have h := wrap E j n ih (2^n) (Nat.two_pow_pos _) le_rfl
    have s : gamma E j n < gamma E j (n+1) := by
      by_contra! bad
      unfold gamma at bad
      rw [pow_succ,Nat.mul_two] at bad
      have e := h.crit (.inl bad)
      rw [E.crit_app] at e
      exact (E.crit_lt _).not_ge (e.symm.trans_le bad)
    intro m p b
    rw [pow_succ,Nat.mul_two] at b
    rcases lt_trichotomy m (2^n) with lo|eq|hi
    · exact (ih m p lo).trans s
    · subst m; exact s
    · rw [show m = 2^n+(m-2^n) by omega]
      exact (upper E j n ih _ (by omega) (by omega)).trans s

theorem strict : StrictMono (gamma E j) :=
  strictMono_nat_of_lt_succ fun n => ladder E j (n+1) (2^n) (Nat.two_pow_pos _)
    (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (Nat.lt_succ_self _))

end LogicUnity.CrossRepo.RealizeAbstractTables

#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.moves
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.table
#print axioms LogicUnity.CrossRepo.RealizeAbstractTables.strict

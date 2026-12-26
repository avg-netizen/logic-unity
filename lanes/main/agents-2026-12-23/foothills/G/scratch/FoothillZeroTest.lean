import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic

/-!
# One stack beside a counter that is tested for zero: no bound

A configuration is a state, a stack over two letters and a number. A step reads the state, the top
letter and whether the counter is zero, and writes a new state and a word, takes at most one from
the counter and adds any number. For every well-founded relation `T` on the natural numbers there
is a terminating system of this kind with two states whose ranks are at least those of `T`
(`rank_le`). This is stronger than `FoothillTwoStacks`: one of the two stacks has one letter only.

The number `x` stands on the stack. It is moved to the counter. Then any pair `x', y` with
`T y x'` is written on the stack, and the counter is compared with `x'`. The test for zero is
needed at the end of the comparison. Without it there is a bound, see `FoothillCounter`.
-/

namespace LogicUnity.FoothillZeroTest

open Ordinal

/-- One step from `c` to `d`. The rule sees the state, the top letter and whether the counter is
zero; it gives the new state, a word, how much is taken away (`0` or `1`) and how much is added. -/
def Step {Q B : Type*} (R : Q → Option B → Prop → Q → List B → Fin 2 → ℕ → Prop)
    (d c : Q × List B × ℕ) : Prop :=
  ∃ p w δ μ, R c.1 c.2.1.head? (c.2.2 = 0) p w δ μ ∧ (δ : ℕ) ≤ c.2.2 ∧
    d = (p, w ++ c.2.1.tail, c.2.2 - δ + μ)

/-- The number `n` as a word; the letter `false` separates. -/
def num (n : ℕ) : List Bool := List.replicate n true

/-- The state `false` moves the stack to the counter, the state `true` compares. -/
inductive Rule (T : ℕ → ℕ → Prop) : Bool → Option Bool → Prop → Bool → List Bool → Fin 2 → ℕ → Prop
  | move (z) : Rule T false (some true) z false [] 0 1
  | guess (z x y) (h : T y x) : Rule T false none z true (num x ++ false :: num y) 0 0
  | compare (z) : Rule T true (some true) z true [] 1 0
  | done (z : Prop) (h : z) : Rule T true (some false) z false [] 0 0

variable {T : ℕ → ℕ → Prop}

theorem step_move (s : List Bool) (n : ℕ) : Step (Rule T) (false, s, n + 1) (false, true :: s, n) :=
  ⟨_, _, _, _, .move _, by simp, by simp⟩

theorem step_guess {x y : ℕ} (h : T y x) (n : ℕ) :
    Step (Rule T) (true, num x ++ false :: num y, n) (false, [], n) :=
  ⟨_, _, _, _, .guess _ x y h, by simp, by simp⟩

theorem step_compare (s : List Bool) (n : ℕ) :
    Step (Rule T) (true, s, n) (true, true :: s, n + 1) :=
  ⟨_, _, _, _, .compare _, by simp, by simp⟩

theorem step_done (s : List Bool) : Step (Rule T) (false, s, 0) (true, false :: s, 0) :=
  ⟨_, _, _, _, .done _ rfl, by simp, by simp⟩

theorem step_false {d : Bool × List Bool × ℕ} {s : List Bool} {n : ℕ}
    (h : Step (Rule T) d (false, s, n)) :
    (∃ s', s = true :: s' ∧ d = (false, s', n + 1)) ∨
      (s = [] ∧ ∃ x y, T y x ∧ d = (true, num x ++ false :: num y, n)) := by
  obtain ⟨p, w, δ, μ, h, -, rfl⟩ := h
  rcases s with _ | ⟨a, s⟩
  · cases h with
    | guess _ x y h => exact .inr ⟨rfl, x, y, h, by simp⟩
  · simp only [List.head?_cons] at h
    cases h with
    | move => exact .inl ⟨s, rfl, by simp⟩

theorem step_true {d : Bool × List Bool × ℕ} {s : List Bool} {n : ℕ}
    (h : Step (Rule T) d (true, s, n)) :
    (∃ s' n', s = true :: s' ∧ n = n' + 1 ∧ d = (true, s', n')) ∨
      (∃ s', s = false :: s' ∧ n = 0 ∧ d = (false, s', 0)) := by
  obtain ⟨p, w, δ, μ, h, h', rfl⟩ := h
  rcases s with _ | ⟨a, s⟩
  · cases h
  · simp only [List.head?_cons] at h
    cases h with
    | compare =>
      simp only [Fin.val_one] at h'
      exact .inl ⟨s, n - 1, rfl, by omega, by simp⟩
    | done _ hz =>
      have hz' : n = 0 := hz
      subst hz'
      exact .inr ⟨s, rfl, rfl, by simp⟩

theorem acc_true (s : List Bool) (n : ℕ)
    (h : ∀ s', s = num n ++ false :: s' → Acc (Step (Rule T)) (false, s', 0)) :
    Acc (Step (Rule T)) (true, s, n) := by
  induction s generalizing n with
  | nil =>
    refine ⟨_, fun d hd => ?_⟩
    rcases step_true hd with ⟨_, _, h1, -⟩ | ⟨_, h1, -⟩ <;> exact absurd h1 (by simp)
  | cons a s ih =>
    refine ⟨_, fun d hd => ?_⟩
    rcases step_true hd with ⟨s', n', h1, rfl, rfl⟩ | ⟨s', h1, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ : a = true ∧ s = s' := by simpa using h1
      exact ih n' fun t ht => h t (by rw [ht]; rfl)
    · exact h s' (by rw [h1]; rfl)

theorem num_split {m n : ℕ} {u v : List Bool} (h : num m ++ false :: u = num n ++ false :: v) :
    m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl, by simpa [num] using h⟩
    | succ n => simp [num, List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [num, List.replicate_succ] at h
    | succ n =>
      obtain ⟨h1, h2⟩ := ih (n := n) (by simpa [num, List.replicate_succ] using h)
      exact ⟨by rw [h1], h2⟩

/-- The system terminates. -/
theorem wf (hT : WellFounded T) : WellFounded (Step (Rule T)) := by
  have hmove : ∀ y n, Acc (Step (Rule T)) (false, [], n + y) →
      Acc (Step (Rule T)) (false, num y, n) := by
    intro y
    induction y with
    | zero => exact fun n h => h
    | succ y ih =>
      refine fun n h => ⟨_, fun d hd => ?_⟩
      rcases step_false hd with ⟨s', h1, rfl⟩ | ⟨h1, -⟩
      · obtain rfl : num y = s' := by simpa [num, List.replicate_succ] using h1
        exact ih _ (by rwa [Nat.add_right_comm, Nat.add_assoc])
      · simp [num, List.replicate_succ] at h1
  have h1 : ∀ n, Acc (Step (Rule T)) (false, [], n) := by
    intro n
    induction n using hT.induction with
    | _ n ih =>
      refine ⟨_, fun d hd => ?_⟩
      rcases step_false hd with ⟨_, h1, -⟩ | ⟨-, x, y, hy, rfl⟩
      · exact absurd h1 (by simp)
      · refine acc_true _ _ fun s' h2 => ?_
        obtain ⟨rfl, rfl⟩ := num_split h2
        exact hmove y 0 (by rw [Nat.zero_add]; exact ih y hy)
  have h2 : ∀ s n, Acc (Step (Rule T)) (false, s, n) := by
    intro s
    induction s with
    | nil => exact h1
    | cons a s ih =>
      refine fun n => ⟨_, fun d hd => ?_⟩
      rcases step_false hd with ⟨s', h3, rfl⟩ | ⟨h3, -⟩
      · obtain ⟨-, rfl⟩ : a = true ∧ s = s' := by simpa using h3
        exact ih _
      · exact absurd h3 (by simp)
  refine ⟨fun ⟨p, s, n⟩ => ?_⟩
  cases p
  · exact h2 s n
  · exact acc_true s n fun s' _ => h2 s' 0

/-- **Two states, two letters, one counter with a test for zero: the ranks are at least those of
`T`.** -/
theorem rank_le (hT : WellFounded T) (x : ℕ) :
    (hT.apply x).rank ≤ ((wf hT).apply (false, num x, 0)).rank := by
  haveI : IsWellFounded _ (Step (Rule T)) := ⟨wf hT⟩
  have h3 : ∀ {a b}, Relation.TransGen (Step (Rule T)) a b →
      IsWellFounded.rank (Step (Rule T)) a < IsWellFounded.rank (Step (Rule T)) b := by
    intro a b h
    induction h with
    | single h => exact IsWellFounded.rank_lt_of_rel h
    | tail _ h ih => exact ih.trans (IsWellFounded.rank_lt_of_rel h)
  have hmove : ∀ y n, Relation.ReflTransGen (Step (Rule T)) (false, [], n + y) (false, num y, n) := by
    intro y
    induction y with
    | zero => exact fun n => .refl
    | succ y ih =>
      intro n
      have := ih (n + 1)
      rw [Nat.add_right_comm, Nat.add_assoc] at this
      exact .tail this (step_move (num y) n)
  have hcomp : ∀ x s, Relation.TransGen (Step (Rule T)) (false, s, 0)
      (true, num x ++ false :: s, x) := by
    intro x s
    induction x with
    | zero => exact .single (step_done s)
    | succ x ih => exact .tail ih (step_compare _ x)
  induction x using hT.induction with
  | _ x ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun y => Order.succ_le_of_lt ((ih y.1 y.2).trans_lt ?_)
    have h4 := hmove x 0
    rw [Nat.zero_add] at h4
    exact h3 (((hcomp x (num y.1)).tail (step_guess y.2 x)).trans_left h4)

end LogicUnity.FoothillZeroTest


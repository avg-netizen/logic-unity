import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic

/-!
# With two stacks a fixed width reaches every countable ordinal

The systems here are those of `FoothillStack`, with two stacks instead of one: a step reads the
state and the two top letters, and replaces them by a new state and two words. For every
well-founded relation `T` on the natural numbers there is a terminating system with four states
and two letters whose ranks are at least those of `T` (`rank_le`). The number of states and
letters does not depend on `T`; with one stack the ranks would stay below `ω ^ 8`.

The system guesses and compares. On one stack stands `x`, the other is empty. A step writes any
pair `x', y` with `T y x'` on the empty stack, `x'` on top. Then `x` and `x'` are compared letter
by letter, and if they are equal, `y` is left.
-/

namespace LogicUnity.FoothillTwoStacks

open Ordinal

/-- One step from `c` to `d`; `R` sees the state and the two top letters. -/
def Step {Q B : Type*} (R : Q → Option B → Option B → Q → List B → List B → Prop)
    (d c : Q × List B × List B) : Prop :=
  ∃ p v w, R c.1 c.2.1.head? c.2.2.head? p v w ∧ d = (p, v ++ c.2.1.tail, w ++ c.2.2.tail)

/-- The number `n` as a word; the letter `false` separates. -/
def num (n : ℕ) : List Bool := List.replicate n true

/-- The rules. A state is a pair: which stack holds the number, and whether a comparison is going
on. For the side `true` the roles of the stacks are exchanged. -/
def Rule (T : ℕ → ℕ → Prop) (q : Bool × Bool) (s t : Option Bool) (p : Bool × Bool)
    (v w : List Bool) : Prop :=
  let a := if q.1 then t else s
  let b := if q.1 then s else t
  let v' := if q.1 then w else v
  let w' := if q.1 then v else w
  (q.2 = false ∧ b = none ∧ p = (q.1, true) ∧ v' = a.toList ∧
    ∃ x y, T y x ∧ w' = num x ++ false :: num y) ∨
  (q.2 = true ∧ a = some true ∧ b = some true ∧ p = q ∧ v' = [] ∧ w' = []) ∨
  (q.2 = true ∧ a = none ∧ b = some false ∧ p = (!q.1, false) ∧ v' = [] ∧ w' = [])

/-- The configuration with `s` on the stack that holds the number and `t` on the other one. -/
def conf (side mode : Bool) (s t : List Bool) : (Bool × Bool) × List Bool × List Bool :=
  if side then ((side, mode), t, s) else ((side, mode), s, t)

theorem conf_surj (c : (Bool × Bool) × List Bool × List Bool) : ∃ i m s t, c = conf i m s t := by
  obtain ⟨⟨i, m⟩, s, t⟩ := c
  cases i
  · exact ⟨false, m, s, t, rfl⟩
  · exact ⟨true, m, t, s, rfl⟩

variable {T : ℕ → ℕ → Prop}

theorem step_iff (i m : Bool) (s t : List Bool) (d : (Bool × Bool) × List Bool × List Bool) :
    Step (Rule T) d (conf i m s t) ↔
      (m = false ∧ t = [] ∧ ∃ x y, T y x ∧ d = conf i true s (num x ++ false :: num y)) ∨
      (m = true ∧ ∃ s' t', s = true :: s' ∧ t = true :: t' ∧ d = conf i true s' t') ∨
      (m = true ∧ s = [] ∧ ∃ t', t = false :: t' ∧ d = conf (!i) false t' []) := by
  constructor
  · rintro ⟨p, v, w, h, rfl⟩
    cases i <;> rcases s with _ | ⟨a, s⟩ <;> rcases t with _ | ⟨b, t⟩ <;>
      simp only [conf, Rule, List.head?_nil, List.head?_cons, if_true, if_false,
        Bool.false_eq_true] at h ⊢ <;>
      rcases h with ⟨h1, h2, rfl, h3, x, y, hT, h4⟩ | ⟨h1, h2, h3, rfl, rfl, rfl⟩ |
        ⟨h1, h2, h3, rfl, rfl, rfl⟩ <;>
      simp_all
    all_goals exact ⟨x, y, hT, rfl⟩
  · rintro (⟨rfl, rfl, x, y, hT, rfl⟩ | ⟨rfl, s', t', rfl, rfl, rfl⟩ | ⟨rfl, rfl, t', rfl, rfl⟩)
    · cases i
      · exact ⟨(false, true), s.head?.toList, num x ++ false :: num y,
          Or.inl ⟨rfl, rfl, rfl, rfl, x, y, hT, rfl⟩, by cases s <;> simp [conf]⟩
      · exact ⟨(true, true), num x ++ false :: num y, s.head?.toList,
          Or.inl ⟨rfl, rfl, rfl, rfl, x, y, hT, rfl⟩, by cases s <;> simp [conf]⟩
    · cases i
      · exact ⟨(false, true), [], [], Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩
      · exact ⟨(true, true), [], [], Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩
    · cases i
      · exact ⟨(true, false), [], [], Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩
      · exact ⟨(false, false), [], [], Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩

/-- A comparison ends, if what it can leave behind ends. -/
theorem acc_compare (i : Bool) (s t : List Bool)
    (h : ∀ n t', s = num n → t = num n ++ false :: t' →
      Acc (Step (Rule T)) (conf (!i) false t' [])) : Acc (Step (Rule T)) (conf i true s t) := by
  induction s generalizing t with
  | nil =>
    refine ⟨_, fun d hd => ?_⟩
    rw [step_iff] at hd
    rcases hd with ⟨h1, -⟩ | ⟨-, s', t', h1, -⟩ | ⟨-, -, t', rfl, rfl⟩
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact h 0 t' rfl rfl
  | cons a s ih =>
    refine ⟨_, fun d hd => ?_⟩
    rw [step_iff] at hd
    rcases hd with ⟨h1, -⟩ | ⟨-, s', t', h1, rfl, rfl⟩ | ⟨-, h1, -⟩
    · exact absurd h1 (by simp)
    · obtain ⟨rfl, rfl⟩ : a = true ∧ s = s' := by simpa using h1
      refine ih t' fun n u h2 h3 => h (n + 1) u ?_ ?_
      · rw [h2]; rfl
      · rw [h3]; rfl
    · exact absurd h1 (by simp)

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
  have h1 : ∀ x i, Acc (Step (Rule T)) (conf i false (num x) []) := by
    intro x
    induction x using hT.induction with
    | _ x ih =>
      refine fun i => ⟨_, fun d hd => ?_⟩
      rw [step_iff] at hd
      rcases hd with ⟨-, -, x', y, hy, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · refine acc_compare i _ _ fun n t' h2 h3 => ?_
        obtain ⟨rfl, rfl⟩ := num_split h3
        have : x = x' := by simpa [num] using congrArg List.length h2
        subst this
        exact ih y hy _
      · exact absurd h1 (by simp)
      · exact absurd h1 (by simp)
  have h2 : ∀ i s t, Acc (Step (Rule T)) (conf i false s t) := by
    refine fun i s t => ⟨_, fun d hd => ?_⟩
    rw [step_iff] at hd
    rcases hd with ⟨-, rfl, x', y, hy, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · refine acc_compare i _ _ fun n t' _ h3 => ?_
      obtain ⟨rfl, rfl⟩ := num_split h3
      exact h1 y _
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
  refine ⟨fun c => ?_⟩
  obtain ⟨i, m, s, t, rfl⟩ := conf_surj c
  cases m
  · exact h2 i s t
  · exact acc_compare i s t fun n t' _ _ => h2 _ _ _

theorem reach (i : Bool) (n : ℕ) (u : List Bool) :
    Relation.TransGen (Step (Rule T)) (conf (!i) false u [])
      (conf i true (num n) (num n ++ false :: u)) := by
  induction n with
  | zero => exact .single ((step_iff _ _ _ _ _).2 (Or.inr (Or.inr ⟨rfl, rfl, u, rfl, rfl⟩)))
  | succ n ih =>
    exact .tail ih ((step_iff _ _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, _, _, rfl, rfl, rfl⟩)))

/-- **Four states, two letters, two stacks: the ranks are at least those of `T`.** -/
theorem rank_le (hT : WellFounded T) (x : ℕ) (i : Bool) :
    (hT.apply x).rank ≤ ((wf hT).apply (conf i false (num x) [])).rank := by
  haveI : IsWellFounded _ (Step (Rule T)) := ⟨wf hT⟩
  induction x using hT.induction generalizing i with
  | _ x ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun y => Order.succ_le_of_lt ?_
    have h1 : Step (Rule T) (conf i true (num x) (num x ++ false :: num y.1))
        (conf i false (num x) []) :=
      (step_iff _ _ _ _ _).2 (Or.inl ⟨rfl, rfl, x, y.1, y.2, rfl⟩)
    have h2 := Relation.TransGen.tail (reach (T := T) i x (num y.1)) h1
    refine (ih y.1 y.2 (!i)).trans_lt ?_
    have h3 : ∀ {a b}, Relation.TransGen (Step (Rule T)) a b →
        IsWellFounded.rank (Step (Rule T)) a < IsWellFounded.rank (Step (Rule T)) b := by
      intro a b h
      induction h with
      | single h => exact IsWellFounded.rank_lt_of_rel h
      | tail _ h ih => exact ih.trans (IsWellFounded.rank_lt_of_rel h)
    exact h3 h2

end LogicUnity.FoothillTwoStacks

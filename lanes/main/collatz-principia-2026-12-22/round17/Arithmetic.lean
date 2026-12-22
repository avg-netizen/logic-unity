import Balance
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Function.Iterate

/-! Relating the ternary problem to the ordinary Collatz conjecture. -/
namespace TernaryReturn

def Hits {A : Type*} (S : A → A) (z x : A) : Prop := ∃ t : ℕ, S^[t] x = z

theorem Hits.prepend {A : Type*} {S : A → A} {z x : A} (h : Hits S z (S x)) :
    Hits S z x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t+1, by rw [Function.iterate_succ_apply, ht]⟩

/-- Compress one or two steps without skipping the target. -/
theorem compress {A B : Type*} (S : A → A) (U : B → B) (a : A) (b : B)
    (p : A → B) (target : ∀ x, p x = b ↔ x = a)
    (step : ∀ x, x ≠ a → p (S x) = U (p x) ∨
        (p (S x) = U (U (p x)) ∧ U (p x) ≠ b)) (x : A) :
    Hits S a x ↔ Hits U b (p x) := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing x with
    | zero => exact ⟨0, (target x).mpr ht⟩
    | succ t ih =>
      by_cases h : x = a
      · exact ⟨0, (target x).mpr h⟩
      rw [Function.iterate_succ_apply] at ht
      have g := ih (S x) ht
      rcases step x h with e|⟨e,_⟩
      · rw [e] at g
        exact g.prepend
      · rw [e] at g
        exact g.prepend.prepend
  · rintro ⟨t, ht⟩
    induction t using Nat.strong_induction_on generalizing x with
    | h t ih =>
      by_cases h : x = a
      · exact ⟨0, h⟩
      apply Hits.prepend
      cases t with
      | zero => exact (h ((target x).mp ht)).elim
      | succ t =>
        rw [Function.iterate_succ_apply] at ht
        rcases step x h with e|⟨e,ne⟩
        · exact ih t (by omega) (S x) (by rw [e]; exact ht)
        · cases t with
          | zero => exact (ne ht).elim
          | succ t =>
            rw [Function.iterate_succ_apply] at ht
            exact ih t (by omega) (S x) (by rw [e]; exact ht)

/-- Same step as in Principia's Challenge.lean. -/
def ordinary (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem shortcut (n : ℕ) : Hits T 1 n ↔ Hits ordinary 1 n := by
  refine compress T ordinary 1 1 id (fun _ => Iff.rfl) ?_ n
  intro x _
  change T x = ordinary x ∨ (T x = ordinary (ordinary x) ∧ ordinary x ≠ 1)
  by_cases h : x % 2 = 0
  · left
    simp [ordinary, T, Nat.even_iff, h]
  · right
    have h' : (3*x+1)%2 = 0 := by omega
    simp [ordinary, T, Nat.even_iff, h, h']
    omega

/-- Read the trits after a given prefix, from left to right. -/
def read (b : ℕ) : Word → ℕ
  | [] => b
  | d :: w => read (3*b + d.val) w

def N := read 1

theorem read_le (b : ℕ) (u : Word) : b ≤ read b u := by
  induction u generalizing b with
  | nil => exact le_rfl
  | cons d u ih => exact le_trans (by omega : b ≤ 3*b+d.val) (ih _)

theorem target_one (w : Word) : N w = 1 ↔ w = [] := by
  cases w with
  | nil => simp [N, read]
  | cons d w =>
    have h := read_le (3*1 + d.val) w
    simp only [N, read, ne_eq, List.cons_ne_nil, iff_false]
    omega

theorem scan_arithmetic (b : ℕ) (c : Fin 2) (w : Word) :
    read b (scan c w) = T (read (2*b + c.val) w) := by
  induction w generalizing b c with
  | nil =>
    by_cases hc : c = 0
    · subst c
      simp [scan, read, T]
    · have hv : c.val = 1 := by omega
      simp [scan, read, T, hc, hv]
      omega
  | cons d w ih =>
    rw [scan, read, ih, read]
    congr 2
    simp only
    omega

theorem block_step (w : Word) (h : w ≠ []) :
    N (R w) = T (N w) ∨ (N (R w) = T (T (N w)) ∧ T (N w) ≠ 1) := by
  cases w with
  | nil => contradiction
  | cons d w =>
    by_cases hd : d = 0
    · subst d
      left
      exact scan_arithmetic 1 1 w
    · right
      let c : Fin 2 := if d = 1 then 0 else 1
      have hc : 2 * 2 + c.val = 3 * 1 + d.val := by unfold c; split <;> omega
      have hs : read 2 (scan c w) = T (N (d :: w)) := by
        rw [scan_arithmetic, hc]
        rfl
      have hr : R (d :: w) = scan 0 (scan c w) := by simp [R, hd, c]
      constructor
      · rw [hr, ← hs]
        exact scan_arithmetic 1 0 (scan c w)
      · rw [← hs]
        have := read_le 2 (scan c w)
        omega

theorem blocks_iff (w : Word) : Hits R [] w ↔ Hits T 1 (N w) :=
  compress R T [] 1 N target_one block_step w

theorem read_snoc (b : ℕ) (w : Word) (d : Fin 3) :
    read b (w ++ [d]) = 3 * read b w + d.val := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => exact ih _

theorem ternary (n : ℕ) (hn : n > 0) : ∃ w : Word, n = read 1 w ∨ n = read 2 w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · exact ⟨[], by simp only [read]; omega⟩
    obtain ⟨w, hw⟩ := ih (n / 3) (by omega) (by omega)
    let d : Fin 3 := ⟨n%3, by omega⟩
    refine ⟨w ++ [d], ?_⟩
    rw [read_snoc, read_snoc]
    have : d.val = n%3 := rfl
    omega

/-- Every positive start enters the leading-1 section within one shortcut step. -/
theorem entry (n : ℕ) (hn : n > 0) : ∃ w, n = N w ∨ T n = N w := by
  obtain ⟨w, e|e⟩ := ternary n hn
  · exact ⟨w, Or.inl e⟩
  · exact ⟨scan 0 w, Or.inr (by rw [e]; exact (scan_arithmetic 1 0 w).symm)⟩

def Converges : Prop := ∀ w : Word, Hits R [] w

theorem collatz_iff :
    (∀ n : ℕ, n > 0 → ∃ m : ℕ, ordinary^[m] n = 1) ↔ Converges := by
  constructor
  · intro h w
    exact (blocks_iff w).mpr ((shortcut _).mpr (h _ (read_le 1 w)))
  · intro h n hn
    apply (shortcut _).mp
    obtain ⟨w, e|e⟩ := entry n hn
    · rw [e]
      exact (blocks_iff w).mp (h w)
    · apply Hits.prepend
      rw [e]
      exact (blocks_iff w).mp (h w)

#print axioms collatz_iff

end TernaryReturn

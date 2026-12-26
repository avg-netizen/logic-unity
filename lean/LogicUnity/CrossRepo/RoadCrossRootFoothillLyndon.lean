import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex

/-!
# What a run without end leaves behind: a word greater than its tails

`FoothillLimit.wf_iff` says that a copying system has a run without end iff there is a live word.
Here the live words are described without runs and without places. Infinite words are compared
lexicographically. Call `x` *top* if it is greater than each of its proper tails (an infinite
Lyndon word, for the reversed order).

* `top_of_live`: whatever may be copied, a live word has a top tail.
* `live_of_top`: a top word all of whose beginnings may be copied is live.
* `live_iff`: so if everything may be copied, a word is live iff it has a top tail.
* `two`: over two letters, if `F` holds of the beginnings of a top word that are followed by `0`,
  there is a run without end.
-/

namespace LogicUnity.FoothillLyndon
open Set LogicUnity.FoothillLimit

variable {A : Type*} [LinearOrder A]

/-- The tail of `x` from the place `k` on, in the lexicographic order. -/
def tl (x : ℕ → A) (k : ℕ) : Lex (ℕ → A) := toLex fun u => x (k + u)

/-- `x` is greater than each of its proper tails. -/
def Top (x : ℕ → A) : Prop := ∀ k, 0 < k → tl x k < tl x 0

theorem tl_lt {x : ℕ → A} {i k : ℕ} :
    tl x i < tl x k ↔ ∃ n, (∀ u < n, x (i + u) = x (k + u)) ∧ x (i + n) < x (k + n) := Iff.rfl

omit [LinearOrder A] in
theorem tl_tl (x : ℕ → A) (s k : ℕ) : tl (fun u => x (s + u)) k = tl x (s + k) := by
  unfold tl; congr 1; funext u; rw [Nat.add_assoc]

variable {F : A → List A → Prop}

/-- In a live word, some tail is greater than all later ones. -/
theorem top_of_live {x : ℕ → A} (h : Live F x) : ∃ s, Top fun u => x (s + u) := by
  obtain ⟨E0, ⟨j0, hj0⟩, hE⟩ := h
  choose! f f1 g g1 using hE
  have mem : ∀ m, f^[m] j0 ∈ E0 := fun m => by
    induction m with
    | zero => exact hj0
    | succ m ih => rw [Function.iterate_succ_apply']; exact f1 _ ih
  have H : ∀ m, Q F x (g (f^[m] j0)) (f^[m] j0) (f^[m + 1] j0) := fun m => by
    simpa only [Function.iterate_succ_apply'] using g1 _ (mem m)
  -- a late tail is below an earlier one, so below one of the first
  have low : ∀ p, j0 < p → ∃ i ≤ j0, tl x p < tl x i := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      obtain ⟨m, p', a, b, c⟩ := par_ex (e := fun m => f^[m] j0) H hp
      have hlt : tl x p < tl x p' := by
        have h1 := a.pe'
        refine tl_lt.2 ⟨f^[m + 1] j0 - p, fun u hu => b u (by show p + u < f^[m + 1] j0; omega), ?_⟩
        rw [Nat.add_sub_cancel' h1]; exact c
      by_cases q : p' ≤ j0
      · exact ⟨p', q, hlt⟩
      · obtain ⟨i, h1, h2⟩ := ih p' (a.pe.trans_lt a.ep) (not_le.1 q)
        exact ⟨i, h1, hlt.trans h2⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range (j0 + 1))
    (fun i => toLex (tl x i, i)) ⟨0, by simp⟩
  refine ⟨s, fun k hk => ?_⟩
  rw [tl_tl, tl_tl, Nat.add_zero]
  have first : ∀ i ≤ j0, tl x i < tl x s ∨ tl x i = tl x s ∧ i ≤ s := fun i hi => by
    have := hmax i (by simpa using Nat.lt_succ_of_le hi)
    exact Prod.Lex.toLex_le_toLex.1 this
  by_cases c : s + k ≤ j0
  · rcases first _ c with h | h
    · exact h
    · omega
  · obtain ⟨i, h1, h2⟩ := low _ (not_le.1 c)
    rcases first i h1 with h | h
    · exact h2.trans h
    · exact h2.trans_eq h.1

/-- A top word is live as soon as its beginnings may be copied, at places reached by a fall. -/
theorem live_of_top {x : ℕ → A} (h : Top x) (j0 : ℕ) (h0 : F (x j0) (fac x 0 j0))
    (hF : ∀ j k, x j < x k → F (x j) (fac x 0 j)) : Live F x := by
  refine ⟨{j | F (x j) (fac x 0 j)}, ⟨j0, h0⟩, fun j hj => ?_⟩
  obtain ⟨n, h1, h2⟩ := tl_lt.1 (h (j + 1) (Nat.succ_pos j))
  refine ⟨j + 1 + n, hF _ _ h2, 0, Nat.zero_le _, by omega, hj, fun p h3 h4 => ?_, ?_⟩
  · have := h1 (p - (j + 1)) (by omega)
    rw [show j + 1 + (p - (j + 1)) = p by omega] at this
    rw [this]; congr 1; omega
  · convert h2 using 2; omega

/-- **If everything may be copied, a word is live iff it has a tail greater than all later tails.** -/
theorem live_iff {x : ℕ → A} : Live (fun _ _ => True) x ↔ ∃ s, Top fun u => x (s + u) := by
  refine ⟨top_of_live, fun ⟨s, h⟩ => ?_⟩
  obtain ⟨E, ⟨j0, hj⟩, hE⟩ := live_of_top (F := fun _ _ => True) h 0 trivial fun _ _ _ => trivial
  refine ⟨(s + ·) '' E, ⟨_, j0, hj, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨j', hj', r, q⟩ := hE j hj
  have h1 := q.rj
  have h2 := q.jj
  refine ⟨s + j', ⟨j', hj', rfl⟩, s + r, by simp only; omega, by simp only; omega, trivial,
    fun p h3 h4 => ?_, ?_⟩
  · change s + j < p at h3; change p < s + j' at h4; show x p = x (p - (s + j - (s + r) + 1))
    have := q.per (p - s) (by omega) (by omega)
    rw [show s + (p - s) = p by omega] at this
    rw [this]; congr 1; omega
  · have := q.low
    show x (s + j') < x (s + j' - (s + j - (s + r) + 1))
    convert this using 2; omega

/-- **Two letters**: a top word whose beginnings before a `0` lie in `F` gives a run without end. -/
theorem two {F : Bool → List Bool → Prop} {x : ℕ → Bool} (h : Top x)
    (hF : ∀ j, x j = false → F false (fac x 0 j)) : ¬ WellFounded (Cp F) := by
  intro w
  have key : ∀ j k, x j < x k → x j = false := fun j k hjk => by
    cases hj : x j with
    | false => rfl
    | true => rw [hj] at hjk; exact absurd hjk (by cases x k <;> simp)
  obtain ⟨n, -, h2⟩ := tl_lt.1 (h 1 Nat.one_pos)
  have h3 := key _ _ h2
  exact wf_iff.1 w x (live_of_top h (1 + n) (h3 ▸ hF _ h3) fun j k hjk => by
    have := key j k hjk
    rw [this]; exact hF j this)

end LogicUnity.FoothillLyndon

#print axioms LogicUnity.FoothillLyndon.live_iff
#print axioms LogicUnity.FoothillLyndon.top_of_live
#print axioms LogicUnity.FoothillLyndon.two

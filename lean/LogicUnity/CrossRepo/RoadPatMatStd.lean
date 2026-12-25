import LogicUnity.CrossRepo.RoadPatMatCopy
import Mathlib.Order.PiLex
import Mathlib.Data.List.Lex

/-!
# Patterns and Bashicu matrices: the order of the standard matrices

After Hunter (arXiv 2307.04606), Lemmas 2.1, 2.3 and Corollary 2.4, for matrices with N rows; `Lt A B`: A is reached from B by one or more expansions.
* **`expand_zero`**: A[0] is A without its last column. **`expand_prefix`**: A[n] is a beginning of A[m] for n ≤ m. `prefix_le`: a beginning of B is B or reached from it.
* **`std_total`**: two standard matrices are equal, or one is reached from the other. The proof uses no well-foundedness: the matrices comparable with a given one are closed under expansion (`Cmp.expand`).
* **`expand_lt`**, `lt_lex`: A[n] is below A in the lexicographic order, columns compared lexicographically as well. **`std_lt_iff`**: on the standard matrices `Lt` is this order. `std_lt_irrefl`.
-/

namespace LogicUnity.CrossRepo.PatMat

open Relation
variable {N : ℕ} {A B C P Z : Mx N} {n m : ℕ}

theorem ent_eq {p : ℕ} (h : p < A.length) (m : Fin N) : ent A p m = A[p] m := by
  simp [ent, h]
theorem expand_none (h : root (ent A) (A.length - 1) N = none) (n : ℕ) : expand A n = A.dropLast := by unfold expand; rw [h]
theorem expand_some {q : ℕ × ℕ} (h : root (ent A) (A.length - 1) N = some q) (n : ℕ) : expand A n =
    (List.range (q.2 + (n + 1) * (A.length - 1 - q.2))).map (fun p (m : Fin N) => Ex (ent A) q.2 (A.length - 1) q.1 p m) := by unfold expand; rw [h]
/-- **A[0] is A without its last column.** -/
theorem expand_zero (A : Mx N) : expand A 0 = A.dropLast := by
  rcases h : root (ent A) (A.length - 1) N with _ | q
  · exact expand_none h 0
  · have l := (root_some h).2.1
    rw [expand_some h]
    refine List.ext_getElem (by simp; omega) fun p h1 h2 => ?_
    have h3 : p < A.length - 1 := by simpa using h2
    funext m
    rw [List.getElem_map, List.getElem_range, ex_old h3, ent_eq (by omega), List.getElem_dropLast]
theorem map_range_prefix {α : Type*} (f : ℕ → α) (h : n ≤ m) : (List.range n).map f <+: (List.range m).map f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add (n := n) (m := d), List.map_append]
  exact List.prefix_append _ _
/-- **A[n] is a beginning of A[m] for n ≤ m.** -/
theorem expand_prefix (A : Mx N) (h : n ≤ m) : expand A n <+: expand A m := by
  rcases c : root (ent A) (A.length - 1) N with _ | q
  · rw [expand_none c, expand_none c]
  · rw [expand_some c, expand_some c]
    exact map_range_prefix _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
theorem dropLast_prefix_expand (A : Mx N) (n : ℕ) : A.dropLast <+: expand A n := expand_zero A ▸ expand_prefix A (Nat.zero_le n)
theorem expand_nil (n : ℕ) : expand ([] : Mx N) n = [] := by
  rcases c : root (ent ([] : Mx N)) (([] : Mx N).length - 1) N with _ | q
  · rw [expand_none c]; rfl
  · have := (root_some c).2.1; simp at this
theorem prefix_or (h : P <+: A) : P = A ∨ A ≠ [] ∧ P <+: A.dropLast := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A', c, rfl⟩
  · exact .inl (List.prefix_nil.mp h)
  · rw [List.concat_eq_append] at *
    rcases List.prefix_concat_iff.mp h with h | h
    · exact .inl h
    · exact .inr ⟨by simp, by simpa using h⟩

/-- A is B or reached from B. -/
def Le (A B : Mx N) : Prop := ReflTransGen Red A B
theorem Le.refl (A : Mx N) : Le A A := ReflTransGen.refl
theorem Le.trans (h : Le A B) (h' : Le B C) : Le A C := ReflTransGen.trans h h'
theorem Lt.le (h : Lt A B) : Le A B := TransGen.to_reflTransGen h
theorem le_iff : Le A B ↔ A = B ∨ Lt A B := reflTransGen_iff_eq_or_transGen.trans (or_congr_left eq_comm)
theorem expand_le (A : Mx N) (n : ℕ) : Le (expand A n) A := by
  by_cases c : A = []
  · subst c; rw [expand_nil]; exact .refl _
  · exact ReflTransGen.single ⟨c, n, rfl⟩
/-- A beginning of B is B or reached from it. -/
theorem prefix_le (h : P <+: B) : Le P B := by
  induction B using List.reverseRecOn with
  | nil => rw [List.prefix_nil.mp h]; exact .refl _
  | append_singleton B c ih =>
    rcases prefix_or h with rfl | ⟨-, h⟩
    · exact .refl _
    · have e := expand_le (B ++ [c]) 0
      rw [expand_zero] at e
      rw [List.dropLast_concat] at h e
      exact (ih h).trans e
/-- A matrix reached from B is reached from a given beginning of B, or begins with it. -/
theorem Le.of_prefix (h : P <+: B) (h' : Le C B) : Le C P ∨ P <+: C := by
  induction h' using ReflTransGen.head_induction_on with
  | refl => exact .inr h
  | @head C' C s _ ih =>
    obtain ⟨-, n, rfl⟩ := s
    rcases ih with ih | ih
    · exact .inl ((expand_le C n).trans ih)
    · rcases prefix_or ih with rfl | ⟨-, ih⟩
      · exact .inl (expand_le _ n)
      · exact .inr (ih.trans (dropLast_prefix_expand C n))

/-- Equal, or one is reached from the other. -/
def Cmp (A B : Mx N) : Prop := Le A B ∨ Le B A
theorem Cmp.symm (h : Cmp A B) : Cmp B A := Or.symm h
/-- **What is comparable with B stays so under expansion.** -/
theorem Cmp.expand (h : Cmp A B) (n : ℕ) : Cmp (expand A n) B := by
  rcases h with h | h
  · exact .inl ((expand_le A n).trans h)
  · rcases ReflTransGen.cases_tail h with rfl | ⟨X, h1, -, j, rfl⟩
    · exact .inl (expand_le _ n)
    · rcases le_total j n with c | c
      · exact .inr (Le.trans h1 (prefix_le (expand_prefix A c)))
      · rcases Le.of_prefix (expand_prefix A c) h1 with h2 | h2
        · exact .inr h2
        · exact .inl (prefix_le h2)
theorem chain_prefix (N : ℕ) (h : n ≤ m) : chain N n <+: chain N m := map_range_prefix _ (by omega)
theorem std_cmp (hA : Std N A) (hB : Std N B) : Cmp A B := by
  induction hA with
  | expand n _ ih => exact ih.expand n
  | chain k =>
    induction hB with
    | expand n _ ih => exact (ih.symm.expand n).symm
    | chain j =>
      rcases le_total k j with c | c
      · exact .inl (prefix_le (chain_prefix N c))
      · exact .inr (prefix_le (chain_prefix N c))
/-- **Two standard matrices are equal, or one is reached from the other.** -/
theorem std_total (hA : Std N A) (hB : Std N B) : Lt A B ∨ A = B ∨ Lt B A := by
  rcases std_cmp hA hB with h | h <;> rcases le_iff.mp h with h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inl h.symm)
  · exact .inr (.inr h)
theorem Std.of_le (h : Le A B) (hB : Std N B) : Std N A := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hB
  | head s _ ih => obtain ⟨-, n, rfl⟩ := s; exact ih.expand n
theorem Std.of_prefix (h : P <+: B) (hB : Std N B) : Std N P := hB.of_le (prefix_le h)

/-! ### The lexicographic order -/

/-- The columns with their lexicographic order. -/
def lx (A : Mx N) : List (Lex (Fin N → ℕ)) := A.map toLex
theorem lx_inj (h : lx A = lx B) : A = B := List.map_injective_iff.mpr toLex.injective h
theorem append_lt {α : Type*} [LinearOrder α] (P : List α) {Q R : List α} (h : Q < R) : P ++ Q < P ++ R := by
  induction P with
  | nil => exact h
  | cons a P ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih⟩)
/-- **A[n] is lexicographically below A.** -/
theorem expand_lt (hA : A ≠ []) (n : ℕ) : lx (expand A n) < lx A := by
  have l0 : 0 < A.length := List.length_pos_iff.mpr hA
  have eA : A = A.dropLast ++ [A[A.length - 1]] := by rw [← List.getLast_eq_getElem hA]; exact (List.dropLast_append_getLast hA).symm
  obtain ⟨Q, hQ⟩ := dropLast_prefix_expand A n
  have key : lx Q < lx [A[A.length - 1]] := by
    rcases Q with _ | ⟨c, Q⟩
    · exact List.nil_lt_cons _ _
    refine List.cons_lt_cons_iff.mpr (.inl ?_)
    rcases h : root (ent A) (A.length - 1) N with _ | q
    · rw [expand_none h] at hQ; simp at hQ
    obtain ⟨h1, h2, h3, -⟩ := root_some h
    have ec : (expand A n)[A.length - 1]? = some c := by rw [← hQ]; simp
    rw [expand_some h, List.getElem?_map] at ec
    obtain ⟨p, e1, rfl⟩ := Option.map_eq_some_iff.mp ec
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp e1
    rw [List.getElem_range]
    refine ⟨⟨q.1, h1⟩, fun j hj => ?_, ?_⟩
    · show Ex (ent A) q.2 (A.length - 1) q.1 (A.length - 1) j = _
      rw [ex_L h2 h3.anc hj, ent_eq (by omega)]; rfl
    · show Ex (ent A) q.2 (A.length - 1) q.1 (A.length - 1) q.1 < _
      have e2 := ex_no (a := ent A) (L := A.length - 1) (r := q.2) (m₀ := q.1) (m := q.1) (j := 0) (by omega) (fun h => absurd h.1 (lt_irrefl _)) 1
      rw [ps_one h2, Nat.add_zero] at e2
      rw [e2]
      have e3 := h3.2.1
      rwa [ent_eq (A := A) (p := A.length - 1) (by omega) ⟨q.1, h1⟩] at e3
  have := append_lt (lx A.dropLast) key
  unfold lx at *
  rwa [← List.map_append, ← List.map_append, hQ, ← eA] at this
theorem lt_lex (h : Lt A B) : lx A < lx B := by
  induction h with
  | single h => obtain ⟨h, n, rfl⟩ := h; exact expand_lt h n
  | tail _ h ih => obtain ⟨h, n, rfl⟩ := h; exact ih.trans (expand_lt h n)
theorem std_lt_irrefl (A : Mx N) : ¬ Lt A A := fun h => lt_irrefl _ (lt_lex h)
/-- **On the standard matrices, "reached by expansions" is the lexicographic order.** -/
theorem std_lt_iff (hA : Std N A) (hB : Std N B) : Lt A B ↔ lx A < lx B := by
  refine ⟨lt_lex, fun h => ?_⟩
  rcases std_total hA hB with c | rfl | c
  · exact c
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_lex c).asymm

end LogicUnity.CrossRepo.PatMat

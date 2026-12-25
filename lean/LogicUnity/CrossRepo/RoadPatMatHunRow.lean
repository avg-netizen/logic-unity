import LogicUnity.CrossRepo.RoadPatMatStd

/-!
# Bashicu matrices: zero rows at the bottom do not matter

A matrix with N rows and one with M rows are the same up to zero rows, **`Sm A B`**, if they have the same number of columns and the same entries, where a row that is not there counts as a zero row (`ent`).
* `eq_of_sm`: with the same number of rows, the same matrix. `rs M A`: A with M rows, rows of zeros added or the last rows taken away.
* **`expand_sm`**: expansion respects `Sm`. `Le.sm`, `Lt.sm`: so does "reached by expansions".
* `seed_expand`: (0…0)(1…1) with N + 1 rows, expanded at n, is (0…0)(1…1)…(n…n) with N rows and a zero row.
* **`std_zero_row`**: a standard matrix with N + 1 rows whose last row is zero is reached from (0…0)(1…1) with N + 1 rows, and it is, up to this row, a standard matrix with N rows.
* **`std_sm`**: if `Sm A B`, then A is standard among the matrices with its number of rows iff B is among those with its number.
-/

namespace LogicUnity.CrossRepo.PatMat

open Relation
variable {N M K n m k p : ℕ}

theorem ent_out (A : Mx N) (h : N ≤ m) (p : ℕ) : ent A p m = 0 := dif_neg (by omega)
theorem ent_far (A : Mx N) (h : A.length ≤ p) (m : ℕ) : ent A p m = 0 := by
  unfold ent; split_ifs with c
  · simp [List.getD, List.getElem?_eq_none h]
  · rfl
theorem ent_map (f : ℕ → Fin N → ℕ) (l p m : ℕ) : ent ((List.range l).map f) p m = if h : p < l ∧ m < N then f p ⟨m, h.2⟩ else 0 := by
  by_cases h1 : p < l
  · by_cases h2 : m < N
    · rw [dif_pos ⟨h1, h2⟩, ent_eq (A := (List.range l).map f) (p := p) (by simpa using h1) ⟨m, h2⟩]; simp
    · rw [ent_out _ (by omega), dif_neg (by omega)]
  · rw [ent_far _ (by simpa using h1), dif_neg (by omega)]

/-- **The same matrix up to zero rows at the bottom.** -/
def Sm (A : Mx N) (B : Mx M) : Prop := A.length = B.length ∧ ∀ p m, ent A p m = ent B p m
theorem Sm.refl (A : Mx N) : Sm A A := ⟨rfl, fun _ _ => rfl⟩
theorem Sm.symm {A : Mx N} {B : Mx M} (h : Sm A B) : Sm B A := ⟨h.1.symm, fun p m => (h.2 p m).symm⟩
theorem Sm.trans {A : Mx N} {B : Mx M} {C : Mx K} (h : Sm A B) (h' : Sm B C) : Sm A C := ⟨h.1.trans h'.1, fun p m => (h.2 p m).trans (h'.2 p m)⟩
theorem Sm.ent {A : Mx N} {B : Mx M} (h : Sm A B) : ent A = ent B := funext fun p => funext fun m => h.2 p m
theorem Sm.ne {A : Mx N} {B : Mx M} (h : Sm A B) (hA : A ≠ []) : B ≠ [] := by
  rintro rfl; exact hA (List.length_eq_zero_iff.mp h.1)
theorem eq_of_sm {A B : Mx N} (h : Sm A B) : A = B := by
  refine List.ext_getElem h.1 fun p h1 h2 => funext fun m => ?_
  rw [← ent_eq h1, ← ent_eq h2]; exact h.2 p m

/-- A with M rows: rows of zeros added, or the last rows taken away. -/
def rs (M : ℕ) (A : Mx N) : Mx M := (List.range A.length).map fun p (m : Fin M) => ent A p m
theorem rs_sm (A : Mx N) (h : ∀ p m, M ≤ m → ent A p m = 0) : Sm (rs M A) A := by
  refine ⟨by simp [rs], fun p m => ?_⟩
  rw [rs, ent_map]
  split_ifs with c
  · rfl
  · rcases Nat.lt_or_ge p A.length with d | d
    · rw [h p m (by omega)]
    · rw [ent_far A d]
theorem rs_up (A : Mx N) (h : N ≤ M) : Sm (rs M A) A := rs_sm A fun p _ l => ent_out A (h.trans l) p

/-! ### Expansion -/

theorem root_zero {a : ℕ → ℕ → ℕ} {L : ℕ} (d : ℕ) (h : ∀ p m, N ≤ m → a p m = 0) : root a L (N + d) = root a L N := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : (List.range L).find? (fun i => decide (Par a (N + d) i L)) = none := by
      refine List.find?_eq_none.mpr fun i _ => ?_
      rw [decide_eq_true_iff]
      intro q
      have := q.2.1
      rw [h L (N + d) (by omega)] at this; omega
    rw [← Nat.add_assoc, root, e]; exact ih
theorem root_sm {A : Mx N} {B : Mx M} (h : Sm A B) (L : ℕ) : root (ent A) L N = root (ent B) L M := by
  rcases le_total N M with c | c
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
    rw [← h.ent, root_zero d fun p m l => ent_out A l p]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
    rw [h.ent, root_zero d fun p m l => ent_out B l p]
theorem ent_expand_none {A : Mx N} (h : root (ent A) (A.length - 1) N = none) (n p m : ℕ) : ent (expand A n) p m = if p < A.length - 1 then ent A p m else 0 := by
  rw [expand_none h]
  split_ifs with c
  · by_cases d : m < N
    · rw [ent_eq (A := A.dropLast) (by simpa using c) ⟨m, d⟩, ent_eq (A := A) (by omega) ⟨m, d⟩, List.getElem_dropLast]
    · rw [ent_out _ (by omega), ent_out _ (by omega)]
  · exact ent_far _ (by simpa using c) m
theorem ent_expand_some {A : Mx N} {q : ℕ × ℕ} (h : root (ent A) (A.length - 1) N = some q) (n p m : ℕ) :
    ent (expand A n) p m = if p < q.2 + (n + 1) * (A.length - 1 - q.2) then Ex (ent A) q.2 (A.length - 1) q.1 p m else 0 := by
  rw [expand_some h, ent_map]
  by_cases d : m < N
  · by_cases c : p < q.2 + (n + 1) * (A.length - 1 - q.2)
    · rw [dif_pos ⟨c, d⟩, if_pos c]
    · rw [dif_neg (by tauto), if_neg c]
  · have z (p : ℕ) : ent A p m = 0 := ent_out A (by omega) p
    have h1 := (root_some h).1
    rw [dif_neg (by tauto)]
    unfold Ex
    rw [z, z, if_neg (show ¬ (m < q.1 ∧ _) by intro h; omega)]; simp
theorem length_expand_some {A : Mx N} {q : ℕ × ℕ} (h : root (ent A) (A.length - 1) N = some q) (n : ℕ) : (expand A n).length = q.2 + (n + 1) * (A.length - 1 - q.2) := by
  rw [expand_some h]; simp
/-- **Expansion does not see zero rows at the bottom.** -/
theorem expand_sm {A : Mx N} {B : Mx M} (h : Sm A B) (n : ℕ) : Sm (expand A n) (expand B n) := by
  have r := root_sm h (A.length - 1)
  rcases c : root (ent A) (A.length - 1) N with _ | q
  · have c' : root (ent B) (B.length - 1) M = none := by rw [← h.1, ← r, c]
    refine ⟨by rw [expand_none c, expand_none c', List.length_dropLast, List.length_dropLast, h.1], fun p m => ?_⟩
    rw [ent_expand_none c, ent_expand_none c', h.1, h.ent]
  · have c' : root (ent B) (B.length - 1) M = some q := by rw [← h.1, ← r, c]
    refine ⟨by rw [length_expand_some c, length_expand_some c', h.1], fun p m => ?_⟩
    rw [ent_expand_some c, ent_expand_some c', h.1, h.ent]
theorem Red.sm {A' A : Mx N} {B : Mx M} (h : Red A' A) (s : Sm A B) : ∃ B', Red B' B ∧ Sm A' B' := by
  obtain ⟨h1, n, rfl⟩ := h
  exact ⟨_, ⟨s.ne h1, n, rfl⟩, expand_sm s n⟩
/-- **So does everything that is reached.** -/
theorem Le.sm {A' A : Mx N} {B : Mx M} (h : Le A' A) (s : Sm A B) : ∃ B', Le B' B ∧ Sm A' B' := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨B, .refl _, s⟩
  | head h _ ih =>
    obtain ⟨B', h1, h2⟩ := ih
    obtain ⟨B'', h3, h4⟩ := h.sm h2
    exact ⟨B'', ReflTransGen.head h3 h1, h4⟩
theorem Lt.sm {A' A : Mx N} {B : Mx M} (h : Lt A' A) (s : Sm A B) : ∃ B', Lt B' B ∧ Sm A' B' := by
  induction h using TransGen.head_induction_on with
  | single h =>
    obtain ⟨B', h1, h2⟩ := h.sm s
    exact ⟨B', .single h1, h2⟩
  | head h _ ih =>
    obtain ⟨B', h1, h2⟩ := ih
    obtain ⟨B'', h3, h4⟩ := h.sm h2
    exact ⟨B'', TransGen.head h3 h1, h4⟩

/-! ### The chains -/

theorem ent_chain (N k p m : ℕ) : ent (chain N k) p m = if p ≤ k ∧ m < N then p else 0 := by
  rw [chain, ent_map]
  by_cases h : p < k + 1 ∧ m < N
  · rw [dif_pos h, if_pos ⟨by omega, h.2⟩]
  · rw [dif_neg h, if_neg (by omega)]
@[simp] theorem length_chain (N k : ℕ) : (chain N k).length = k + 1 := by simp [chain]
/-- **(0…0)(1…1) with N + 1 rows, expanded at n, is (0…0)(1…1)…(n…n) with N rows**, up to a zero row. -/
theorem seed_expand (N n : ℕ) : Sm (expand (chain (N + 1) 1) n) (chain N n) := by
  have an : ∀ k ≤ N + 1, Anc (ent (chain (N + 1) 1)) k 0 1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_lt_one
    | succ k ih =>
      intro h
      refine ⟨ih (by omega), ?_, fun x h1 h2 => by omega⟩
      rw [ent_chain, ent_chain, if_pos ⟨by omega, by omega⟩, if_pos ⟨le_rfl, by omega⟩]; omega
  have pr : Par (ent (chain (N + 1) 1)) N 0 1 := ⟨an N (by omega), (an (N + 1) le_rfl).2.1, fun x h1 h2 => by omega⟩
  have r : root (ent (chain (N + 1) 1)) ((chain (N + 1) 1).length - 1) (N + 1) = some (N, 0) := by
    simp [root, List.range_succ, pr]
  refine ⟨by rw [length_expand_some r]; simp, fun p m => ?_⟩
  rw [ent_expand_some r, ent_chain]
  simp only [length_chain, Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add, Nat.mul_one]
  by_cases c : p < n + 1
  · rw [if_pos c]
    unfold Ex
    simp only [Nat.not_lt_zero, if_false, Nat.sub_zero, Nat.mod_one, Nat.div_one, true_or, and_true, Nat.zero_add]
    have e0 : ent (chain (N + 1) 1) 0 m = 0 := by rw [ent_chain, ite_self]
    by_cases d : m < N
    · have e1 : ent (chain (N + 1) 1) 1 m = 1 := by rw [ent_chain, if_pos ⟨le_rfl, by omega⟩]
      rw [e0, e1, if_pos d, if_pos ⟨by omega, d⟩]; omega
    · rw [e0, if_neg d, if_neg (by tauto)]
  · rw [if_neg c, if_neg (by omega)]
theorem chain_pos_le (N k : ℕ) : ∃ j, Le (chain N k) (chain N (j + 1)) := ⟨k, prefix_le (chain_prefix N (Nat.le_succ k))⟩
theorem Std.le_chain {A : Mx N} (h : Std N A) : ∃ k, Le A (PatMat.chain N (k + 1)) := by
  induction h with
  | chain k => exact chain_pos_le N k
  | expand n _ ih => obtain ⟨k, h⟩ := ih; exact ⟨k, (expand_le _ n).trans h⟩

/-! ### A zero row less -/

/-- **A standard matrix with N + 1 rows whose last row is zero** is reached from (0…0)(1…1), and is up to this row a standard matrix with N rows. -/
theorem std_zero_row {A : Mx (N + 1)} (h : Std (N + 1) A) (z : ∀ p, ent A p N = 0) : Lt A (chain (N + 1) 1) ∧ ∃ B : Mx N, Std N B ∧ Sm A B := by
  obtain ⟨k, hk⟩ := h.le_chain
  have no : ¬ chain (N + 1) 1 <+: A := by
    rintro ⟨Q, rfl⟩
    have := z 1
    rw [ent_eq (A := chain (N + 1) 1 ++ Q) (p := 1) (by simp; omega) ⟨N, by omega⟩, List.getElem_append_left (by simp)] at this
    simp [chain] at this
  have l := (Le.of_prefix (chain_prefix (N + 1) (show 1 ≤ k + 1 by omega)) hk).resolve_right no
  refine ⟨(le_iff.mp l).resolve_left fun e => no (e ▸ List.prefix_rfl), ?_⟩
  rcases ReflTransGen.cases_tail l with e | ⟨X, h1, -, n, rfl⟩
  · exact absurd (e ▸ List.prefix_rfl) no
  · obtain ⟨B, h2, h3⟩ := Le.sm h1 (seed_expand N n)
    exact ⟨B, (Std.chain n).of_le h2, h3⟩
theorem std_up {B : Mx N} (h : Std N B) : ∃ A : Mx (N + 1), Std (N + 1) A ∧ Sm A B := by
  induction h with
  | chain k => exact ⟨_, .expand k (.chain 1), seed_expand N k⟩
  | expand n _ ih => obtain ⟨A, h1, h2⟩ := ih; exact ⟨_, h1.expand n, expand_sm h2 n⟩
theorem std_sm_aux (d : ℕ) : ∀ {A : Mx (N + d)} {B : Mx N}, Sm A B → (Std (N + d) A ↔ Std N B) := by
  induction d with
  | zero => intro A B h; obtain rfl : A = B := eq_of_sm (N := N) h; exact Iff.rfl
  | succ d ih =>
    intro A B h
    constructor
    · intro hA
      obtain ⟨-, C, h1, h2⟩ := std_zero_row (N := N + d) hA fun p => by rw [h.2]; exact ent_out B (by omega) p
      exact (ih (h2.symm.trans h)).mp h1
    · intro hB
      obtain ⟨A', h1, h2⟩ := std_up ((ih (rs_up B (by omega))).mpr hB)
      rwa [eq_of_sm (N := N + d + 1) (h.trans (h2.trans (rs_up B (by omega))).symm)]
/-- **Whether a matrix is standard does not depend on the number of zero rows at its bottom.** -/
theorem std_sm {A : Mx M} {B : Mx N} (h : Sm A B) : Std M A ↔ Std N B := by
  rcases le_total N M with c | c
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c; exact std_sm_aux d h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c; exact (std_sm_aux d h.symm).symm

end LogicUnity.CrossRepo.PatMat

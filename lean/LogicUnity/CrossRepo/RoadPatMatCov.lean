import LogicUnity.CrossRepo.RoadPatMatStd

/-!
# Patterns and Bashicu matrices: covering of matrices

`Covers A B`: there is an order-preserving map f of the columns of A into those of B that keeps all ancestor relations: if column i is an ancestor
of column j in A for the first k rows, then column f i one of column f j in B, for all k ≤ N. This is the covering of patterns, read for matrices.
* `Covers.refl`, `Covers.trans`, `Covers.length_le`, `Covers.of_prefix`: a beginning of A is covered by A.
* **`CovOrd N`**: the statement that a standard matrix covered by a standard one is not larger. `covOrd_iff`: the same with the lexicographic order.

Finite combinatorics only; no ordinals.
-/

namespace LogicUnity.CrossRepo.PatMat

variable {N : ℕ} {A B C : Mx N}

/-- f covers A by B. -/
def CovBy (f : ℕ → ℕ) (A B : Mx N) : Prop :=
  (∀ i j, i < j → j < A.length → f i < f j) ∧ (∀ i < A.length, f i < B.length) ∧
    ∀ k ≤ N, ∀ i j, j < A.length → Anc (ent A) k i j → Anc (ent B) k (f i) (f j)
/-- **A is covered by B.** -/
def Covers (A B : Mx N) : Prop := ∃ f, CovBy f A B

theorem Covers.refl (A : Mx N) : Covers A A := ⟨id, fun _ _ h _ => h, fun _ h => h, fun _ _ _ _ _ h => h⟩
theorem Covers.trans (h : Covers A B) (h' : Covers B C) : Covers A C := by
  obtain ⟨f, f1, f2, f3⟩ := h
  obtain ⟨g, g1, g2, g3⟩ := h'
  exact ⟨g ∘ f, fun i j l lj => g1 _ _ (f1 i j l lj) (f2 j lj), fun i l => g2 _ (f2 i l), fun k hk i j lj a => g3 k hk _ _ (f2 j lj) (f3 k hk i j lj a)⟩
theorem CovBy.le {f : ℕ → ℕ} (h : CovBy f A B) : ∀ i < A.length, i ≤ f i
  | 0, _ => Nat.zero_le _
  | i + 1, l => (h.le i (by omega)).trans_lt (h.1 i (i + 1) (by omega) l)
theorem Covers.length_le (h : Covers A B) : A.length ≤ B.length := by
  obtain ⟨f, h⟩ := h
  rcases Nat.eq_zero_or_pos A.length with e | e
  · omega
  · have := h.le (A.length - 1) (by omega); have := h.2.1 (A.length - 1) (by omega); omega
theorem ent_prefix (h : A <+: B) {p : ℕ} (l : p < A.length) (m : ℕ) : ent A p m = ent B p m := by
  obtain ⟨C, rfl⟩ := h
  unfold ent; split_ifs with hm
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left l]
  · rfl
theorem anc_prefix (h : A <+: B) {k i j : ℕ} (l : j < A.length) : Anc (ent A) k i j ↔ Anc (ent B) k i j :=
  anc_congr fun _ hp _ _ => ent_prefix h (by omega) _
theorem Covers.of_prefix (h : A <+: B) : Covers A B :=
  ⟨id, fun _ _ h _ => h, fun _ l => l.trans_le h.length_le, fun _ _ _ _ l a => (anc_prefix h l).mp a⟩

/-- **The statement**: a standard matrix that is covered by a standard one is not larger. -/
def CovOrd (N : ℕ) : Prop := ∀ A B : Mx N, Std N A → Std N B → Covers A B → Le A B
theorem covOrd_iff : CovOrd N ↔ ∀ A B : Mx N, Std N A → Std N B → Covers A B → lx A ≤ lx B := by
  refine forall₅_congr fun A B hA hB _ => ?_
  rw [le_iff, std_lt_iff hA hB, le_iff_eq_or_lt]
  exact or_congr_left ⟨fun h => h ▸ rfl, lx_inj⟩

end LogicUnity.CrossRepo.PatMat
#print axioms LogicUnity.CrossRepo.PatMat.covOrd_iff

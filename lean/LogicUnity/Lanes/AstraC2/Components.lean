import LogicUnity.Lanes.AstraC2.DigitBalance
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.GroupTheory.Perm.Finite

namespace LogicUnity.Lanes.AstraC2

open Matrix Polynomial LogicUnity.TrackC

noncomputable section

section Compression

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (R : n → n → Prop)

def Supported (A : Matrix n n ℝ) := ∀ i j, A i j ≠ 0 → R i j

/-- Erase edges between different strongly connected components of the support. -/
def componentPart (A : Matrix n n ℝ) : Matrix n n ℝ := by
  classical exact fun i j => if R j i then A i j else 0

variable (ht : ∀ {i j k}, R i j → R j k → R i k)

omit [DecidableEq n] in
include ht in
theorem component_mul {A B : Matrix n n ℝ} (ha : Supported R A) (hb : Supported R B) :
    componentPart R (A * B) = componentPart R A * componentPart R B := by
  classical
  ext i j
  simp only [componentPart, Matrix.mul_apply]
  split_ifs with hji
  · apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : A i k = 0
    · simp [h1]
    by_cases h2 : B k j = 0
    · simp [h2]
    simp [ht (hb k j h2) hji, ht hji (ha i k h1)]
  · symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : R k i
    · simp [hki, show ¬ R j k from fun hjk => hji (ht hjk hki)]
    · simp [hki]

include ht in
/-- Every nonzero determinant term follows closed walks. The same holds for the
characteristic matrix, where an extra factor on a diagonal is a length-zero walk. -/
theorem component_charpoly (hr : ∀ i, R i i) (A : Matrix n n ℝ) (ha : Supported R A) :
    (componentPart R A).charpoly = A.charpoly := by
  classical
  simp only [Matrix.charpoly, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hedge : ∀ i, R (σ i) i
  · have walk (m : ℕ) (i : n) : R ((σ ^ m) i) i := by
      induction m with
      | zero => simpa using hr i
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ht (hedge _) ih
    obtain ⟨m, hm, he⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have back (i : n) : R i (σ i) := by
      have he' : (σ ^ a) (σ i) = i := by
        change (σ ^ a * σ) i = i
        rw [← pow_succ, he]; rfl
      simpa only [he'] using walk a (σ i)
    apply Finset.prod_congr rfl
    intro i _
    simp [Matrix.charmatrix_apply, componentPart, back i]
  · push Not at hedge
    obtain ⟨i, hi⟩ := hedge
    have hne : σ i ≠ i := fun e => hi (by rw [e]; exact hr i)
    have hz : A (σ i) i = 0 := by_contra fun h => hi (ha _ _ h)
    have hc : componentPart R A (σ i) i = 0 := by simp [componentPart, hz]
    have e1 : (componentPart R A).charmatrix (σ i) i = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hc]; simp
    have e2 : A.charmatrix (σ i) i = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hz]; simp
    exact (Finset.prod_eq_zero (f := fun j => (componentPart R A).charmatrix (σ j) j) (Finset.mem_univ i) e1).trans
      (Finset.prod_eq_zero (f := fun j => A.charmatrix (σ j) j) (Finset.mem_univ i) e2).symm

end Compression

variable {d : ℕ} (I : MatrixInterp d)

def leading (a : Sym) : Matrix (Fin d) (Fin d) ℝ :=
  (I.mat a).submatrix Fin.castSucc Fin.castSucc

def returnsTo (i j : Fin d) := ∃ k : ℕ, 0 < (digitSum I ^ k) i.castSucc j.castSucc

def componentDigit (a : Sym) := componentPart (returnsTo I) (leading I a)

theorem returns_refl (i : Fin d) : returnsTo I i i :=
  ⟨0, by simp⟩

private theorem power_nn (m : ℕ) (i j : Fin (d+1)) : 0 ≤ (digitSum I ^ m) i j := by
  induction m generalizing i j with
  | zero => simpa using (one_entry_nonneg i j)
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l)
      (add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _))
        (add_nonneg (add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (I.nonneg _ _ _)))

theorem returns_trans {i j l : Fin d} (hij : returnsTo I i j)
    (hjl : returnsTo I j l) : returnsTo I i l := by
  obtain ⟨m, hm⟩ := hij
  obtain ⟨n, hn⟩ := hjl
  refine ⟨m+n, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact (mul_pos hm hn).trans_le (Finset.single_le_sum
    (fun k _ => mul_nonneg (power_nn I m i.castSucc k) (power_nn I n k l.castSucc))
      (Finset.mem_univ j.castSucc))

def IsDigit : Sym → Prop
  | .lmark | .rmark => False
  | _ => True

theorem leading_supported {a : Sym} (h : IsDigit a) : Supported (returnsTo I) (leading I a) := by
  intro i j hz
  refine ⟨1, ?_⟩
  have hn (s : Sym) := I.nonneg s i.castSucc j.castSucc
  change I.mat a i.castSucc j.castSucc ≠ 0 at hz
  have hpos := lt_of_le_of_ne (hn a) (Ne.symm hz)
  simp only [pow_one, digitSum, binarySum, ternarySum, Matrix.add_apply]
  have := hn .f
  have := hn .t
  have := hn .d0
  have := hn .d1
  have := hn .d2
  cases a <;> first | exact False.elim h | linarith

theorem componentDigit_charpoly {a : Sym} (h : IsDigit a) :
    (componentDigit I a).charpoly = (leading I a).charpoly :=
  component_charpoly (returnsTo I) (returns_trans I) (returns_refl I) _ (leading_supported I h)

private theorem leading_product (a b : Sym) (i j : Fin d) :
    (leading I a * leading I b) i j = I.eval [a,b] i.castSucc j.castSucc := by
  rw [eval_cons_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [leading, I.bottom_row]

private theorem two_by_two (hw : I.WeaklyOrients) {a b c e : Sym}
    (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (he : IsDigit e)
    {r : Rule} (hd : DigitRule r) (hl : r.lhs = [a,b]) (hr : r.rhs = [c,e]) :
    componentDigit I a * componentDigit I b = componentDigit I c * componentDigit I e := by
  classical
  unfold componentDigit
  rw [← component_mul (returnsTo I) (returns_trans I) (leading_supported I ha) (leading_supported I hb),
    ← component_mul (returnsTo I) (returns_trans I) (leading_supported I hc) (leading_supported I he)]
  ext i j
  simp only [componentPart]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [leading_product, leading_product, ← hl, ← hr]
    exact digit_eq_of_return I hw hd hk
  · rfl

theorem component_relations (hw : I.WeaklyOrients) :
    let C := componentDigit I
    C .f * C .d0 = C .d0 * C .f ∧ C .f * C .d1 = C .d0 * C .t ∧
    C .f * C .d2 = C .d1 * C .f ∧ C .t * C .d0 = C .d1 * C .t ∧
    C .t * C .d1 = C .d2 * C .f ∧ C .t * C .d2 = C .d2 * C .t := by
  exact ⟨two_by_two I hw trivial trivial trivial trivial (r := .f0) trivial rfl rfl,
    two_by_two I hw trivial trivial trivial trivial (r := .f1) trivial rfl rfl,
    two_by_two I hw trivial trivial trivial trivial (r := .f2) trivial rfl rfl,
    two_by_two I hw trivial trivial trivial trivial (r := .t0) trivial rfl rfl,
    two_by_two I hw trivial trivial trivial trivial (r := .t1) trivial rfl rfl,
    two_by_two I hw trivial trivial trivial trivial (r := .t2) trivial rfl rfl⟩

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.component_charpoly
#print axioms LogicUnity.Lanes.AstraC2.componentDigit_charpoly
#print axioms LogicUnity.Lanes.AstraC2.component_relations

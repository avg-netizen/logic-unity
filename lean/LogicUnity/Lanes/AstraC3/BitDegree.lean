import LogicUnity.Lanes.AstraC3.Nilpotence
import LogicUnity.TrackC.ProofsBitMoments

namespace LogicUnity.Lanes.AstraC3

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

noncomputable section
abbrev HomMat := Matrix (Fin 5) (Fin 5) ℝ

private def headBlock (A : HomMat) : Block := A.submatrix Fin.castSucc Fin.castSucc
private def goodRow (A : HomMat) := ∀ j : Fin 4, A 4 j.castSucc = 0

private theorem row_prod {A B : HomMat} (ha : goodRow A) (hb : goodRow B) : goodRow (A*B) := by
  intro j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  have h (k : Fin 4) := ha k
  simp only [h, show B (Fin.last 4) j.castSucc = 0 from hb j, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem head_prod (A B : HomMat) (hb : goodRow B) :
    headBlock (A*B) = headBlock A * headBlock B := by
  ext i j
  simp only [headBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [show B (Fin.last 4) j.castSucc = 0 from hb j,mul_zero,add_zero]

private theorem row_pow {A : HomMat} (ha : goodRow A) (k : ℕ) : goodRow (A^k) := by
  induction k with
  | zero =>
    intro j
    simp [show (4 : Fin 5) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm]
  | succ k ih => rw [pow_succ]; exact row_prod ih ha

private theorem head_pow {A : HomMat} (ha : goodRow A) (k : ℕ) :
    headBlock (A^k) = headBlock A ^ k := by
  induction k with
  | zero => simp [headBlock, Matrix.submatrix_one, Fin.castSucc_injective]
  | succ k ih => rw [pow_succ,head_prod _ _ ha,ih,pow_succ]



private theorem first_difference {m : List Bool} (h : 0 < m.count true) :
    ∃ a t, m = List.replicate a false ++ true :: t := by
  induction m with
  | nil => simp at h
  | cons b m ih =>
    cases b
    · obtain ⟨a,t,rfl⟩ := ih (by simpa using h)
      exact ⟨a+1,t,by simp [List.replicate_succ]⟩
    · exact ⟨0,m,by simp⟩

variable (I : MatrixInterp 4)

theorem five_differences_of_four
    (four : let F := leading I .f
            let B := fun n : ℕ => F^n * (leading I .t - F)
            ∀ a b c d, B a * B b * B c * B d = 0)
    (m : List Bool) (hm : 5 ≤ m.count true) :
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) m = 0 := by
  obtain ⟨a,m,rfl⟩ := first_difference (m := m) (by omega)
  have ct (n : ℕ) : (List.replicate n false).count true = 0 := by
    induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ] using ih
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨b,m,rfl⟩ := first_difference (m := m) (by omega)
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨c,m,rfl⟩ := first_difference (m := m) (by omega)
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨d,m,rfl⟩ := first_difference (m := m) (by omega)
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨e,m,rfl⟩ := first_difference (m := m) (by omega)
  let F := I.mat .f
  let E := I.mat .t - F
  let B := fun n : ℕ => F^n * E
  have gr (s : Sym) : goodRow (I.mat s) := fun j => by
    exact (I.bottom_row s j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))
  have ge : goodRow E := fun j => by simp [E,F,gr .f j,gr .t j]
  have be (j : Fin 5) : E (Fin.last 4) j = 0 := by
    simp only [E,F,Matrix.sub_apply,I.bottom_row,sub_self]
  have gb (n : ℕ) : goodRow (B n) := row_prod (row_pow (gr .f) n) ge
  let P := (B a * B b * B c * B d) * F^e
  have gp : goodRow P := row_prod (row_prod (row_prod (row_prod (gb a) (gb b)) (gb c)) (gb d)) (row_pow (gr .f) e)
  have bh (n : ℕ) : headBlock (B n) = (leading I .f)^n * (leading I .t - leading I .f) := by
    rw [show headBlock (B n) = headBlock (F^n)*headBlock E from head_prod _ _ ge,
      head_pow (gr .f)]
    rfl
  have hp : headBlock P = 0 := by
    dsimp only [P]
    rw [head_prod _ _ (row_pow (gr .f) e),head_prod _ _ (gb d),head_prod _ _ (gb c),head_prod _ _ (gb b),bh,bh,bh,bh,
      four,zero_mul]
  have col (i : Fin 5) (j : Fin 4) : P i j.castSucc = 0 := by
    refine Fin.lastCases (gp j) (fun k => ?_) i
    exact congrFun (congrFun hp k) j
  have pe : P*E = 0 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
    simp only [col,be,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,Matrix.zero_apply]
  change bitTerm F E _ = _
  simp only [bitTerm,List.map_append,List.map_cons,List.map_replicate,List.prod_append,
    Bool.false_eq_true,if_false,if_true,List.prod_cons,List.prod_replicate]
  have eq : B a * B b * B c * B d * F^e * E = 0 := pe
  simpa only [B,bitTerm,Matrix.mul_assoc,zero_mul] using congrArg (· * bitTerm F E m) eq

theorem regular_five_differences_zero (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hf : (leading I .f).det ≠ 0) (hb : (leading I .d1).det ≠ 0)
    (m : List Bool) (hm : 5 ≤ m.count true) : bitTerm (I.mat .f) (I.mat .t - I.mat .f) m = 0 :=
  five_differences_of_four I (regular_four_differences I hw h00 hf hb) m hm

theorem regular_bit_degree (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hf : (leading I .f).det ≠ 0) (hb : (leading I .d1).det ≠ 0) : BitDegree I 4 := by
  intro m hm
  simp [MatrixInterp.coef, regular_five_differences_zero I hw h00 hf hb m hm]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.regular_five_differences_zero
#print axioms LogicUnity.Lanes.AstraC3.regular_bit_degree

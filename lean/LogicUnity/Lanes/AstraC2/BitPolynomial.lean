import LogicUnity.Lanes.AstraC2.Nilpotence

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC Matrix

noncomputable section
abbrev HomMat := Matrix (Fin 4) (Fin 4) ℝ

private def headBlock (A : HomMat) : Mat3 := A.submatrix Fin.castSucc Fin.castSucc
private def goodRow (A : HomMat) := ∀ j : Fin 3, A 3 j.castSucc = 0

private theorem row_prod {A B : HomMat} (ha : goodRow A) (hb : goodRow B) : goodRow (A*B) := by
  intro j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  have h (k : Fin 3) := ha k
  simp only [h, show B (Fin.last 3) j.castSucc = 0 from hb j, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem head_prod (A B : HomMat) (hb : goodRow B) :
    headBlock (A*B) = headBlock A * headBlock B := by
  ext i j
  simp only [headBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [show B (Fin.last 3) j.castSucc = 0 from hb j,mul_zero,add_zero]

private theorem row_pow {A : HomMat} (ha : goodRow A) (k : ℕ) : goodRow (A^k) := by
  induction k with
  | zero =>
    intro j
    simp [show (3 : Fin 4) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm]
  | succ k ih => rw [pow_succ]; exact row_prod ih ha

private theorem head_pow {A : HomMat} (ha : goodRow A) (k : ℕ) :
    headBlock (A^k) = headBlock A ^ k := by
  induction k with
  | zero => simp [headBlock, Matrix.submatrix_one, Fin.castSucc_injective]
  | succ k ih => rw [pow_succ,head_prod _ _ ha,ih,pow_succ]

def matrixTerm (F E : HomMat) (m : List Bool) :=
  (m.map (fun b => if b then E else F)).prod

private theorem four_factors {m : List Bool} (h : 0 < m.count true) :
    ∃ a t, m = List.replicate a false ++ true :: t := by
  induction m with
  | nil => simp at h
  | cons b m ih =>
    cases b
    · obtain ⟨a,t,rfl⟩ := ih (by simpa using h)
      exact ⟨a+1,t,by simp [List.replicate_succ]⟩
    · exact ⟨0,m,by simp⟩

variable (I : MatrixInterp 3)

theorem four_differences_zero (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r)
    (m : List Bool) (hm : 4 ≤ m.count true) :
    matrixTerm (I.mat .f) (I.mat .t - I.mat .f) m = 0 := by
  obtain ⟨a,m,rfl⟩ := four_factors (m := m) (by omega)
  have ct (n : ℕ) : (List.replicate n false).count true = 0 := by
    induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ] using ih
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨b,m,rfl⟩ := four_factors (m := m) (by omega)
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨c,m,rfl⟩ := four_factors (m := m) (by omega)
  simp only [List.count_append,ct,zero_add,List.count_cons_self] at hm
  obtain ⟨d,m,rfl⟩ := four_factors (m := m) (by omega)
  let F := I.mat .f
  let E := I.mat .t - F
  let B := fun n : ℕ => F^n * E
  have gr (s : Sym) : goodRow (I.mat s) := fun j => by
    exact (I.bottom_row s j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))
  have ge : goodRow E := fun j => by simp [E,F,gr .f j,gr .t j]
  have be (j : Fin 4) : E (Fin.last 3) j = 0 := by
    simp only [E,F,Matrix.sub_apply,I.bottom_row,sub_self]
  have gb (n : ℕ) : goodRow (B n) := row_prod (row_pow (gr .f) n) ge
  let P := (B a * B b * B c) * F^d
  have gp : goodRow P := row_prod (row_prod (row_prod (gb a) (gb b)) (gb c)) (row_pow (gr .f) d)
  have bh (n : ℕ) : headBlock (B n) = (leading I .f)^n * (leading I .t - leading I .f) := by
    rw [show headBlock (B n) = headBlock (F^n)*headBlock E from head_prod _ _ ge,
      head_pow (gr .f)]
    rfl
  have hp : headBlock P = 0 := by
    dsimp only [P]
    rw [head_prod _ _ (row_pow (gr .f) d),head_prod _ _ (gb c),head_prod _ _ (gb b),bh,bh,bh,
      strict_three_differences I hw h00 hs,zero_mul]
  have col (i : Fin 4) (j : Fin 3) : P i j.castSucc = 0 := by
    refine Fin.lastCases (gp j) (fun k => ?_) i
    exact congrFun (congrFun hp k) j
  have pe : P*E = 0 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
    simp only [col,be,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,Matrix.zero_apply]
  change matrixTerm F E _ = _
  simp only [matrixTerm,List.map_append,List.map_cons,List.map_replicate,List.prod_append,
    Bool.false_eq_true,if_false,if_true,List.prod_cons,List.prod_replicate]
  have eq : B a * B b * B c * F^d * E = 0 := pe
  simpa only [B,matrixTerm,Matrix.mul_assoc,zero_mul] using congrArg (· * matrixTerm F E m) eq

end

def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

def fits : List Bool → List Bool → Bool
  | [], [] => true
  | a::m, b::w => (!a || b) && fits m w
  | _, _ => false

def binLetters (w : List Bool) : List Sym := w.map (fun b => if b then .t else .f)

def bits8 (n : ℕ) : List Bool := (List.range 8).reverse.map n.testBit

def feature (m b : List Bool) : ℕ := if fits m b then 1 else 0

noncomputable section

private theorem expansion (F E : HomMat) (w : List Bool) :
    matrixTerm F (F+E) w =
      ((masks w.length).map (fun m => if fits m w then matrixTerm F E m else 0)).sum := by
  induction w with
  | nil => simp [matrixTerm, masks, fits]
  | cons b w ih =>
    change (if b then F+E else F) * matrixTerm F (F+E) w = _
    rw [ih]
    simp only [List.length_cons,masks,List.map_append,List.map_map,List.sum_append,Function.comp_def,
      fits, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or]
    cases b <;> simp [matrixTerm, List.map_const', apply_ite (F * ·),
      ← List.sum_map_mul_left, add_mul]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    split <;> simp_all

def bitValue (I : MatrixInterp 3) (w : List Bool) := I.eval ([.lmark] ++ binLetters w ++ [.rmark]) 0 3

private def observe (I : MatrixInterp 3) (M : HomMat) := (I.mat .lmark * M * I.mat .rmark) 0 3

private theorem observed_sum (I : MatrixInterp 3) (L : List HomMat) :
    observe I L.sum = (L.map (observe I)).sum := by
  induction L with
  | nil => simp [observe]
  | cons _ _ ih =>
    simp only [List.sum_cons,List.map_cons,← ih]
    simp [observe, Matrix.mul_add, Matrix.add_mul]

private theorem bitExpansion (I : MatrixInterp 3) (w : List Bool) :
    bitValue I w = ((masks w.length).map (fun m => (feature m w : ℝ) *
      observe I (matrixTerm (I.mat .f) (I.mat .t - I.mat .f) m))).sum := by
  have prod (b : List Bool) : I.eval (binLetters b) =
      matrixTerm (I.mat .f) (I.mat .f + (I.mat .t - I.mat .f)) b := by
    induction b with
    | nil => rfl
    | cons a b ih =>
      change I.mat (if a then .t else .f) * I.eval (binLetters b) = _
      rw [ih]; cases a <;> simp [matrixTerm]
  simp only [bitValue, I.eval_append, MatrixInterp.eval, Matrix.mul_one,prod]
  change observe I _ = _
  rw [expansion,observed_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  by_cases h : fits m w <;> simp [feature,h,observe]

structure BitEdge where
  src : ℕ
  dst : ℕ
  weight : ℕ
deriving DecidableEq

def moment (data : List BitEdge) (side : BitEdge → ℕ) (m : List Bool) : ℕ :=
  (data.map (fun e => e.weight * feature m (bits8 (side e)))).sum

private theorem aggregate (I : MatrixInterp 3) (data : List BitEdge) (side : BitEdge → ℕ) :
    (data.map (fun e => (e.weight : ℝ) * bitValue I (bits8 (side e)))).sum =
      ((masks 8).map (fun m => (moment data side m : ℝ) *
        observe I (matrixTerm (I.mat .f) (I.mat .t - I.mat .f) m))).sum := by
  induction data with
  | nil => simp [moment]
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih, bitExpansion]
    simp only [bits8, List.length_map, List.length_reverse, List.length_range]
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    simp [moment, bits8]; ring

theorem no_strict_of_cubic_moments (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (data : List BitEdge)
    (hbal : ∀ m ∈ masks 8, m.count true ≤ 3 → moment data BitEdge.src m = moment data BitEdge.dst m)
    (hdec : ∀ r, I.StrictlyOrients r →
      (data.map (fun e => (e.weight : ℝ) * bitValue I (bits8 e.dst))).sum <
      (data.map (fun e => (e.weight : ℝ) * bitValue I (bits8 e.src))).sum) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have h := hdec r hs
  rw [aggregate I data BitEdge.src,aggregate I data BitEdge.dst] at h
  apply h.ne
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  by_cases h3 : m.count true ≤ 3
  · rw [hbal m hm h3]
  · simp [four_differences_zero I hw h00 hs m (by omega),observe]

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.four_differences_zero
#print axioms LogicUnity.Lanes.AstraC2.no_strict_of_cubic_moments

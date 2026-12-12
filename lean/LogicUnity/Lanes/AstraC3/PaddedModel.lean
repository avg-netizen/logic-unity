import LogicUnity.Lanes.AstraC3.PaddedMoment
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

def linearWord (I : MatrixInterp 4) (w : List Sym) : Block :=
  (I.eval w).submatrix Fin.castSucc Fin.castSucc

def wordColumn (I : MatrixInterp 4) (w : List Sym) : V4 :=
  fun i => I.eval w i.castSucc 4

theorem linearWord_append (I : MatrixInterp 4) (p q : List Sym) :
    linearWord I (p++q) = linearWord I p * linearWord I q := by
  ext i j
  simp only [linearWord,Matrix.submatrix_apply,I.eval_append,Matrix.mul_apply,Fin.sum_univ_castSucc,
    I.eval_bottom,Fin.castSucc_ne_last,if_false,mul_zero,add_zero]

theorem wordColumn_append (I : MatrixInterp 4) (p q : List Sym) :
    wordColumn I (p++q) = linearWord I p *ᵥ wordColumn I q + wordColumn I p := by
  ext i
  have bot : I.eval q 4 4 = 1 := (I.eval_bottom q (Fin.last 4)).trans (if_pos rfl)
  simp [wordColumn,linearWord,I.eval_append,Matrix.mul_apply,Fin.sum_univ_castSucc,
    bot, Matrix.mulVec,dotProduct]

private theorem lin_nil (I : MatrixInterp 4) : linearWord I [] = 1 := by
  simp [linearWord,MatrixInterp.eval,Matrix.submatrix_one,Fin.castSucc_injective]

private theorem lin_cons (I : MatrixInterp 4) (s : Sym) (w : List Sym) :
    linearWord I (s::w) = leading I s * linearWord I w := by
  rw [show s::w = [s]++w from rfl,linearWord_append]
  simp [linearWord,leading,MatrixInterp.eval]

def ExactLeading (I : MatrixInterp 4) : Prop :=
  let G := leading I
  RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2)

theorem trits_into (I : MatrixInterp 4) (rel : ExactLeading I) (hf : (leading I .f).det ≠ 0)
    (ht : (leading I .t).det ≠ 0) (c : List (Fin 3)) (v : V4) :
    linearWord I (c.map tritSym) *ᵥ v ∈ filtration (leading I .d0) c.length := by
  induction c with
  | nil => exact Submodule.mem_top
  | cons i r ih =>
    obtain ⟨_,_,_,_,_,bs,cs⟩ := ternary_filtration rel hf r.length
    simp only [List.map_cons,lin_cons,← mulVec_mulVec,List.length_cons]
    fin_cases i
    · exact ⟨_,ih,rfl⟩
    · exact bs _ ih
    · exact cs _ ih

private theorem prefix_normal (I : MatrixInterp 4) (U : Submodule ℝ V4) (f X : Block)
    (hx : X*f = f*X^2) (uf : acts (leading I .f) U) (ut : acts (leading I .t) U)
    (af : ∀ v ∈ U, f *ᵥ v = leading I .f *ᵥ v)
    (at' : ∀ v ∈ U, (f*X) *ᵥ v = leading I .t *ᵥ v) (p : List Bool) (v : V4) (hv : v ∈ U) :
    linearWord I (binWord p) *ᵥ v ∈ U ∧
      linearWord I (binWord p) *ᵥ v = (f^p.length * X^(bitNumber p)) *ᵥ v := by
  have pass (n : ℕ) : X * f^n = f^n * X^(2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        X * f^(n+1) = (X*f) * f^n := by rw [pow_succ',Matrix.mul_assoc]
        _ = f * (X * (X * f^n)) := by rw [hx,pow_two];simp only [Matrix.mul_assoc]
        _ = f * (f^n * (X^(2^n) * X^(2^n))) := by rw [ih,← Matrix.mul_assoc X,ih,Matrix.mul_assoc]
        _ = f^(n+1) * X^(2^(n+1)) := by rw [← pow_add,pow_succ 2,pow_succ' f,Matrix.mul_assoc];congr 3 <;> omega
  induction p with
  | nil => simpa [binWord,bitNumber,lin_nil] using hv
  | cons b p ih =>
    obtain ⟨im,eq⟩ := ih
    cases b
    · change linearWord I (.f::binWord p) *ᵥ v ∈ U ∧ _
      rw [lin_cons,← mulVec_mulVec]
      refine ⟨uf _ im,?_⟩
      change linearWord I (.f::binWord p) *ᵥ v = _
      rw [lin_cons,← mulVec_mulVec,← af _ im,eq,mulVec_mulVec]
      simp [bitNumber,pow_succ' f,Matrix.mul_assoc]
    · change linearWord I (.t::binWord p) *ᵥ v ∈ U ∧ _
      rw [lin_cons,← mulVec_mulVec]
      refine ⟨ut _ im,?_⟩
      change linearWord I (.t::binWord p) *ᵥ v = _
      rw [lin_cons,← mulVec_mulVec,← at' _ im,eq,mulVec_mulVec]
      simp only [bitNumber,if_true,List.length_cons,pow_add,pow_succ' f,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X,pass,Matrix.mul_assoc]

private theorem powers_kill (N : Block) (U : Submodule ℝ V4) (actsN : acts N U) (hz : N^4 = 0)
    {j : ℕ} (hj : Module.finrank ℝ U ≤ j) (v : V4) (hv : v ∈ U) : N^j *ᵥ v = 0 := by
  let g := N.toLin'.restrict actsN
  let w : U := ⟨v,hv⟩
  have eq (i : ℕ) : ((g^i) w : V4) = N^i *ᵥ v := by
    dsimp only [g]
    rw [Module.End.pow_restrict (f':=N.toLin') (p:=U) i actsN]
    change (N.toLin'^i) v = N^i *ᵥ v
    rw [← Matrix.toLin'_pow,Matrix.toLin'_apply]
  have w4 : w ∈ LinearMap.ker (g^4) := by
    apply Subtype.ext
    rw [eq,hz,Matrix.zero_mulVec];rfl
  have wn := Module.End.ker_pow_le_ker_pow_finrank g 4 w4
  rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le (f:=g) hj] at wn
  rw [← eq]
  exact congrArg Subtype.val (show (g^j) w = 0 from wn)

private theorem expand_power (X : Block) (v : V4) (n D : ℕ)
    (kill : ∀ j, D < j → (X-1)^j *ᵥ v = 0) :
    X^n *ᵥ v = ∑ j ∈ Finset.range (D+1), (n.choose j : ℝ) • ((X-1)^j *ᵥ v) := by
  let N := X-1
  have eq := (Commute.one_right N).add_pow n
  rw [show N+1=X by simp [N]] at eq
  simp only [one_pow,Matrix.mul_one,← nsmul_eq_mul'] at eq
  rw [eq,Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec,← Nat.cast_smul_eq_nsmul ℝ]
  by_cases e : n ≤ D
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have lt : n < j := by simp at hj;omega
    simp [Nat.choose_eq_zero_of_lt lt]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have lt : D < j := by simp at hj;omega
    simp [N,kill j lt]

/-- If a pad sends the suffix column into a regular subspace, the marked value
is polynomial in a fixed-length binary prefix after subtracting the prefix offset. -/
theorem padded_prefix_polynomial (I : MatrixInterp 4) (k D : ℕ)
    (U : Submodule ℝ V4) (uf : acts (leading I .f) U) (ut : acts (leading I .t) U)
    (wit : ∃ f X : Block, X*f = f*X^2 ∧ (X-1)^4 = 0 ∧ acts (X-1) U ∧
      (∀ v ∈ U, f *ᵥ v = leading I .f *ᵥ v) ∧ (∀ v ∈ U, (f*X) *ᵥ v = leading I .t *ᵥ v))
    (dim : Module.finrank ℝ U ≤ D+1) :
    ∃ coeff : List Sym → List Sym → ℕ → ℝ, ∀ (p : List Bool) (pad tail : List Sym),
      p.length = k → linearWord I pad *ᵥ wordColumn I tail ∈ U →
      I.eval ([.lmark] ++ binWord p ++ pad ++ tail) 0 4 =
        wordColumn I ([.lmark] ++ binWord p ++ pad) 0 +
          ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) * coeff pad tail j := by
  obtain ⟨f,X,hx,hz,un,af,at'⟩ := wit
  let left := linearWord I [.lmark]
  refine ⟨fun pad tail j => ((left * f^k) *ᵥ (((X-1)^j) *ᵥ
    (linearWord I pad *ᵥ wordColumn I tail))) 0, ?_⟩
  intro p pad tail hp mem
  let z := linearWord I pad *ᵥ wordColumn I tail
  have ex := expand_power X z (bitNumber p) D
    (fun j hj => powers_kill _ _ un hz (dim.trans (by omega)) z mem)
  have pre := (prefix_normal I U f X hx uf ut af at' p z mem).2
  let u := [.lmark] ++ binWord p ++ pad
  change wordColumn I (u ++ tail) 0 = _
  have sep := congrFun (wordColumn_append I u tail) 0
  rw [sep]
  change (linearWord I u *ᵥ wordColumn I tail) 0 + wordColumn I u 0 = _
  rw [show linearWord I u = (left * linearWord I (binWord p)) * linearWord I pad
    from (linearWord_append _ _ _).trans (by rw [linearWord_append])]
  simp only [← mulVec_mulVec]
  change (left *ᵥ (linearWord I (binWord p) *ᵥ z)) 0 + wordColumn I u 0 = _
  rw [pre,hp,← mulVec_mulVec,mulVec_mulVec _ left (f^k),ex,Matrix.mulVec_sum,Finset.sum_apply]
  simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [add_comm]
  simp only [← mulVec_mulVec, z, u]

/-- A binary model on a subspace gives a polynomial for every permitted pad which lands there. -/
theorem model_from_range (I : MatrixInterp 4) (k h D : ℕ) (allow : List (Fin 3) → Bool)
    (U : Submodule ℝ V4) (uf : acts (leading I .f) U) (ut : acts (leading I .t) U)
    (wit : ∃ f X : Block, X*f = f*X^2 ∧ (X-1)^4 = 0 ∧ acts (X-1) U ∧
      (∀ v ∈ U, f *ᵥ v = leading I .f *ᵥ v) ∧ (∀ v ∈ U, (f*X) *ᵥ v = leading I .t *ᵥ v))
    (dim : Module.finrank ℝ U ≤ D+1)
    (inside : ∀ c : List (Fin 3), c.length = h → allow c = true → ∀ v : V4, linearWord I (c.map tritSym) *ᵥ v ∈ U) :
    PadModel I k h D allow := by
  obtain ⟨coeff,hcoeff⟩ := padded_prefix_polynomial I k D U uf ut wit dim
  refine ⟨fun key => match key with
    | .offset p c => wordColumn I ([.lmark] ++ binWord p ++ c.map tritSym) 0
    | .term c s j => coeff (c.map tritSym) (binWord s ++ [.rmark]) j, ?_⟩
  intro e hp hc ok
  have eq : e.word = [.lmark] ++ binWord e.prefixBits ++ e.trits.map tritSym ++
      (binWord e.tailBits ++ [.rmark]) := by simp [PadPoint.word,List.append_assoc]
  rw [eq, hcoeff _ _ _ hp (inside _ hc ok _)]
  simp only [valueOfTerms,terms,List.map_cons,List.sum_cons,List.map_map,Nat.cast_one,one_mul]
  congr 1


/-- A ternary pad whose image has stabilized to dimension at most D+1 gives a
degree-D polynomial in the numerical binary prefix, plus an arbitrary prefix offset. -/
theorem model_of_stable (I : MatrixInterp 4) (rel : ExactLeading I)
    (hf : (leading I .f).det ≠ 0) (ht : (leading I .t).det ≠ 0) (tr : (leading I .f).trace ≠ 0)
    (k h D : ℕ) (stable : filtration (leading I .d0) (h+1) = filtration (leading I .d0) h)
    (dim : Module.finrank ℝ (filtration (leading I .d0) h) ≤ D+1) : PadModel I k h D := by
  obtain ⟨uf,ut,_,_,_,_,_⟩ := ternary_filtration rel hf h
  apply model_from_range I k h D _ _ uf ut (regular_binary_on_range rel hf ht tr stable) dim
  intro c hc _ v
  rw [← hc]
  exact trits_into I rel hf ht c v


end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.trits_into
#print axioms LogicUnity.Lanes.AstraC3.model_of_stable

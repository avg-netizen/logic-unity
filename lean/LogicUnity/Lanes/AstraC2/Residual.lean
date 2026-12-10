import LogicUnity.Lanes.AstraC2.Unipotent
import LogicUnity.Lanes.AstraC2.PrefixPaths

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC LogicUnity.Lanes.AstraC Matrix

noncomputable section

variable (I : MatrixInterp 3)

def linearWord (w : List Sym) : Mat3 := (I.eval w).submatrix Fin.castSucc Fin.castSucc

theorem linear_append (u v : List Sym) :
    linearWord I (u ++ v) = linearWord I u * linearWord I v := by
  ext i j
  simp only [linearWord, Matrix.submatrix_apply, I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc,
    I.eval_bottom, Fin.castSucc_ne_last, if_false, mul_zero, add_zero]

private theorem linear_single (s : Sym) : linearWord I [s] = leading I s := by
  simp [linearWord, leading, MatrixInterp.eval]

private theorem transport_power {X F : Mat3} (h : X * F = F * X^2) (k : ℕ) :
    X^k * F = F * X^(2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_add, Nat.mul_succ]

/-- Little-endian list of bits, read as a word starting at the leftmost digit. -/
private def binaryWord : List Bool → List Sym
  | [] => []
  | b :: w => binaryWord w ++ [if b then .t else .f]

private def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * binaryValue w + (if b then 1 else 0)

private theorem binary_form {F X : Mat3} (hf : leading I .f = F) (ht : leading I .t = F * X)
    (hx : X * F = F * X^2) (w : List Bool) :
    linearWord I (binaryWord w) = F^w.length * X^(binaryValue w) := by
  induction w with
  | nil =>
    simp [linearWord, binaryWord, binaryValue, MatrixInterp.eval, Matrix.submatrix_one,
      Fin.castSucc_injective]
  | cons b w ih =>
    rw [binaryWord, linear_append, linear_single, ih]
    cases b
    · simp only [Bool.false_eq_true, if_false, hf, binaryValue, add_zero, List.length_cons]
      rw [Matrix.mul_assoc, transport_power hx, ← Matrix.mul_assoc, ← pow_succ]
    · simp only [if_true, ht, binaryValue, List.length_cons]
      rw [← Matrix.mul_assoc _ F X, Matrix.mul_assoc _ (X ^ binaryValue w) F, transport_power hx,
        ← Matrix.mul_assoc _ F, ← pow_succ, Matrix.mul_assoc, ← pow_succ]

/-- Suffix subtraction cancels the common translation of the prefix. -/
def tailGap (p : List Sym) :=
  I.eval (withTail p true) 0 3 - I.eval (withTail p false) 0 3

private def tailVector (j : Fin 3) :=
  I.eval [.t, .t, .rmark] j.castSucc 3 - I.eval [.rmark] j.castSucc 3

private theorem tail_formula (p : List Sym) :
    tailGap I p = ((leading I .lmark * linearWord I p) *ᵥ tailVector I) 0 := by
  have hb (w : List Sym) : I.eval w (Fin.last 3) 3 = 1 :=
    (I.eval_bottom w (Fin.last 3)).trans (if_pos rfl)
  rw [← linear_single, ← linear_append]
  let p' := [.lmark] ++ p
  have entry (s : List Sym) : I.eval (p' ++ s) 0 3 =
      (∑ j : Fin 3, I.eval p' 0 j.castSucc * I.eval s j.castSucc 3) + I.eval p' 0 3 := by
    rw [I.eval_append, Matrix.mul_apply, Fin.sum_univ_castSucc, hb, mul_one]
    rfl
  change I.eval (p' ++ [.t,.t,.rmark]) 0 3 - I.eval (p' ++ [.rmark]) 0 3 =
    (linearWord I p' *ᵥ tailVector I) 0
  rw [entry, entry, add_sub_add_right_eq_sub]
  simp only [Matrix.mulVec, dotProduct, linearWord, Matrix.submatrix_apply, tailVector,
    mul_sub, Finset.sum_sub_distrib]
  rfl

theorem no_strict_of_prefix_balance (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (he : (189 : ℕ) • linearWord I prefix40 + (77 : ℕ) • linearWord I prefix44 =
      (264 : ℕ) • linearWord I prefix41 + (2 : ℕ) • linearWord I prefix62) :
    ∀ r, ¬ I.StrictlyOrients r := by
  have h (p : List Sym) (b : Bool) (path : List (Rule × ℕ))
      (hr : runDerivation path (withTail p b) = some (withTail p (!b))) :=
    I.rewrites_matGE hw (runDerivation_sound _ _ _ hr) 0 3
  have e40 : 0 ≤ tailGap I prefix40 := sub_nonneg.mpr (h _ true _ run40)
  have e41 : tailGap I prefix41 ≤ 0 := sub_nonpos.mpr (h _ false _ run41)
  have e44 : 0 ≤ tailGap I prefix44 := sub_nonneg.mpr (h _ true _ run44)
  have eq := congrArg (fun P : Mat3 => ((leading I .lmark * P) *ᵥ tailVector I) 0) he
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, ← tail_formula] at eq
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at eq
  apply no_strict_of_cert I hw h00 route62 _ _ run62 position62 uses62
  apply sub_nonneg.mp (show 0 ≤ tailGap I prefix62 by linarith)

theorem no_strict_of_linear_radix (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (he : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    (hn : (leading I .d1).det ≠ 0) : ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have hf : (leading I .f).det ≠ 0 := by
    rw [leading_det_three]; exact (dim3_strict_residual I h00 hw hs).2.ne
  have ha := ((radix_determinants he hf).2.1 hn).2.trans_ne hn
  obtain ⟨X, hX, ht, _, _, h2, h3⟩ := radix_translation he hf hn
  have hu := translation_unipotent hX hf ha h2 h3
  let F := leading I .f
  have normal := binary_form I (F := F) rfl ht h2
  have w40 : linearWord I prefix40 = F^5 * X^8 := normal [false,false,false,true,false]
  have w41 : linearWord I prefix41 = F^5 * X^9 := normal [true,false,false,true,false]
  have w44 : linearWord I prefix44 = F^5 * X^12 := normal [false,false,true,true,false]
  have w62 : linearWord I prefix62 = F^5 * X^30 := normal [false,true,true,true,true]
  apply no_strict_of_prefix_balance I hw h00 _ r hs
  rw [w40, w41, w44, w62, translation_power hu 8, translation_power hu 9,
    translation_power hu 12, translation_power hu 30]
  simp only [Matrix.mul_add, mul_smul_comm, Matrix.mul_one]
  norm_num [Nat.choose]; noncomm_ring

/-- A strict solution with nonsingular ternary 1 must have a digit gap on its
leading block at an entry with no return walk. -/
theorem strict_residual_split (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r} (hs : I.StrictlyOrients r) :
    ((leading I .d1).det = 0 ∧ (leading I .d2).det = 0 ∧
       (leading I .d0).det * (leading I .t).det = 0) ∨
    ((leading I .d1).det ≠ 0 ∧ ∃ q : Rule, DigitRule q ∧ ∃ i j : Fin 3,
      I.eval q.rhs i.castSucc j.castSucc < I.eval q.lhs i.castSucc j.castSucc ∧ ¬ returnsTo I j i) := by
  obtain ⟨_, hd, _, _, hz⟩ := strict_digit_spectra I hw h00 hs
  by_cases hn : (leading I .d1).det = 0
  · exact Or.inl ⟨hn, hd.trans hn, hz hn⟩
  right
  refine ⟨hn, ?_⟩
  by_contra! deny
  have eq (q : Rule) (hq : DigitRule q) (i j : Fin 3) :
      I.eval q.lhs i.castSucc j.castSucc = I.eval q.rhs i.castSucc j.castSucc := by
    apply le_antisymm _ (hw q _ _)
    by_contra! hlt
    obtain ⟨k, hk⟩ := deny q hq i j hlt
    exact hlt.ne (digit_eq_of_return I hw hq hk).symm
  have rel (a b c e : Sym) (q : Rule) (hq : DigitRule q)
      (hl : q.lhs = [a,b]) (hr : q.rhs = [c,e]) :
      leading I a * leading I b = leading I c * leading I e := by
    rw [← linear_single, ← linear_single I b, ← linear_single I c, ← linear_single I e,
      ← linear_append, ← linear_append]
    ext i j
    change I.eval [a,b] i.castSucc j.castSucc = I.eval [c,e] i.castSucc j.castSucc
    rw [← hl, ← hr]
    exact eq q hq i j
  apply no_strict_of_linear_radix I hw h00 _ hn r hs
  exact ⟨rel _ _ _ _ .f0 trivial rfl rfl, rel _ _ _ _ .f1 trivial rfl rfl,
    rel _ _ _ _ .f2 trivial rfl rfl, rel _ _ _ _ .t0 trivial rfl rfl,
    rel _ _ _ _ .t1 trivial rfl rfl, rel _ _ _ _ .t2 trivial rfl rfl⟩

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.no_strict_of_prefix_balance
#print axioms LogicUnity.Lanes.AstraC2.no_strict_of_linear_radix
#print axioms LogicUnity.Lanes.AstraC2.strict_residual_split

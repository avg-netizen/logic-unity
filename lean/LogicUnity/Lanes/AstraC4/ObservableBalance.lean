import LogicUnity.Lanes.AstraC2.Unipotent
import LogicUnity.Lanes.AstraC2.PrefixPaths

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

noncomputable section

private theorem transport_power {X F : Mat3} (h : X * F = F * X^2) (k : ℕ) :
    X^k * F = F * X^(2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_add, Nat.mul_succ]

/-- Little-endian bits specify a prefix with its most significant digit on the left. -/
private def binaryWord : List Bool → List Sym
  | [] => []
  | b :: w => binaryWord w ++ [if b then .t else .f]

private def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * binaryValue w + (if b then 1 else 0)

private theorem binary_form (G : Sym → Mat3) {X : Mat3} (ht : G .t = G .f * X)
    (hx : X * G .f = G .f * X^2) (w : List Bool) :
    ((binaryWord w).map G).prod = (G .f)^w.length * X^(binaryValue w) := by
  induction w with
  | nil => simp [binaryWord, binaryValue]
  | cons b w ih =>
    rw [binaryWord, List.map_append, List.prod_append, ih]
    cases b
    · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Matrix.mul_one, binaryValue, add_zero, List.length_cons]
      rw [Matrix.mul_assoc, transport_power hx, ← Matrix.mul_assoc, ← pow_succ]
    · simp only [if_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_one, ht, binaryValue, List.length_cons]
      rw [← Matrix.mul_assoc _ (G .f) X, Matrix.mul_assoc _ (X ^ binaryValue w) (G .f),
        transport_power hx, ← Matrix.mul_assoc _ (G .f), ← pow_succ, Matrix.mul_assoc,
        ← pow_succ]

/-- The real three-dimensional radix equations force the four-prefix balance. -/
theorem radix_prefix_balance (G : Sym → Mat3)
    (rel : RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2))
    (hf : (G .f).det ≠ 0) (h1 : (G .d1).det ≠ 0) :
    (189 : ℕ) • (prefix40.map G).prod + (77 : ℕ) • (prefix44.map G).prod =
      (264 : ℕ) • (prefix41.map G).prod + (2 : ℕ) • (prefix62.map G).prod := by
  have ha := ((radix_determinants rel hf).2.1 h1).2.trans_ne h1
  obtain ⟨X, hX, ht, _, _, h2, h3⟩ := radix_translation rel hf h1
  have hu := translation_unipotent hX hf ha h2 h3
  have normal := binary_form G ht h2
  have w40 : (prefix40.map G).prod = (G .f)^5 * X^8 := normal [false, false, false, true, false]
  have w44 : (prefix44.map G).prod = (G .f)^5 * X^12 := normal [false, false, true, true, false]
  have w41 : (prefix41.map G).prod = (G .f)^5 * X^9 := normal [true, false, false, true, false]
  have w62 : (prefix62.map G).prod = (G .f)^5 * X^30 := normal [false, true, true, true, true]
  rw [w40, w44, w41, w62, translation_power hu 8, translation_power hu 12,
    translation_power hu 9, translation_power hu 30]
  simp only [Matrix.mul_add, mul_smul_comm, Matrix.mul_one]
  norm_num [Nat.choose]
  noncomm_ring

/-- A three-dimensional radix representation of these four marked scalar gaps
precludes strict orientation in the original interpretation. -/
theorem no_strict_of_observable_prefixes {d : ℕ} (I : MatrixInterp (d+1))
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) (G : Sym → Mat3)
    (rel : RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2))
    (hf : (G .f).det ≠ 0) (h1 : (G .d1).det ≠ 0)
    (ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 3 → ℝ)
    (fidelity : ∀ p ∈ [prefix40, prefix44, prefix41, prefix62],
      I.eval (withTail p true) 0 (Fin.last (d+1)) -
        I.eval (withTail p false) 0 (Fin.last (d+1)) = ℓ ((p.map G).prod *ᵥ v)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  let gap (p : List Sym) := I.eval (withTail p true) 0 (Fin.last (d+1)) -
    I.eval (withTail p false) 0 (Fin.last (d+1))
  have observed (p : List Sym) (hp : p ∈ [prefix40, prefix44, prefix41, prefix62]) :
      gap p = ℓ ((p.map G).prod *ᵥ v) := fidelity p hp
  have routeLE (p : List Sym) (b : Bool) (path : List (Rule × ℕ))
      (hr : runDerivation path (withTail p b) = some (withTail p (!b))) :=
    I.rewrites_matGE hw (runDerivation_sound _ _ _ hr) 0 (Fin.last (d+1))
  have h40 : 0 ≤ gap prefix40 := sub_nonneg.mpr (routeLE _ true _ run40)
  have h44 : 0 ≤ gap prefix44 := sub_nonneg.mpr (routeLE _ true _ run44)
  have h41 : gap prefix41 ≤ 0 := sub_nonpos.mpr (routeLE _ false _ run41)
  have balance := congrArg (fun P : Mat3 => ℓ (P *ᵥ v)) (radix_prefix_balance G rel hf h1)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, map_add, map_nsmul,
    ← observed prefix40 (by simp), ← observed prefix44 (by simp),
    ← observed prefix41 (by simp), ← observed prefix62 (by simp)] at balance
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at balance
  apply no_strict_of_cert I hw h00 route62 _ _ run62 position62 uses62
  exact sub_nonneg.mp (show 0 ≤ gap prefix62 by linarith)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.radix_prefix_balance
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_observable_prefixes

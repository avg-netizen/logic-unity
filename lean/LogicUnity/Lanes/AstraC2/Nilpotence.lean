import LogicUnity.Lanes.AstraC2.FullRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LogicUnity.Lanes.AstraC2

open Matrix LogicUnity.TrackC
noncomputable section

/-- An eventually vanishing semigroup of endomorphisms on three states already
vanishes on all products of length three. Here length nine suffices as input. -/
private def kernelChain (B : ℕ → Mat3) : ℕ → Submodule ℝ (Fin 3 → ℝ)
  | 0 => ⊥
  | n+1 => ⨅ k, (kernelChain B n).comap (B k).mulVecLin

private theorem shorten (B : ℕ → Mat3)
    (nine : ∀ a b c d e f g h i,
      (B a * B b * B c) * (B d * B e * B f) * (B g * B h * B i) = 0) :
    ∀ a b c, B a * B b * B c = 0 := by
  let K := kernelChain B
  have grow (n : ℕ) : K n ≤ K (n+1) := by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact iInf_mono (fun k => Submodule.comap_mono ih)
  have last : K 9 = ⊤ := by
    apply top_unique
    intro v _
    simp only [K, kernelChain, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply,
      Submodule.mem_bot]
    intro i h g f e d c b a
    simp only [mulVec_mulVec]
    simpa only [← Matrix.mul_assoc, zero_mulVec] using congrArg (· *ᵥ v) (nine a b c d e f g h i)
  have stuck {n} (he : K n = K (n+1)) (q : ℕ) : K n = K (n+q) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      apply he.trans
      change (⨅ k, (K n).comap (B k).mulVecLin) = ⨅ k, (K (n+q)).comap (B k).mulVecLin
      rw [ih]
  have strict (n : ℕ) (hn : n ≤ 9) (h : K n ≠ ⊤) : K n < K (n+1) := by
    apply lt_of_le_of_ne (grow n)
    intro eq
    apply h
    simpa [Nat.add_sub_of_le hn,last] using stuck eq (9-n)
  have k3 : K 3 = ⊤ := by
    by_contra h3
    have h2 : K 2 ≠ ⊤ := fun h => h3 (top_unique (h ▸ grow 2))
    have h1 : K 1 ≠ ⊤ := fun h => h2 (top_unique (h ▸ grow 1))
    have h0 : K 0 ≠ ⊤ := fun h => h1 (top_unique (h ▸ grow 0))
    have a := Submodule.finrank_lt_finrank_of_lt (strict 0 (by decide) h0)
    have b := Submodule.finrank_lt_finrank_of_lt (strict 1 (by decide) h1)
    have c := Submodule.finrank_lt_finrank_of_lt (strict 2 (by decide) h2)
    have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h3)
    rw [finrank_top, Module.finrank_fin_fun] at d
    change Module.finrank ℝ (K 0) < Module.finrank ℝ (K 1) at a
    change Module.finrank ℝ (K 1) < Module.finrank ℝ (K 2) at b
    change Module.finrank ℝ (K 2) < Module.finrank ℝ (K 3) at c
    omega
  intro a b c
  apply Matrix.mulVec_injective
  funext v
  have hv : v ∈ K 3 := k3 ▸ Submodule.mem_top
  simp only [K, kernelChain, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply,
    Submodule.mem_bot] at hv
  simpa only [mulVec_mulVec, zero_mulVec, Matrix.mul_assoc] using hv c b a

private theorem internal_triple {F X : Mat3} (hu : (X-1)^3 = 0) (hx : X * F = F * X^2)
    (a b c : ℕ) :
    let B := fun n : ℕ => F^n * (F * X - F)
    B a * B b * B c = 0 := by
  let Y := X-1
  have cross : Y * F = (F * (X+1)) * Y := by
    dsimp [Y]
    calc (X-1)*F = X*F-F := by noncomm_ring
         _ = F*(X+1)*(X-1) := by rw [hx]; noncomm_ring
  have comm : Y * (X+1) = (X+1)*Y := by dsimp [Y]; noncomm_ring
  have pass (j : ℕ) : Y^j * F = F * (X+1)^j * Y^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (show Commute Y (X+1) from comm).pow_left j
      calc Y^(j+1)*F = Y^j * (Y*F) := by rw [pow_succ, Matrix.mul_assoc]
           _ = (Y^j*F) * ((X+1)*Y) := by rw [cross]; simp only [Matrix.mul_assoc]
           _ = (F*(X+1)^j) * ((Y^j*(X+1))*Y) := by rw [ih]; simp only [Matrix.mul_assoc]
           _ = F*(X+1)^(j+1)*Y^(j+1) := by rw [e.eq,pow_succ,pow_succ]; simp only [Matrix.mul_assoc]
  have preserve (j k : ℕ) (W : Mat3) (hz : Y^j * W = 0) :
      Y^j * (F^k * W) = 0 := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc F, ← Matrix.mul_assoc _ F, pass, Matrix.mul_assoc, ih, mul_zero]
  have lower (j k : ℕ) (W : Mat3) (hz : Y^(j+1) * W = 0) :
      Y^j * ((F^k * (F*X-F)) * W) = 0 := by
    have he : F*X-F = F*Y := by dsimp [Y]; noncomm_ring
    rw [he, ← Matrix.mul_assoc (F^k), ← pow_succ, Matrix.mul_assoc]
    exact preserve j (k+1) (Y*W) (by rwa [← Matrix.mul_assoc, ← pow_succ])
  have h0 : Y^3 * 1 = 0 := by simpa [Y] using hu
  have h := lower 0 a _ (lower 1 b _ (lower 2 c _ h0))
  simpa only [pow_zero, one_mul, mul_one, Matrix.mul_assoc] using h

private theorem strict_walk_product
    {R : Fin 3 → Fin 3 → Prop} (hr : ∀ i, R i i) (ht : ∀ {i j k}, R i j → R j k → R i k)
    {P Q U : Mat3} (hp : ∀ i j, P i j ≠ 0 → R i j ∧ ¬ R j i)
    (hq : ∀ i j, Q i j ≠ 0 → R i j ∧ ¬ R j i)
    (hu : ∀ i j, U i j ≠ 0 → R i j ∧ ¬ R j i) : P * Q * U = 0 := by
  ext i l
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h1 : P i j = 0
  · simp [h1]
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h2 : Q j k = 0
  · simp [h2]
  by_cases h3 : U k l = 0
  · simp [h3]
  obtain ⟨ij,ji⟩ := hp _ _ h1
  obtain ⟨jk,kj⟩ := hq _ _ h2
  obtain ⟨kl,lk⟩ := hu _ _ h3
  have h01 : i ≠ j := fun e => ji (e ▸ hr _)
  have h12 : j ≠ k := fun e => kj (e ▸ hr _)
  have h23 : k ≠ l := fun e => lk (e ▸ hr _)
  have h02 : i ≠ k := fun e => ji (e ▸ jk)
  have h13 : j ≠ l := fun e => kj (e ▸ kl)
  have h03 : i ≠ l := fun e => ji (e ▸ ht jk kl)
  omega

section Support

variable {R : Fin 3 → Fin 3 → Prop} (hr : ∀ i,R i i) (ht : ∀ {i j k}, R i j → R j k → R i k)

include ht in
private theorem supp_mul {P Q : Mat3} (hp : Supported R P) (hq : Supported R Q) :
    Supported R (P*Q) := by
  intro i j hn
  by_contra h
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hz : P i k = 0
  · simp [hz]
  · have : Q k j = 0 := by_contra fun h' => h (ht (hp _ _ hz) (hq _ _ h'))
    simp [this]

include hr ht in
private theorem supp_pow {P : Mat3} (hp : Supported R P) (n : ℕ) : Supported R (P^n) := by
  induction n with
  | zero =>
    intro i j h
    by_cases e : i=j
    · subst j; exact hr i
    · simp [e] at h
  | succ n ih => rw [pow_succ]; exact supp_mul (R := R) ht ih hp

include hr ht in
private theorem part_pow {P : Mat3} (hp : Supported R P) (n : ℕ) :
    componentPart R (P^n) = componentPart R P ^ n := by
  classical
  induction n with
  | zero =>
    ext i j
    by_cases e : i=j
    · subst j; simp [componentPart,hr]
    · simp [componentPart,e]
  | succ n ih =>
    rw [pow_succ, component_mul R ht (supp_pow hr ht hp n) hp, ih, pow_succ]

end Support

/-- In the original leading blocks every product with three binary differences,
separated by arbitrary powers of f, vanishes. -/
theorem strict_three_differences (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    let F := leading I .f
    let B := fun n : ℕ => F^n * (leading I .t - F)
    ∀ a b c, B a * B b * B c = 0 := by
  classical
  let F := leading I .f
  let T := leading I .t
  let D := T-F
  let B := fun n : ℕ => F^n * D
  let R := returnsTo I
  let C := componentPart R
  have rf := returns_refl I
  have rt := @returns_trans _ I
  have suppF := leading_supported I (a := .f) trivial
  have suppT := leading_supported I (a := .t) trivial
  have suppD : Supported R D := by
    intro i j h
    by_contra hn
    have ef : F i j = 0 := by_contra fun e => hn (suppF i j e)
    have et : T i j = 0 := by_contra fun e => hn (suppT i j e)
    exact h (by simp [D,et,ef])
  have suppB (n : ℕ) : Supported R (B n) := supp_mul (@rt) (supp_pow rf (@rt) suppF n) suppD
  have reg (s : Sym) (h : IsDigit s) : (componentDigit I s).det ≠ 0 := by
    rw [component_det I h]; exact strict_all_nonsingular I hw h00 hs s h
  obtain ⟨X,hX,hT,_,_,h2,h3⟩ := radix_translation (radix_components I hw)
    (reg .f trivial) (reg .d1 trivial)
  have hU := translation_unipotent hX (reg .f trivial) (reg .d0 trivial) h2 h3
  have partD : C D = componentDigit I .t - componentDigit I .f := by
    ext i j; simp [C, componentDigit, componentPart, D,T,F,R]; split_ifs <;> simp
  have cb (k : ℕ) : C (B k) = (componentDigit I .f)^k * (componentDigit I .f * X - componentDigit I .f) := by
    rw [show C (B k) = C (F^k) * C D from component_mul R (@rt) (supp_pow rf (@rt) suppF k) suppD,
      partD, hT, show C (F^k) = _ from part_pow rf (@rt) suppF k]
    rfl
  have triple (a b c : ℕ) : C (B a * B b * B c) = 0 := by
    rw [show C (B a * B b * B c) = C (B a * B b) * C (B c) from
        component_mul R (@rt) (supp_mul (@rt) (suppB a) (suppB b)) (suppB c),
      show C (B a * B b) = C (B a) * C (B b) from component_mul R (@rt) (suppB a) (suppB b),
      cb,cb,cb]
    exact internal_triple hU h2 a b c
  have cross (a b c : ℕ) (i j : Fin 3) (hn : (B a * B b * B c) i j ≠ 0) : R i j ∧ ¬ R j i := by
    refine ⟨supp_mul (@rt) (supp_mul (@rt) (suppB a) (suppB b)) (suppB c) i j hn, ?_⟩
    intro hji
    exact hn (by simpa [C,componentPart,hji] using congrFun (congrFun (triple a b c) i) j)
  exact shorten B (fun a b c d e f g h i =>
    strict_walk_product rf (@rt) (cross a b c) (cross d e f) (cross g h i))

end
end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.strict_three_differences

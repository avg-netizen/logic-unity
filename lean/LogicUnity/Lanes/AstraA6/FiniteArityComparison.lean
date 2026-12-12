import LogicUnity.Lanes.AstraA6.FiniteArityAbsorption
import LogicUnity.Lanes.OpusA4.Xi

/-! Comparison of the fixed-point and range-intersection hierarchies in A-R47 §§3–5. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.OpusA4

/-- The positive normal bases whose fixed points are epsilon numbers. -/
structure EpsilonBase (f : O → O) : Prop where
  normal : IsNormal f
  positive : 0 < f 0
  epsilon : ∀ z, f z = z → ω ^ z = z

private abbrev ComparesAt (S : (O → O) → O → O) (d : ℕ) :=
  ∀ {g}, EpsilonBase g → EpsilonBase (S g) ∧ deriv (S g) = higherDerivative d g

section Stages

variable {S : (O → O) → O → O} {d : ℕ} {f : O → O}

private theorem step_eq_of_stages {g h : O → O} (hg : EpsilonBase g)
    (e : g = h ∨ deriv g = h) : higherDerivative d g = higherDerivative d h := by
  rcases e with rfl | rfl
  · rfl
  · exact (higherDerivative_absorption d hg.normal hg.positive hg.epsilon).symm

private theorem compare_limit {l : O} (hl : IsSuccLimit l)
    (ih : ∀ j < l, EpsilonBase (Lv S f j) ∧
      (Lv S f j = rangeHierarchy (higherDerivative d) f j ∨
        deriv (Lv S f j) = rangeHierarchy (higherDerivative d) f j)) :
    Lv S f l = rangeHierarchy (higherDerivative d) f l := by
  rw [Lv_limit _ _ hl, derivFamily_eq_enumOrd (f := fun j : Set.Iio l => Lv S f j.1)
    (fun j => (ih j.1 j.2).1.normal), rangeHierarchy_limit _ _ hl]
  congr 1
  ext z
  rw [Set.mem_iInter]
  constructor
  · intro hz j hj
    have fx : Lv S f j z = z := hz ⟨j, hj⟩
    rcases (ih j hj).2 with e | e
    · exact ⟨z, e ▸ fx⟩
    · rw [← e]
      exact (mem_range_deriv (ih j hj).1.normal).2 fx
  · intro hz j
    obtain ⟨c, e⟩ := ih j.1 j.2
    have h := hz (j.1 + 1) (hl.add_one_lt j.2)
    rw [rangeHierarchy_succ, ← step_eq_of_stages c e] at h
    obtain ⟨x, hx⟩ := h
    rw [← hx]
    exact (higherDerivative_step d).fixes c.normal c.positive x

private theorem compare_stages (hs : ComparesAt S d) (hf : EpsilonBase f) (a : O) :
    EpsilonBase (Lv S f a) ∧ (Lv S f a = rangeHierarchy (higherDerivative d) f a ∨
      deriv (Lv S f a) = rangeHierarchy (higherDerivative d) f a) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [Lv_zero, rangeHierarchy_zero]; exact ⟨hf, Or.inl rfl⟩
  | add_one a ih =>
    rw [Lv_succ, rangeHierarchy_succ]
    exact ⟨(hs ih.1).1, Or.inr ((hs ih.1).2.trans (step_eq_of_stages ih.1 ih.2))⟩
  | limit l hl ih =>
    have eqn := compare_limit hl ih
    rw [eqn]
    have st := rangeHierarchy_stages (higherDerivative_step d) hf.normal hf.positive l
    refine ⟨⟨st.1, st.2.1, fun z hz => hf.epsilon z ?_⟩, Or.inl rfl⟩
    have h := st.2.2 0 hl.bot_lt z
    rwa [rangeHierarchy_zero, hz] at h

private theorem compare_acceleration (hs : ComparesAt S d) (hf : EpsilonBase f) (a : O) :
    Sx S f a = rangeHierarchy (higherDerivative d) f (ω * a) 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Sx, mul_zero, Lv_zero, rangeHierarchy_zero]
  · exact congrFun (compare_limit (isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 ha))
      (fun j _ => compare_stages hs hf j)) 0

private theorem compare_next (hs : ComparesAt S d) : ComparesAt (Sx S) (d+1) := by
  intro f hf
  let q := fun a => rangeHierarchy (higherDerivative d) f a 0
  have hq : IsNormal q := rangeHierarchy_diag_normal (higherDerivative_step d) hf.normal hf.positive
  have acc : Sx S f = q ∘ (fun a => ω * a) := funext (compare_acceleration hs hf)
  have hn : IsNormal (Sx S f) := acc ▸ hq.comp (isNormal_mul_right omega0_pos)
  have eps {z : O} (hz : q z = z) : ω ^ z = z := by
    obtain ⟨x, hx⟩ := (mem_range_deriv hq).2 hz
    apply hf.epsilon
    rw [← hx]
    exact (higherDerivative_step (d+1)).fixes hf.normal hf.positive x
  have fixed (z : O) : Sx S f z = z ↔ q z = z := by
    rw [acc, Function.comp_apply]
    constructor
    · intro e
      exact le_antisymm ((hq.monotone (isNormal_mul_right omega0_pos).strictMono.le_apply).trans e.le)
        hq.strictMono.le_apply
    · intro e
      have he := eps e
      have hp : 0 < z := by
        have h := (rangeHierarchy_stages (higherDerivative_step d) hf.normal hf.positive z).2.1
        exact h.trans_eq e
      have bound := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hp)
      rw [opow_one, he] at bound
      have mz : ω * z = z := by
        calc
          ω * z = ω * ω ^ z := congrArg (ω * ·) he.symm
          _ = ω ^ (1 + z) := (opow_one_add _ _).symm
          _ = z := by rw [one_add_of_omega0_le bound, he]
      rwa [mz]
  refine ⟨⟨hn, Sx_zero ▸ hf.positive, fun z e => eps ((fixed z).1 e)⟩, ?_⟩
  change deriv _ = deriv q
  rw [deriv_eq_enumOrd hn, deriv_eq_enumOrd hq]
  congr 1
  ext z
  exact fixed z

end Stages

private theorem Sd_compares (d : ℕ) : ComparesAt (Sd d) d := by
  induction d with
  | zero =>
    intro f hf
    have hn : IsNormal (diagonal f) := isNormal_veblenWith_zero hf.normal hf.positive
    refine ⟨⟨hn, veblenWith_pos hf.normal hf.positive, fun z e => ?_⟩, rfl⟩
    exact hf.epsilon z (diagonal_deriv_fixes_base hf.normal hf.positive ((mem_range_deriv hn).2 e))
  | succ d ih => exact compare_next ih

/-- A-R47 (1). The derivative of the repository operator at depth `d` is the standard
finite-arity diagonal derivative `Δ_(d+1)`. -/
theorem deriv_Sd (d : ℕ) {f : O → O} (hf : EpsilonBase f) :
    deriv (Sd d f) = higherDerivative d f := (Sd_compares d hf).2

/-- Every ordinal stage preserves a normal positive epsilon base,
without requiring a separate raw-action calibration. -/
theorem epsilonBase_Lv (d : ℕ) {f : O→O} (hf : EpsilonBase f) (a : O) :
    EpsilonBase (Lv (Sd d) f a) := (compare_stages (Sd_compares d) hf a).1

/-- One transformer step's fixed points already fix its input base. -/
theorem Sd_fixed_implies_base_fixed (d : ℕ) {f : O→O} (hf : EpsilonBase f)
    {a : O} (fix : Sd d f a=a) : f a=a := by
  have M := (Sd_compares d hf).1.normal
  have h := (mem_range_deriv M).mpr fix
  rw [deriv_Sd d hf] at h
  obtain ⟨i,rfl⟩ := h
  exact (higherDerivative_step d).fixes hf.normal hf.positive i

/-- A-R47 (7), successor clause. -/
theorem deriv_Lv_succ (d : ℕ) {f : O → O} (hf : EpsilonBase f) (a : O) :
    deriv (Lv (Sd d) f (a+1)) = rangeHierarchy (higherDerivative d) f (a+1) := by
  have h := compare_stages (Sd_compares d) hf a
  rw [Lv_succ, rangeHierarchy_succ, deriv_Sd d h.1, step_eq_of_stages h.1 h.2]

/-- A-R47 (7), nonzero limit clause. -/
theorem Lv_eq_rangeHierarchy_limit (d : ℕ) {f : O → O} (hf : EpsilonBase f) {l : O}
    (hl : IsSuccLimit l) : Lv (Sd d) f l = rangeHierarchy (higherDerivative d) f l :=
  compare_limit hl (fun j _ => compare_stages (Sd_compares d) hf j)

/-- A-R47 (9). Each repository diagonal samples the standard hierarchy at `ω*a`. -/
theorem Sd_succ_eq_rangeHierarchy (d : ℕ) {f : O → O} (hf : EpsilonBase f) (a : O) :
    Sd (d+1) f a = rangeHierarchy (higherDerivative d) f (ω*a) 0 :=
  compare_acceleration (Sd_compares d) hf a

/-- A-R47 (2). Every positive finite iterate has the same derivative calibration. -/
theorem deriv_Sd_iterate (d n : ℕ) {f : O → O} (hf : EpsilonBase f) :
    deriv ((Sd d)^[n+1] f) = (higherDerivative d)^[n+1] f := by
  have base (k : ℕ) : EpsilonBase ((Sd d)^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact (Sd_compares d ih).1
  induction n with
  | zero => exact deriv_Sd d hf
  | succ n ih =>
    have c := base (n+1)
    rw [Function.iterate_succ_apply', deriv_Sd d c, ← higherDerivative_absorption d c.normal c.positive c.epsilon,
      ih, Function.iterate_succ_apply' (higherDerivative d) (n+1)]

open LogicUnity.Lanes.AstraA2.Operators

private theorem scale_zero_epsilonBase : EpsilonBase (scale 0) :=
  ⟨(calibrates 0).normal, (calibrates 0).positive, (calibrates 0).epsilon⟩

/-- A-R47 (10). The rank at depth `d+2` is the omega stage of the standard iteration. -/
theorem P_eq_rangeHierarchy (d : ℕ) :
    B (d+2) (action 0) 0 = rangeHierarchy (higherDerivative d) (scale 0) ω 0 := by
  rw [P_eq_Lv, Lv_eq_rangeHierarchy_limit d scale_zero_epsilonBase isSuccLimit_omega0]

/-- A-R47 (12). The omega-stage value lies strictly between consecutive diagonal derivatives. -/
theorem rangeHierarchy_omega_interleaves (d : ℕ) {f : O → O} (hf : EpsilonBase f) :
    higherDerivative d f 0 < rangeHierarchy (higherDerivative d) f ω 0 ∧
      rangeHierarchy (higherDerivative d) f ω 0 < higherDerivative (d+1) f 0 := by
  let q := fun a => rangeHierarchy (higherDerivative d) f a 0
  have hn : IsNormal q := rangeHierarchy_diag_normal (higherDerivative_step d) hf.normal hf.positive
  let z := higherDerivative (d+1) f 0
  have hfix : q z = z := (mem_range_deriv hn).1 ⟨0, rfl⟩
  have pos : 0 < z := (rangeHierarchy_stages (higherDerivative_step d) hf.normal hf.positive z).2.1.trans_eq hfix
  have he := hf.epsilon z ((higherDerivative_step (d+1)).fixes hf.normal hf.positive 0)
  have h1 := (AstraA5.large_of_epsilon pos he).1
  have hw : ω < z := by simpa only [opow_one] using ((isNormal_opow one_lt_omega0).strictMono h1).trans_eq he
  have low := hn.strictMono (show (0 : O)+1 < ω by simp)
  dsimp only [q] at low
  rw [rangeHierarchy_succ, rangeHierarchy_zero] at low
  exact ⟨low, (hn.strictMono hw).trans_eq hfix⟩

/-- The intrinsic pending-copy supremum is the supremum of the standard positive finite
arity diagonal derivatives at zero over ordinal exponentiation. -/
theorem candidate_eq_iSup_higherDerivative : candidate = ⨆ d : ℕ, higherDerivative d (scale 0) 0 := by
  rw [candidate_eq_iSup_Lv]
  simp_rw [Lv_eq_rangeHierarchy_limit _ scale_zero_epsilonBase isSuccLimit_omega0]
  apply le_antisymm <;> apply Ordinal.iSup_le <;> intro d
  · exact (rangeHierarchy_omega_interleaves d scale_zero_epsilonBase).2.le.trans
      (Ordinal.le_iSup (fun r : ℕ => higherDerivative r (scale 0) 0) (d+1))
  · exact (rangeHierarchy_omega_interleaves d scale_zero_epsilonBase).1.le.trans
      (Ordinal.le_iSup (fun r : ℕ => rangeHierarchy (higherDerivative r) (scale 0) ω 0) d)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.deriv_Sd
#print axioms LogicUnity.Lanes.AstraA6.deriv_Lv_succ
#print axioms LogicUnity.Lanes.AstraA6.Lv_eq_rangeHierarchy_limit
#print axioms LogicUnity.Lanes.AstraA6.Sd_succ_eq_rangeHierarchy
#print axioms LogicUnity.Lanes.AstraA6.deriv_Sd_iterate
#print axioms LogicUnity.Lanes.AstraA6.P_eq_rangeHierarchy
#print axioms LogicUnity.Lanes.AstraA6.rangeHierarchy_omega_interleaves
#print axioms LogicUnity.Lanes.AstraA6.candidate_eq_iSup_higherDerivative

import LogicUnity.CrossRepo.Wilken2021MuProbe

/-! Definition 3.6 and the normal form underlying 3.14. -/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {Ω A : ℕ → Ordinal.{0}} {α x y : Ordinal.{0}}

noncomputable def muOp (Ω A : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  let q := argD Ω α / Ω 1
  let x := iotaT Ω A (limPart q)
  ω ^ (x + ↑(chi A x) + q % ω)

def muBase (τ α : Ordinal.{0}) := muOp (baseΩ τ) (baseΩ α) α

def muExt (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) :=
  if α = oneInf Ω then infOp α else muOp Ω (baseΩ α) α

def lambdaExt (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) :=
  if α = oneInf Ω then infOp α else lambdaOp Ω (baseΩ α) α

/-- The additional limit-index clause, separate from the two-place extension. -/
def lambdaUpsilon (i : Ordinal.{0}) := upsilon (i+1)

theorem muExt_oneInf : muExt Ω (oneInf Ω) = infOp (oneInf Ω) := if_pos rfl
theorem lambdaExt_oneInf : lambdaExt Ω (oneInf Ω) = infOp (oneInf Ω) := if_pos rfl

theorem muOp_isPrincipal : IsPrincipal (· + ·) (muOp Ω A α) := isPrincipal_add_omega0_opow _

variable (L : Ladder Ω) (M : Ladder A)
include L in
theorem muOp_eq {k : ℕ} (hx : ω ∣ x) (h : argD Ω α = Ω 1 * (x + ↑k)) :
    muOp Ω A α = ω ^ (iotaT Ω A x + ↑(chi A (iotaT Ω A x)) + ↑k) := by
  simp only [muOp,h,Ordinal.mul_div_cancel _ (L.pos 1).ne',(split_lim_nat k hx).1,(split_lim_nat k hx).2]

include L M in
private theorem itMod (hi : A 0 < oneInf Ω) (ea : ω ^ A 0 = A 0) {n : ℕ} (t : IT Ω A n x y) :
    x % ω = y % ω := by
  have w := omega0_le_of_opow_self ea
  have f : ∀ {a p : Ordinal.{0}}, p ≠ 0 → IsPrincipal (· + ·) p → ω ≤ p → p ∣ a → (a+p) % ω = 0 := by
    intro a p hp pp l d
    have v := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' pp hp l
    exact Ordinal.mod_eq_zero_of_dvd (dvd_add' (dvd_trans v d) v)
  induction t with
  | par => rfl
  | @add n m a p b q _ pp hp d _ _ u d' ih _ =>
    rcases lt_or_ge p (A 0) with l|l
    · have e := (u.facts L M hi).2.2.2.1 l
      subst q
      conv_lhs => rw [← Ordinal.div_add_mod a ω,add_assoc,Ordinal.mul_add_mod_self,ih]
      conv_rhs => rw [← Ordinal.div_add_mod b ω,add_assoc,Ordinal.mul_add_mod_self]
    have g := (u.facts L M hi).2.2.2.2.2
    rw [f hp pp (w.trans l) d, f (mt g.1.mpr hp) (g.2.mp pp) (w.trans (u.ge_alpha L M hi l).2) d']
  | @theta n k a b _ _ _ =>
    rw [Ordinal.mod_eq_zero_of_dvd (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
      (thetaLim_principal L _ _) (thetaLim_pos L _ _).ne'
      (omega0_lt_Omega_succ L |>.le.trans (Omega_le_thetaLim L _ _))),
      Ordinal.mod_eq_zero_of_dvd (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
      (thetaLim_principal M _ _) (thetaLim_pos M _ _).ne'
      (w.trans ((M.strictMono.monotone (Nat.zero_le k)).trans (Omega_le_thetaLim M _ _))))]

include L in
private theorem restrPrefix {a : Ordinal.{0}} {k : ℕ} (h : TRestr Ω α (a + ↑k)) : TRestr Ω α a := by
  have s : ∀ e, Summand e a → Summand e (a + ↑k) := fun e he => summand_add_left he
    ((natCast_lt_omega0 k).trans_le (by
      simpa only [opow_one] using opow_le_opow_right (a := ω) omega0_pos (show 1 ≤ e + 1 from le_add_self)))
  exact ⟨TLim_of_summands_subset L h.1 s,(starLim_le_of_summands L (TLim_mono L h.1 1 (by decide)) s).trans_lt h.2⟩

include L M in
theorem mu_normal (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) :
    ∃ x : Ordinal.{0}, ∃ k : ℕ, ω ∣ x ∧ x + ↑k ≠ 0 ∧
      iotaT Ω A (argD Ω α) = α * (x + ↑k) ∧ muOp Ω A α = ω ^ (x + ↑(k + chi A x)) := by
  subst α
  have hi := (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1
  have lo := t.2.2.1
  have ea := (eps_of_argD_ne_zero L t d).1
  obtain ⟨_,_,u⟩ := IT.total L M hi lo (argD_mem_TRestr L t)
  obtain ⟨_,q,r,v,b,c⟩ := IT.divideOmega L M hi lo ea u (lvl_dvd 0 _)
  obtain ⟨k,g⟩ := exists_lim_nat q
  have tr := v.tsub L M hi
  rw [g] at tr b
  obtain ⟨_,x,j⟩ := IT.total L M hi lo (restrPrefix L tr)
  have z : ω ∣ x := Ordinal.dvd_iff_mod_eq_zero.mpr ((itMod L M hi ea j).symm.trans
    (Ordinal.mod_eq_zero_of_dvd (omega0_dvd_limPart q)))
  obtain ⟨_,a⟩ := IT.add_dom L M hi _ j (.par ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self ea)))
  rw [← g] at a
  have h := v.unique L M hi a
  refine ⟨x,k,z,?_,?_,?_⟩
  · rw [← h,ne_eq, ← (v.facts L M hi).2.2.2.2.2.1]
    intro l
    apply d
    rw [b,← g,l,mul_zero]
  · rw [iotaT_eq L M hi u,c,h]
  · rw [muOp_eq L (omega0_dvd_limPart q) b,iotaT_eq L M hi j, Nat.add_comm, Nat.cast_add,add_assoc]

include L M in
theorem omega_le_muOp (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) : ω ≤ muOp Ω A α := by
  obtain ⟨x,k,_,p,_,h⟩ := mu_normal L M e t d
  rw [h,Nat.cast_add,← add_assoc]
  exact (opow_one ω).ge.trans (opow_le_opow_right omega0_pos ((Order.one_le_iff_ne_zero.mpr p).trans le_self_add))

include L M in
theorem one_lt_muOp (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) : 1 < muOp Ω A α :=
  one_lt_omega0.trans_le (omega_le_muOp L M e t d)

theorem mu_log_pow (a : Ordinal.{0}) : logend (ω ^ a) = a := by
  have g := opow_logend_of_principal (isPrincipal_add_omega0_opow a) (opow_pos a omega0_pos).ne'
  exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).mp g.le)
    ((opow_le_opow_iff_right one_lt_omega0).mp g.ge)

include L M in
theorem lemma_3_14a (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) :
    iotaT Ω A (argD Ω α) = rhoOp A (muOp Ω A α) ∧
    lambdaOp Ω A α = rhoOp A (muOp Ω A α) + zetaDeg Ω α := by
  obtain ⟨x,k,z,_,h,b⟩ := mu_normal L M e t d
  rw [lambdaOp_of_eps d,b,rhoOp_eq z (mu_log_pow _),Nat.add_sub_cancel,e,h]
  exact ⟨rfl,rfl⟩

#print axioms muExt_oneInf
#print axioms lambdaExt_oneInf
#print axioms muOp_isPrincipal
#print axioms muOp_eq
#print axioms mu_normal
#print axioms omega_le_muOp
#print axioms one_lt_muOp
#print axioms mu_log_pow
#print axioms lemma_3_14a

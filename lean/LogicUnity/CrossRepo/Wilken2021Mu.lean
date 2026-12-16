import LogicUnity.CrossRepo.Wilken2021ChiBase
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.Wilken2021Trans
import LogicUnity.CrossRepo.Wilken2021MuLaws

/-! Recovering μ from λ; translation and invariance under changes of upper cardinals. -/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {Ω A B : ℕ → Ordinal.{0}} {α β x y : Ordinal.{0}} {n : ℕ}
variable (L : Ladder Ω) (M : Ladder A) (N : Ladder B)

include L M in
theorem muOp_from_lambda (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) :
    muOp Ω A α = ω ^ (lambdaOp Ω A α / α + ↑(chi A (limPart (lambdaOp Ω A α / α)))) := by
  obtain ⟨x,k,h,_,u,v⟩ := mu_normal L M e t d
  have l := (zetaDeg_le_argE α).trans_lt (argE_lt_self L t)
  rw [v,lambdaOp_of_eps d,u,Ordinal.mul_add_div _ ((M.pos 0).trans_eq e).ne',
    Ordinal.div_eq_zero_of_lt l, add_zero,(split_lim_nat k h).1,Nat.cast_add,add_assoc]

include L M N in
theorem lemma_3_8 (s : ∀ i, A (i+1) = Ω (i+1)) (hτ : ω ^ Ω 0 = Ω 0)
    (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) (l : A 0 < β) (h : β < alphaPlus Ω (A 0))
    (p : IsPrincipal (· + ·) β) (e : B 0 = β) : muOp Ω B β = muOp A B β := by
  obtain ⟨u,v⟩ := theta_trans L M s t d l h p
  have j := argD_trans L M s u v ((eps_of_argD_ne_zero L t d).2.trans l) l
  by_cases z : argD A β = 0
  · have i := iotaT_eq L N (e.trans_lt ((TLim_zero_iff_lt_oneInf L u.2.2.2).mp u.1)) (IT.zero N)
    have k := iotaT_eq M N (e.trans_lt ((TLim_zero_iff_lt_oneInf M v.2.2.2).mp v.1)) (IT.zero N)
    simp [muOp,j,z,limPart,i,k]
  rw [muOp_from_lambda L N e u (j.symm ▸ z),muOp_from_lambda M N e v z,
    lambdaOp_trans L M s hτ t d l h p N e]

include M N in
private theorem upperLe (e : A 0 = B 0) (b : BT A B n x y) (l : x < A 1) : x ≤ y := by
  induction x using WellFoundedLT.induction generalizing y n with
  | ind x ih =>
    by_contra! g
    have f := (TLim_zero_iff_lt_oneInf M l).mp (b.facts M N).1
    obtain ⟨_,z,t⟩ := BT.surj N M e.le ((TLim_zero_iff_lt_oneInf M (g.trans l)).mpr (g.trans f))
    have r := t.flip N M
    exact (ih y g r (g.trans l)).not_gt ((BT.lt_iff M N r b).mp g)

include M N in
theorem BT.eq_of_base_eq (e : A 0 = B 0) (b : BT A B n x y) (l : x < A 1) : x = y :=
  le_antisymm (upperLe M N e b l) (upperLe N M e.symm (b.flip M N) (((b.facts M N).2.2.1 1).mp l))

include L M N in
private theorem itUpper (e : A 0 = B 0) (hi : A 0 < oneInf Ω) (j : IT Ω A n x y) :
    ∃ i z k, IT Ω B i x z ∧ BT A B k y z := by
  have g := e.symm.trans_lt hi
  induction j with
  | par l => exact ⟨_,_,_,.par (l.trans_eq e),.par l (l.trans_eq e)⟩
  | add _ _ _ _ _ _ _ _ ih ik =>
    obtain ⟨_,_,_,u,v⟩ := ih
    obtain ⟨_,_,_,u',v'⟩ := ik
    obtain ⟨_,r⟩ := IT.add_dom L N g _ u u'
    obtain ⟨_,s⟩ := BT.add_dom M N _ v v'
    exact ⟨_,_,_,r,s⟩
  | theta d j ih =>
    obtain ⟨_,_,_,u,v⟩ := ih
    exact ⟨_,_,_,.theta d u,.theta (IT.dom L M hi j d) v⟩

include L M N in
theorem muOp_independent (e : A 0 = α) (f : B 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0) :
    muOp Ω A α = muOp Ω B α := by
  subst α
  have hi := (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1
  have ea := eps_of_argD_ne_zero L t d
  obtain ⟨_,_,j⟩ := IT.total L M hi t.2.2.1 (argD_mem_TRestr L t)
  obtain ⟨_,_,_,u,v⟩ := itUpper L M N f.symm hi j
  have h := iotaT_eq L M hi j
  have r := (iotaT_argD_bounds L M rfl t ea.2 d).2
  have w : lambdaOp Ω A (A 0) = lambdaOp Ω B (A 0) := by
    rw [lambdaOp_of_eps d,lambdaOp_of_eps d,h,iotaT_eq L N (f.trans_lt hi) u,
      v.eq_of_base_eq M N f.symm (h.symm.trans_lt r)]
  rw [muOp_from_lambda L M rfl t d,muOp_from_lambda L N f t d,← w]
  have lt : iotaT Ω A (argD Ω (A 0)) < oneInf A :=
    (TLim_zero_iff_lt_oneInf M r).mp (by rw [h]; exact (j.facts L M hi).2.1)
  obtain ⟨x,k,hx,_,b,_⟩ := mu_normal L M rfl t d
  have l := (zetaDeg_le_argE (A 0)).trans_lt (argE_lt_self L t)
  rw [lambdaOp_of_eps d,b,Ordinal.mul_add_div _ (M.pos 0).ne',Ordinal.div_eq_zero_of_lt l,
    add_zero,(split_lim_nat k hx).1]
  have xl : x < iotaT Ω A (argD Ω (A 0)) ∨ x = iotaT Ω A (argD Ω (A 0)) := by
    apply lt_or_eq_of_le
    rw [b]
    exact le_self_add.trans (le_mul_of_one_le_left bot_le (one_lt_of_opow_self ea.1).le)
  have p := xl.elim le_of_lt le_of_eq
  obtain ⟨_,_,a⟩ := BT.surj N M f.ge ((TLim_zero_iff_lt_oneInf M (p.trans_lt r)).mpr (p.trans_lt lt))
  have q := a.flip N M
  have c := q.chi_eq M N ea.1 (by rw [f]; exact ea.1)
  rw [← q.eq_of_base_eq M N f.symm (p.trans_lt r)] at c
  rw [c]

#print axioms muOp_from_lambda
#print axioms lemma_3_8
#print axioms BT.eq_of_base_eq
#print axioms muOp_independent

import LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

namespace LogicUnity.CrossRepo.Wilken2021W34LogMeasure
open Ordinal Order
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF (Normal hereditary_normal_form)

noncomputable section

def baseAtom (a : O) : Code := .theta a 0 (.hole 0)

theorem baseAtom_value {a : O} (h : IsE1 a) : val (baseAtom a)=a := by
  change thetaLim (baseΩ a) 0 0=a
  rw [thetaLim_zero (baseLadder h),baseΩ_zero]

theorem baseAtom_valid {a : O} (h : IsE1 a) : Valid (baseAtom a) :=
  ⟨h,(baseLadder h).pos 2,trivial⟩

theorem baseAtom_length (a : O) : termLength (baseAtom a)=1 := by simp [baseAtom,termLength,val]

private theorem base_log {a : O} (ae : IsEps a) : log ω a=a := by
  conv_lhs => rw [←show ω^a=a from ae,log_opow one_lt_omega0]

private theorem one_or_pos {a : O} (ha : IsE1 a) : 0<a := by
  rcases ha with rfl | h
  · exact zero_lt_one
  · exact zero_lt_one.trans (one_lt_of_eps h)

private theorem tail_absorb {a η : O} (h : EpsTail a η) : a+η=η := by
  obtain ⟨δ,n,p,l,rfl⟩ := h
  rw [←add_assoc,isPrincipal_add_iff_add_left_eq_self.1 (principal_of_eps p) _ l]

/-- For the quotient exponent strip the leading base in the ordinary branch,
but retain the extra successor in Wilken's epsilon-tail branch. -/
def quotientExponent (a η : O) : O := if EpsTail a η then η+1 else η

theorem pow_quotient_exponent {a η : O} (ha : IsE1 a) (hη : η<baseΩ a 1) :
    thetaLim (baseΩ a) 0 η = a * ω ^ quotientExponent a η := by
  have L := baseLadder ha
  rw [thetaLim_zero_eq_opow L η hη,baseΩ_zero]
  rcases ha with rfl | ae
  · rw [log_one_right, quotientExponent, one_mul]
    split
    · rename_i h
      exact congrArg ((ω : O)^·) (expoT_of_tail (by rwa [opow_zero]))
    · rename_i h
      rw [expoT_of_not_tail (by rwa [opow_zero]),zero_add]
  · rw [base_log ae,quotientExponent]
    split
    · rename_i h
      rw [expoT_of_tail (by rwa [show ω^a=a from ae])]
      have e : (ω : O)^a * ω^(η+1) = ω^(η+1) := by rw [←opow_add,←add_assoc,tail_absorb h]
      exact ((congrArg (fun u : O => u*ω^(η+1)) ae.symm).trans e).symm
    · rename_i h
      rw [expoT_of_not_tail (by rwa [show ω^a=a from ae]),opow_add,show ω^a=a from ae]

def expCode (a : O) (c : Code) : Code :=
  if EpsTail a (val c) then .sum c (baseAtom 1) else c

theorem expCode_data (a : O) {c : Code} (v : Valid c) (z : peak c=0) :
    Valid (expCode a c) ∧ peak (expCode a c)=0 ∧
      val (expCode a c)=quotientExponent a (val c) ∧
      termLength (expCode a c)≤termLength c+1 := by
  unfold expCode quotientExponent
  split
  · exact ⟨⟨v,baseAtom_valid (.inl rfl)⟩,by simp [peak,baseAtom,z],
      by simp [val,baseAtom_value (.inl rfl : IsE1 (1:O))],
      by simp [termLength,baseAtom_length]⟩
  · exact ⟨v,z,rfl,Nat.le_succ _⟩

/-- Both arguments in the non-epsilon logarithm clause have shorter valid
normal representatives over the same available bases. -/
theorem low_theta_logs {a : O} (ha : IsE1 a) {c : Code} (vc : Valid c) (zc : peak c=0)
    (c0 : val c≠0) (small : val c<baseΩ a 1) :
    let β := val (.theta a 0 c)
    ∃ l q : Code, Valid l ∧ Valid q ∧ peak l=0 ∧ peak q=0 ∧ Normal l ∧ Normal q ∧
      val l=log ω β ∧ val q=log ω (β/a) ∧
      termLength l≤termLength c+2 ∧ termLength q≤termLength c+1 ∧
      termLength l<termLength (.theta a 0 c) ∧ termLength q<termLength (.theta a 0 c) := by
  let β := val (.theta a 0 c)
  let e := quotientExponent a (val c)
  change ∃ l q : Code, _
  have x : β = a*ω^e := pow_quotient_exponent ha small
  have eq : log ω (β/a)=e := by
    rw [x,Ordinal.mul_div_cancel _ (one_or_pos ha).ne',log_opow one_lt_omega0]
  obtain ⟨v,z,r,s⟩ := expCode_data a vc zc
  obtain ⟨q,vq,zq,nq,rq,sq⟩ := hereditary_normal_form v z
  have qe : val q=log ω (β/a) := rq.trans (r.trans eq.symm)
  have qs : termLength q≤termLength c+1 := sq.trans s
  have size : termLength (.theta a 0 c)=termLength c+4 := by simp [termLength,c0]
  rcases ha with rfl | ae
  · have lq : val q=log ω β := by simpa using qe
    exact ⟨q,q,vq,vq,zq,zq,nq,nq,lq,qe,qs.trans (by omega),qs,by omega,by omega⟩
  · have logβ : log ω β=a+e := by
      have ee : β=ω^(a+e) := by rw [opow_add,show ω^a=a from ae]; exact x
      rw [ee,log_opow one_lt_omega0]
    have z' : peak (.sum (baseAtom a) q)=0 := by simp [peak,baseAtom,zq]
    have v' : Valid (.sum (baseAtom a) q) := ⟨baseAtom_valid (.inr ae),vq⟩
    obtain ⟨l,vl,zl,nl,rl,sl⟩ := hereditary_normal_form v' z'
    have leq : val l=log ω β := by
      rw [rl,val,baseAtom_value (.inr ae),qe,eq,logβ]
    have ls : termLength l≤termLength c+2 := by
      rw [termLength,baseAtom_length] at sl
      omega
    exact ⟨l,q,vl,vq,zl,zq,nl,nq,leq,qe,ls,qs,by omega,by omega⟩

/-- In a genuine non-epsilon principal term over the current base τ,
below τ^∞, the hypotheses of the low logarithm lemma follow from the
collapse bounds. This avoids assuming them as an extra case split. -/
theorem local_nonEps_log_measure {a : O} (ha : IsE1 a) (k : ℕ) {c : Code}
    (vc : Valid c) (zc : peak c=0) (dom : val c<thetaLimSup (baseΩ a) (k+1))
    (hlo : a < val (.theta a k c)) (hhi : val (.theta a k c)< infOp a)
    (neps : ¬ IsEps (val (.theta a k c))) :
    let β := val (.theta a k c)
    ∃ l q : Code, Valid l ∧ Valid q ∧ peak l=0 ∧ peak q=0 ∧ Normal l ∧ Normal q ∧
      val l=log ω β ∧ val q=log ω (β/a) ∧
      termLength l<termLength (.theta a k c) ∧ termLength q<termLength (.theta a k c) := by
  let L := baseLadder ha
  have k0 : k=0 := by
    by_contra z
    have h : baseΩ a 1 ≤ val (.theta a k c) :=
      (L.strictMono.monotone (by omega)).trans (Omega_le_thetaLim L k _)
    exact ((hhi.trans (infOp_lt_baseΩ_one ha)).not_ge h)
  subst k
  have c0 : val c≠0 := by
    intro z
    change a < thetaLim (baseΩ a) 0 (val c) at hlo
    rw [z,thetaLim_zero L,baseΩ_zero] at hlo
    exact (lt_irrefl _) hlo
  have small : val c<baseΩ a 1 := by
    by_contra h
    exact neps ((thetaLim_epsilon_iff L dom).2 (le_of_not_gt h)).1
  obtain ⟨l,q,vl,vq,zl,zq,nl,nq,el,eq,_,_,sl,sq⟩ := low_theta_logs ha vc zc c0 small
  exact ⟨l,q,vl,vq,zl,zq,nl,nq,el,eq,sl,sq⟩

theorem epsilon_tail_required : thetaLim (baseΩ (1:O)) 0 ε₀ = ε₀ * ω := by
  have h1 : IsE1 (1:O) := .inl rfl
  have small : (ε₀ : O) < baseΩ 1 1 :=
    (LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf 0 zero_le).trans (infOp_lt_baseΩ_one h1)
  have tail : EpsTail 1 (ε₀ : O) :=
    ⟨ε₀,0,omega0_opow_epsilon 0,one_lt_omega0.trans (omega0_lt_epsilon 0),by simp⟩
  rw [pow_quotient_exponent h1 small,one_mul,quotientExponent,if_pos tail,opow_add,omega0_opow_epsilon,opow_one]

end
end LogicUnity.CrossRepo.Wilken2021W34LogMeasure

#print axioms LogicUnity.CrossRepo.Wilken2021W34LogMeasure.pow_quotient_exponent
#print axioms LogicUnity.CrossRepo.Wilken2021W34LogMeasure.expCode_data
#print axioms LogicUnity.CrossRepo.Wilken2021W34LogMeasure.low_theta_logs
#print axioms LogicUnity.CrossRepo.Wilken2021W34LogMeasure.local_nonEps_log_measure
#print axioms LogicUnity.CrossRepo.Wilken2021W34LogMeasure.epsilon_tail_required

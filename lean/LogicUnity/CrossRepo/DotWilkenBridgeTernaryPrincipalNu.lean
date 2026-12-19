import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNu
import LogicUnity.CrossRepo.Wilken2021Thm336Case2

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryPrincipalNu
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed finite_ternary_arg
  finite_ternary_wilken_mu)
open DotWilkenBridgeTernaryNu (ternary_ts_base)
open DotWilkenBridgeHighStarts DotWilkenHeight
open Wilken2021W26PrincipalComponents hiding O
open Wilken2021W37FullLocalNu hiding O
open Wilken2021W54TrackingEvaluation
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnTernaryVeblen (sec_lt_phiOmega00)

private theorem factor_le_prod {l : List O} (h : InMNF l) {x : O} (m : x∈l) :
    x≤l.prod := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    have R : InMNF l := ⟨(List.pairwise_cons.1 h.1).2,
      fun z hz=>h.2 z (List.mem_cons_of_mem _ hz)⟩
    rw [List.prod_cons]
    rcases List.mem_cons.1 m with rfl|M
    · exact Ordinal.le_mul_left _ (mnf_prod_principal R).2.bot_lt
    · have yp : 1≤y := (Order.one_le_iff_pos.2 (h.2 y (by simp)).2.2.bot_lt)
      have T : l.prod≤y*l.prod := by
        simpa only [one_mul] using mul_le_mul_left yp l.prod
      exact (ih R M).trans T

private theorem a_pow_limit (a : O) (e : IsEps a) :
    (ω:O)^(a*ω)=a^ω := (opow_mul _ _ _).trans (congrArg (·^ω) e)

/-- Every additive-principal ν address in the finite-anchor arithmetic
domain uses the same explicit tracking pair, even above the first cycle. -/
theorem ternary_principal_tracking (n : ℕ) {b : O} (p : IsAddPrincipal b)
    (b1 : 1<b) (B : b≤muBase 1 (α n)) :
    tsBase 1 ((α n)*b)=[α n,b] := by
  let a := α n
  have e := finite_ternary_fixed n
  have a1 := one_lt_of_eps e
  have ai : a < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have bound : muBase 1 a < a^ω := by
    rw [finite_ternary_wilken_mu n]
    have hp : 0<a^((n+1:ℕ):O) := opow_pos _ (zero_lt_one.trans a1)
    have T : a^((n+1:ℕ):O)*ω ≤ a^((n+1:ℕ):O)*a :=
      (mul_le_mul_iff_right₀ hp).2 (omega0_le_of_opow_self e)
    exact T.trans_lt (by
      rw [←opow_add_one,←Nat.cast_succ]
      exact (opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 _))
  let g := mnfFactors b
  have gp : g.prod=b := mnf_prod p
  have gn : g≠[] := by
    intro h
    rw [h,List.prod_nil] at gp
    exact b1.ne gp
  have G : ∀ y∈g, y≤a := by
    intro y h
    by_contra! edge
    have P := (mnf_normal b).2 y h
    have F := mult_ge_powOmega e P.1 edge
    have Y := factor_le_prod (mnf_normal b) h
    exact (B.trans_lt bound).not_ge (F.trans (Y.trans_eq gp))
  have C := case2_join_base (.inl rfl : IsE1 (1:O))
    (epsP₁₉ e) a1 ai (c:=[]) (ternary_ts_base n) e a1 a1 ai
    g gn (mnf_normal b) G (gp ▸ B)
  simpa only [gp,ternary_ts_base n,List.cons_append,List.nil_append] using C

theorem ternary_arith_principal_nu_full_domain (n : ℕ) {b : O} (p : IsAddPrincipal b)
    (b1 : 1<b) (B : b≤muBase 1 (α n)) :
    coreOps.nu [α n] b=(α n)*b := by
  let a := α n
  have e := finite_ternary_fixed n
  have a1 := one_lt_of_eps e
  have ai : a < infOp 1 := by rw [infOp_one]; exact (finite_ternary_arg n).2
  have U := (evalMuBounds (.inl rfl : IsE1 (1:O)) e a1 ai).2
  have bi := (B.trans_lt U).trans_eq (infOp_eq_of_mem_Ico (.inl rfl) (.inr e) a1.le ai)
  have L : a*b < infOp 1 := (epsMult₁₉ (opow_infOp (.inl rfl))).1 ai bi
  have Z := upsilonSeg_eq_zero_iff.2 (L.trans_eq upsilon_one.symm)
  have E : tsExt (a*b)=tsBase 1 (a*b) := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base Z (Or.inl rfl)
  have C := (nu_fiber (r:=[a]) (b:=b) (eval_mul_principal (epsP₁₉ e) p)).1
    (E.trans (ternary_principal_tracking n p b1 B))
  have legal : (stackOf [a]).Legal := ⟨trivial,e,a1,ai,ai.le,ai.le⟩
  have S : CoreNuScope [a] b := ⟨by simp,legal,B⟩
  change (if CoreNuScope [a] b then fullNu [a] a (fun x => (corePair [a] x).1)
    (fun x => (corePair [a] x).2) b else 0)=a*b
  rw [if_pos S,fullNu_principal _ _ _ _ p b1]
  exact C.2.symm

theorem ternary_native_arith_principal_nu_common_domain {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) {b : O} (p : IsAddPrincipal b) (b1 : 1<b)
    (W : b≤muBase 1 (α n)) (N : b≤muVal R (α n)) :
    nuVal R (α n) b=(α n)*b ∧ coreOps.nu [α n] b=(α n)*b := by
  let a := α n
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aA := lt.trans (nativeChainIndex_lt_A 1)
  have e := finite_ternary_fixed n
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR lt.le e
  have a1 := one_lt_of_eps e
  have q := opow_logend_of_principal p.1 p.2
  have bp : 0<logend b := (opow_lt_opow_iff_right one_lt_omega0).1 (by rwa [opow_zero,q])
  have J : muBase 1 a < a^ω := by
    rw [finite_ternary_wilken_mu n]
    have hp := opow_pos ((n+1:ℕ):O) (zero_lt_one.trans a1)
    exact ((mul_le_mul_iff_right₀ hp).2 (omega0_le_of_opow_self e)).trans_lt (by
      rw [←opow_add_one,←Nat.cast_succ]
      exact (opow_lt_opow_iff_right a1).2 (natCast_lt_omega0 _))
  have E : logend b<a*ω := (opow_lt_opow_iff_right one_lt_omega0).1
    (q.trans_lt ((W.trans_lt J).trans_eq (a_pow_limit a e).symm))
  have T := nuVal_power_exact_through_first_cycles hR aA e E.le bp (q.trans_le N)
  rw [q,K] at T
  exact ⟨T,ternary_arith_principal_nu_full_domain n p b1 W⟩

set_option pp.fullNames true in
#print axioms ternary_principal_tracking
set_option pp.fullNames true in
#print axioms ternary_arith_principal_nu_full_domain
set_option pp.fullNames true in
#print axioms ternary_native_arith_principal_nu_common_domain

end LogicUnity.CrossRepo.DotWilkenBridgeTernaryPrincipalNu

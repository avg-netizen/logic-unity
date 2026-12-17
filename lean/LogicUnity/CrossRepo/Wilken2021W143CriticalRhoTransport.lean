import LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection

namespace LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
noncomputable section

theorem base_le_of_chi {a x : O} (h : chi (baseΩ a) x=1) : a ≤ x := by
  apply le_of_not_gt
  intro bad
  have v : chi (baseΩ a) x=0 := chi_of_lt (bad.trans_eq (baseΩ_zero a).symm)
  exact zero_ne_one (v.symm.trans h)

theorem chi_principal_logend {a b : O} (e : IsEps a) (P : IsAddPrincipal b)
    (h : b < infOp a) :
    chi (baseΩ a) (logend b)=chi (baseΩ a) b :=
  lemma_3_5a_logend (baseLadder (.inr e)) ((baseΩ_zero a).symm ▸ e) P.1 P.2
    (h.trans (oneInf_lt (baseLadder (.inr e))))

theorem chi_one_limit_part {a d : O} (e : IsEps a) (h : chi (baseΩ a) d=1) :
    d % ω=0 ∧ limPart d=d := by
  let L := baseLadder (.inr e)
  have d0 : d % ω=0 := by
    by_contra n
    have small : d % ω < baseΩ a 0 := by
      rw [baseΩ_zero]
      have E₀ : ω ≤ a := by
        calc
          ω = ω^(1:O) := (opow_one _).symm
          _ ≤ ω^a := opow_le_opow_right omega0_pos (one_lt_of_eps e).le
          _ = a := e
      exact (mod_lt d omega0_ne_zero).trans_le E₀
    have v := chi_add L (limPart d) n
    rw [limPart_add_mod,chi_of_lt small,h] at v
    exact one_ne_zero v
  have E := limPart_add_mod d
  rw [d0,add_zero] at E
  exact ⟨d0,E⟩

theorem critical_mul_endpoint {a d : O} (e : IsEps a) (n : d ≠ 0)
    (inside : d < infOp a) (h : chi (baseΩ a) d=1) :
    a < tEnd (a*d) ∧ chi (baseΩ a) (tEnd (a*d))=1 := by
  let L := baseLadder (.inr e)
  let Ω := baseΩ a
  let c := tEnd d
  have cp : IsAddPrincipal c := tEnd_spec n
  have ci : c < infOp a := (tEnd_le n).trans_lt inside
  have cχ : chi Ω c=1 := (chi_tEnd L n).symm.trans h
  have ca : a ≤ c := base_le_of_chi cχ
  let k := logend c
  have cE : ω^k=c := opow_logend_of_principal cp.1 cp.2
  have kl : k < Ω 1 := ((logend_le_self c).trans_lt ci).trans (oneInf_lt L)
  have kχ : chi Ω k=1 := (chi_principal_logend e cp ci).trans cχ
  have ka : a ≤ k := base_le_of_chi kχ
  have k0 : k≠0 := ((epsP₁₉ e).2.bot_lt.trans_le ka).ne'
  have ao : a < Ω 1 := (lt_infOp (.inr e)).trans (oneInf_lt L)
  have ak : a+k < Ω 1 := L.principal 1 ao kl
  have ae : ω^(Ω 0)=Ω 0 := by change ω^(baseΩ a 0)=baseΩ a 0; rwa [baseΩ_zero]
  have prod : a*c=ω^(a+k) := by conv_lhs => rw [← cE,← show ω^a=a from e,← opow_add]
  have prodP : IsAddPrincipal (a*c) :=
    ⟨prod ▸ isPrincipal_add_omega0_opow _,(mul_pos (epsP₁₉ e).2.bot_lt cp.2.bot_lt).ne'⟩
  have splitD : (lastSplit d).1+c=d := (lastSplit_spec n).1.symm
  have last : tEnd (a*d)=a*c := by
    rw [← splitD,mul_add,tEnd_add _ prodP.2,tEnd_of_principal prodP.1 prodP.2]
  have gt : a < a*c := by
    calc
      a = a*1 := (mul_one a).symm
      _ < a*c := (mul_lt_mul_iff_of_pos_left (epsP₁₉ e).2.bot_lt).2 ((one_lt_of_eps e).trans_le ca)
  rw [last]
  refine ⟨gt,?_⟩
  change chi Ω (a*c)=1
  rw [prod,lemma_3_5a_opow L ae ak,chi_add L a k0,kχ]

theorem critical_rho_transport {a b : O} (e : IsEps a) (P : IsAddPrincipal b)
    (I : b < infOp a) (H : chiExt (baseΩ a) b=1) :
    let r := rhoExt (baseΩ a) b
    a < tEnd r ∧ tEnd r < infOp a ∧ chiExt (baseΩ a) (tEnd r)=1 := by
  let d := logend b
  have bχ : chi (baseΩ a) b=1 := (chiExt_of_ne I.ne).symm.trans H
  have dχ : chi (baseΩ a) d=1 := (chi_principal_logend e P I).trans bχ
  have dI : d < infOp a := (logend_le_self b).trans_lt I
  have d0 : d ≠ 0 := ((epsP₁₉ e).2.bot_lt.trans_le (base_le_of_chi dχ)).ne'
  obtain ⟨rem,lim⟩ := chi_one_limit_part e dχ
  have rho : rhoExt (baseΩ a) b=a*d := by
    rw [rhoExt_of_ne I.ne,rhoOp,baseΩ_zero,show logend b=d by rfl,rem,Ordinal.zero_sub,add_zero,lim]
  obtain ⟨gt,flag⟩ := critical_mul_endpoint e d0 dI dχ
  have rr : a*d < infOp a := (epsMult₁₉ (opow_infOp (.inr e))).1 (lt_infOp (.inr e)) dI
  have ri := (tEnd_le (mul_pos (epsP₁₉ e).2.bot_lt d0.bot_lt).ne').trans_lt rr
  rw [rho]
  exact ⟨gt,ri,(chiExt_of_ne ri.ne).trans flag⟩

theorem critical_rho_entry {w : ℕ} {a b : O} (W : 1 < w) (e : IsEps a) (P : IsAddPrincipal b)
    (I : b < infOp a) (H : chiExt (baseΩ a) b=1)
    (low : b < segmentMu a) (notNu : ¬(a < b ∧ IsEps b)) :
    choose w a b=some (.kappa (rhoExt (baseΩ a) b)) ∧
      a < tEnd (rhoExt (baseΩ a) b) ∧ chiExt (baseΩ a) (tEnd (rhoExt (baseΩ a) b))=1 := by
  have bχ : chi (baseΩ a) b=1 := (chiExt_of_ne I.ne).symm.trans H
  have b1 := ((one_lt_of_eps e).trans_le (base_le_of_chi bχ)).ne'
  have root : ¬(a < b ∧ b∈range upsilon) := by
    rintro ⟨h,i,eq⟩
    rw [← eq] at h I
    exact I.not_ge (infinity_below_root (.inr e) h)
  refine ⟨?_,(critical_rho_transport e P I H).1,(critical_rho_transport e P I H).2.2⟩
  unfold choose
  rw [if_neg root,if_neg (by omega),if_neg b1,if_neg notNu,if_pos low]
end
end LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
#print axioms chi_one_limit_part
#print axioms critical_rho_transport
#print axioms critical_rho_entry

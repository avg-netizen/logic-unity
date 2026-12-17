import LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
import LogicUnity.CrossRepo.Wilken2021MuBaseComm

namespace LogicUnity.CrossRepo.Wilken2021W144CompressedCriticalChi
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa (segmentLambda)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (log_notzero)
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
noncomputable section

theorem critical_lambda_endpoint {t a : O} (te : IsEps t) (ae : IsEps a)
    (up : t < a) (inside : a < infOp t) (flag : chiExt (baseΩ t) a=1) :
    let y := lambdaOp (baseΩ t) (baseΩ a) a
    t ≤ tEnd y ∧ tEnd y ≠ a ∧ tEnd y < infOp t ∧ chiExt (baseΩ t) (tEnd y)=1 := by
  let Ω := baseΩ t
  let A := baseΩ a
  let L := baseLadder (.inr te)
  let M := baseLadder (.inr ae)
  let y := lambdaOp Ω A a
  have T := evalTheta (.inr te) (epsP₁₉ ae) up.le inside
  have D := epsilon_delta_ne_zero (.inr te) ae up T
  have hχ : chi Ω a=1 := (chiExt_of_ne inside.ne).symm.trans flag
  have F := infOp_eq_of_mem_Ico (.inr te) (.inr ae) up.le inside
  have yi : y < infOp t := (lambda_in_segment (.inr te) ae up inside).trans_eq F
  have ch : chi Ω y=1 := (lemma_3_5a_lambda L ((baseΩ_zero t).symm ▸ te) M (baseΩ_zero a) T
      (by rwa [baseΩ_zero])).trans hχ
  have zeroχ : chi Ω 0=0 := chi_of_lt (L.pos 0)
  have nz : y ≠ 0 := fun z => by rw [z,zeroχ] at ch; exact zero_ne_one ch
  have zi := (tEnd_le nz).trans_lt yi
  have Z := (chi_tEnd L nz).symm.trans ch
  change t ≤ tEnd y ∧ tEnd y ≠ a ∧ tEnd y < infOp t ∧ chiExt Ω (tEnd y)=1
  refine ⟨base_le_of_chi Z,?_,zi,(chiExt_of_ne zi.ne).trans Z⟩
  by_cases z : zetaDeg Ω a=0
  · intro Y
    have c : chi A (tEnd y)=1 := by
      rw [Y]
      simpa only [A,baseΩ_zero] using (chi_Omega0 (Ω := A))
    have C := (chi_tEnd M nz).trans c
    have eq : y=iotaT Ω A (argD Ω a) := by
      unfold y
      rw [lambdaOp_of_eps D,z,add_zero]
    have D0 : argD Ω (A 0) ≠ 0 := by change argD (baseΩ t) (baseΩ a 0) ≠ 0; rwa [baseΩ_zero]
    have TT : IsTheta0 Ω (A 0) := by simpa only [A,baseΩ_zero] using T
    have ar : TRestr Ω (A 0) (argD Ω a) := by
      simpa only [A,baseΩ_zero] using argD_mem_TRestr L T
    have zχ := lemma_3_5b L M TT D0 ar (eq ▸ C)
    have ta : Ω 0 < a := by change baseΩ t 0 < a; rwa [baseΩ_zero]
    have r := chi_of_isTheta0 L T ta
    rw [if_pos z,zχ] at r
    exact zero_ne_one (r.symm.trans hχ)
  · have eq : tEnd y=tEnd (zetaDeg Ω a) := by
      unfold y
      rw [lambdaOp_of_eps D,tEnd_add _ z]
    exact (eq.trans_lt ((tEnd_le z).trans_lt ((zetaDeg_le_argE _).trans_lt (argE_lt_self L T)))).ne

theorem active_lambda_endpoint {C : Block} (s : State C) (te : IsEps s.stack.base)
    (ae : IsEps s.x) (up : s.stack.base < s.x)
    (flag : chiExt (baseΩ s.stack.base) s.x=1) :
    let y := segmentLambda s.x
    s.stack.base ≤ tEnd y ∧ tEnd y ≠ s.x ∧ tEnd y < infOp s.stack.base ∧
      chiExt (baseΩ s.stack.base) (tEnd y)=1 := by
  rw [(mu_data s ae up).2.1]
  exact critical_lambda_endpoint te ae up s.inside flag

theorem critical_quotient_log {t a b : O} (te : IsEps t) (A : IsAddPrincipal a)
    (B : IsAddPrincipal b) (ne : ¬ IsEps b) (up : a < b) (inside : b < infOp t) (F : chiExt (baseΩ t) b=1) :
    let z := tEnd (log ω (b/a))
    t ≤ z ∧ z < b ∧ chiExt (baseΩ t) z=1 := by
  let Ω := baseΩ t
  let L := baseLadder (.inr te)
  let q := b/a
  let d := log ω q
  have pe := principal_quotient A B up
  have pr : IsAddPrincipal q := pe.2.1
  have z0 : d ≠ 0 := log_notzero A B up
  have bχ : chi Ω b=1 := (chiExt_of_ne inside.ne).symm.trans F
  have bI : b < Ω 1 := inside.trans (oneInf_lt L)
  have ae : ω^(Ω 0)=Ω 0 := by change ω^(baseΩ t 0)=baseΩ t 0; rwa [baseΩ_zero]
  have qχ : chi Ω q=1 := (lemma_3_5a_div L ae B.1 A.1 A.2 up bI).trans bχ
  have ei : q < infOp t := pe.2.2.2.trans_lt inside
  have de : logend q=d := by
    rw [logend,if_neg pr.2]
    change log ω (tEnd q)=_
    rw [tEnd_of_principal pr.1 pr.2]
  have dχ := (chi_principal_logend te pr ei).trans qχ
  rw [de] at dχ
  have zχ := (chi_tEnd L z0).symm.trans dχ
  have blog : log ω b < b := by
    have E := opow_logend_of_principal B.1 B.2
    rw [logend,if_neg B.2] at E
    change ω^(log ω (tEnd b))=b at E
    rw [tEnd_of_principal B.1 B.2] at E
    exact (log_le_self _ _).lt_of_ne (fun h => ne (by rwa [h] at E))
  have nd : d < b := (log_mono_right _ pe.2.2.2).trans_lt blog
  have zb := (tEnd_le z0).trans_lt nd
  exact ⟨base_le_of_chi zχ,zb,(chiExt_of_ne (zb.trans inside).ne).trans zχ⟩

end
end LogicUnity.CrossRepo.Wilken2021W144CompressedCriticalChi
open LogicUnity.CrossRepo.Wilken2021W144CompressedCriticalChi
#print axioms critical_lambda_endpoint
#print axioms active_lambda_endpoint
#print axioms critical_quotient_log

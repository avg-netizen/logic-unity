import LogicUnity.CrossRepo.Wilken2021W149LambdaCriticalFlags
namespace LogicUnity.CrossRepo.Wilken2021W150QuotientCriticalFlags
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

theorem quotient_flags {t a b : O} (te : IsEps t) (A : IsAddPrincipal a)
    (B : IsAddPrincipal b) (ne : ¬ IsEps b) (up : a < b) (inside : b < infOp t) :
    let z := tEnd (log ω (b/a))
    log ω (b/a) ≠ 0 ∧ z < b ∧ chiExt (baseΩ t) z=chiExt (baseΩ t) b := by
  let Ω := baseΩ t
  let L := baseLadder (.inr te)
  let q := b/a
  let d := log ω q
  have pe := principal_quotient A B up
  have pr : IsAddPrincipal q := pe.2.1
  have z0 : d ≠ 0 := log_notzero A B up
  have bI : b < Ω 1 := inside.trans (oneInf_lt L)
  have ae : ω^(Ω 0)=Ω 0 := by change ω^(baseΩ t 0)=baseΩ t 0; rwa [baseΩ_zero]
  have qχ : chi Ω q=chi Ω b := lemma_3_5a_div L ae B.1 A.1 A.2 up bI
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
  exact ⟨z0,zb,(chiExt_of_ne (zb.trans inside).ne).trans (zχ.trans (chiExt_of_ne inside.ne).symm)⟩


#print axioms quotient_flags
end
end LogicUnity.CrossRepo.Wilken2021W150QuotientCriticalFlags

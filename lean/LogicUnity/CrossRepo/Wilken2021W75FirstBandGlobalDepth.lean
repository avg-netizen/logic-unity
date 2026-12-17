import LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure
import LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
import LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa

namespace LogicUnity.CrossRepo.Wilken2021W75FirstBandGlobalDepth
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
open LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa (local_finite_multiples)
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
open LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
open LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit
open LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (nuPrincipal kappaPrincipal)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu agrees_first_mu)
open LogicUnity.CrossRepo.Wilken2021W29FirstLocalNu (firstLocalNu_omega)

theorem local_low_tail {i q : O} (hi : i < F) (hq : q < ε_ i)
    (s : State) (st : s.stack=.push .unit (ε_ i)) (sx : s.x=ε_ i+q) :
    kappaDepth s =
      (ε_ i+(global q (hq.trans (epsilon_band_data hi).2.1)).1,
        (global q (hq.trans (epsilon_band_data hi).2.1)).2) := by
  let a := ε_ i
  have ap : IsEps a := omega0_opow_epsilon i
  have pos : 0 < a := (epsP₁₉ ap).2.bot_lt
  have ain := (epsilon_band_data hi).2.1
  by_cases z : q=0
  · subst q
    rw [global_zero]
    simpa using local_finite_multiples ap (eval_full_band_singleton hi) 1 s st (by simpa using sx)
  have ax : a < s.x := by rw [sx]; change a < a+q; simpa using (add_lt_add_iff_left a).2 (pos_iff_ne_zero.2 z)
  have nz := (pos.trans ax).ne'
  have np : ¬ IsAddPrincipal s.x := by
    intro h
    exact (lt_irrefl _) (sx ▸ h.1 ax (hq.trans ax))
  let C := chosenCut s nz np
  have ha : ω^a=a := ap
  have logx : log ω s.x=a := by
    apply (log_eq_iff one_lt_omega0 nz _).2
    refine ⟨ha.symm ▸ ax.le,?_⟩
    rw [sx,opow_add,ha,opow_one]
    have ht : (2:O)<ω := natCast_lt_omega0 2
    have bd := (mul_lt_mul_iff_of_pos_left pos).2 ht
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one] at bd
    exact ((add_lt_add_iff_left a).2 hq).trans bd
  have ⟨g,d⟩ : C.g=a ∧ C.d=q := by
    have ⟨gg,dd⟩ := intrinsic_additive_cut s nz np
    rw [logx,ha] at gg dd
    exact ⟨gg,dd.trans (by rw [sx,Ordinal.add_sub_cancel])⟩
  let G := s.cut C.g C.gle
  let T := s.cut C.d C.dle
  let U : State := ⟨.unit,q,trivial,(hq.trans ain).le,hq.trans ain⟩
  have Gp : kappaDepth G=(a,0) :=
    by
      have gx : G.x=a := g
      simpa using local_finite_multiples ap (eval_full_band_singleton hi) 1 G st (by simpa using gx)
  have Tp : kappaDepth T=global q (hq.trans ain) := erase_above q T U a d rfl st hq
  rw [kappaDepth_sum s nz np]
  change ((kappaDepth G).total+(kappaDepth T).1,(kappaDepth T).2)=_
  rw [Gp,Tp]
  simp [Pair.total,a]

private theorem nu_omega {i : O} (hi : i < F) : nuPrincipal [ε_ i] ω=ε_ i*ω := by
  have w : (ω:O)≤ε_ i := (omega0_lt_epsilon i).le
  have e := nu_full_band hi (fun _ => 0) (fun _ => 0) rfl rfl (b := ω) le_rfl
  rw [agrees_first_mu _ _ (.inr (omega0_opow_epsilon i)) w _ _ le_rfl,firstLocalNu_omega] at e
  simpa using e

theorem global_epsilon_first_band {i : O} (hi : i < F) :
    let Q := global (logend i) ((logend_le_self i).trans_lt ((first_band_index_lt hi).trans (epsilon_band_data hi).2.1))
    global (ε_ i) (epsilon_band_data hi).2.1 = (ε_ i, ε_ i*ω + (ε_ i+Q.1+Q.2)) := by
  let a := ε_ i
  have ai := (epsilon_band_data hi).2.1
  let S : State := ⟨.unit,a,trivial,ai.le,ai⟩
  have e : IsEps S.x := omega0_opow_epsilon i
  have l : S.stack.base < S.x := one_lt_of_eps e
  let T := (epsilonCall S e l).dst
  have st : T.stack=.push .unit a := (epsilonCall_shape S e l).1
  have tx : T.x=a+logend i :=
    (epsilonCall_shape S e l).2.trans (by rw [show baseΩ S.stack.base=stdΩ from baseΩ_one]; exact lambda_full_band_exact hi)
  have lp := local_low_tail hi ((logend_le_self i).trans_lt (first_band_index_lt hi)) T st tx
  change kappaDepth S=_
  rw [kappaDepth_epsilon S e l]
  change (kappaPrincipal a,nuPrincipal [a] (muBase 1 a)+(kappaDepth T).total)=_
  rw [kappa_full_band hi,mu_full_band hi,nu_omega hi,lp]

end LogicUnity.CrossRepo.Wilken2021W75FirstBandGlobalDepth
open LogicUnity.CrossRepo.Wilken2021W75FirstBandGlobalDepth
#print axioms local_low_tail
#print axioms global_epsilon_first_band

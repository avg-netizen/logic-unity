import LogicUnity.CrossRepo.Wilken2021W94FirstBandGridTermination

namespace LogicUnity.CrossRepo.Wilken2021W95SmallMuMaximalEpisode
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture (D w2 mu_D D_eps D_inside omega2_below_D)
open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand (D_eq_phi20 D_epsilon_fixed)
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand (F mu_full_band)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
noncomputable section

private theorem eps_no_root {a : O} (e : IsEps a) (i : a < infOp 1) : a∉range upsilon := by
  rintro ⟨j,rfl⟩
  have nz : j≠0 := fun h => (epsP₁₉ e).2 (by simp [h,upsilon_zero])
  exact (i.trans_eq upsilon_one.symm).not_ge (upsilon_strictMono.monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 nz)))

private theorem rho_positive {a b : O} (ae : IsEps a) (bp : IsAddPrincipal b) (b1 : 1<b) :
    0 < rhoOp (baseΩ a) b := by
  have Q : 0 < logend b := by
    have e := opow_logend_of_principal bp.1 bp.2
    have ne : logend b≠0 := by
      intro h
      rw [h,opow_zero] at e
      exact b1.ne' e.symm
    exact pos_iff_ne_zero.2 ne
  unfold rhoOp
  rw [baseΩ_zero]
  apply mul_pos (epsP₁₉ ae).2.bot_lt
  by_cases z : limPart (logend b)=0
  · have chi0 : chi (baseΩ a) 0=0 := chi_of_lt ((baseLadder (.inr ae)).pos 0)
    simp only [z,chi0,Nat.cast_zero,Ordinal.sub_zero,zero_add]
    have h := limPart_add_mod (logend b)
    rw [z,zero_add] at h
    exact Q.trans_eq h.symm
  · exact (pos_iff_ne_zero.2 z).trans_le le_self_add

theorem core_mu_lt_square_episode {a b : O} (ae : IsEps a) (ai : a < infOp 1)
    (small : segmentMu a < a) (bp : IsAddPrincipal b) (b1 : 1<b) (bμ : b ≤ segmentMu a) :
    ∃ x, choose 2 a b=some (.kappa x) ∧ 0 < x ∧ x < a*a := by
  have a1 := one_lt_of_eps ae
  have h1 : IsE1 (1:O) := .inl rfl
  let L := baseLadder h1
  let A := baseLadder (.inr ae)
  have T := evalTheta h1 (epsP₁₉ ae) a1.le ai
  have d := epsilon_delta_ne_zero h1 ae a1 T
  have μ := segmentMu_one_of a1 ai
  have lam := segmentLambda_core ai
  have ls := (lemma_3_14c L A (baseΩ_zero a) T d).1 (by rw [μ] at small; exact small)
  have BA : b < a := bμ.trans_lt small
  have H : (a < b ∧ b∈range upsilon)=False := propext ⟨fun h => BA.not_gt h.1,False.elim⟩
  by_cases h : b < segmentMu a
  · have inside := (μ ▸ h).trans ((lemma_3_7_bounds L A (baseΩ_zero a) T d).2)
    refine ⟨rhoExt (baseΩ a) b,?_,?_,?_⟩
    · simp [choose,BA.not_gt,b1.ne',h]
    · rw [rhoExt_of_ne inside.ne]
      exact rho_positive ae bp b1
    · rw [rhoExt_of_ne inside.ne]
      exact ((lemma_3_14b L A (baseΩ_zero a) T d).1 _ (by rw [μ] at bμ; exact bμ)).trans_lt ls.2
  · refine ⟨segmentLambda a,by simp [choose,BA.not_gt,b1.ne',h],?_,?_⟩
    · exact (epsP₁₉ ae).2.bot_lt.trans_le (ls.1.trans_eq lam.symm)
    · exact lam.trans_lt ls.2

theorem after_episode_log {a y : O} (ae : IsEps a) (yp : IsAddPrincipal y)
    (lo : a < y) (hi : y < a*a) (ai : y < infOp 1) :
    choose 1 a y=some (.kappa (log ω (y/a))) ∧ 0 < log ω (y/a) ∧ log ω (y/a)  < a := by
  have ap := epsP₁₉ ae
  obtain ⟨eq,qp,q1,_⟩ := principal_quotient ap yp lo
  have uq : y/a < a := (mul_lt_mul_iff_of_pos_left ap.2.bot_lt).1 (eq.trans_lt hi)
  obtain ⟨e,h⟩ := principal_eq_opow qp.1 qp.2
  have e0 : 0 < e := by
    by_contra! L
    have le : e=0 := le_antisymm L zero_le
    rw [le,opow_zero] at h
    exact q1.ne' h.symm
  have yn : ¬ IsEps y := fun e => hi.not_ge ((epsMult₁₉ e).1 lo lo).le
  refine ⟨?_,by rwa [← h,log_opow one_lt_omega0],(log_le_self _ _).trans_lt uq⟩
  have nr : y∉range upsilon := by
    rintro ⟨i,rfl⟩
    have nz : i≠0 := fun e => yp.2 (by simp [e,upsilon_zero])
    exact yn (upsilon_eps i nz)
  simp [choose,lo,lo.ne,yn,nr]

theorem square_band_small_mu {a : O} (ae : IsEps a) (bound : a < F*F) :
    a < infOp 1 ∧ segmentMu a < a := by
  have fe : IsEps F := by change IsEps (veblen 2 0); rw [← D_eq_phi20]; exact D_eps
  have fi : F < infOp 1 := by change veblen 2 0 < infOp 1; rw [← D_eq_phi20]; exact D_inside
  have le : a ≤ F := le_of_not_gt (fun h => bound.not_ge ((epsMult₁₉ ae).1 h h).le)
  have ai := le.trans_lt fi
  refine ⟨ai,?_⟩
  rw [segmentMu_one_of (one_lt_of_eps ae) ai]
  rcases le.eq_or_lt with eq|lt
  · rw [eq,show F=D from D_eq_phi20.symm,mu_D]
    exact omega2_below_D
  · have A : a∈range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro j hj
      rw [Order.lt_one_iff.mp hj,veblen_zero_apply]
      exact ae
    obtain ⟨i,rfl⟩ := A
    have Fix : ε_ F=F := by change ε_ (veblen 2 0)=veblen 2 0; rw [← D_eq_phi20]; exact D_epsilon_fixed
    have h := (veblen_right_strictMono 1).lt_iff_lt.1 (lt.trans_eq Fix.symm)
    rw [mu_full_band h]
    exact omega0_lt_epsilon i

theorem square_band_inside : F*F < infOp 1 := by
  have fi : F < infOp 1 := by change veblen 2 0 < infOp 1; rw [← D_eq_phi20]; exact D_inside
  exact (epsMult₁₉ (opow_infOp (.inl rfl))).1 fi fi

end
end LogicUnity.CrossRepo.Wilken2021W95SmallMuMaximalEpisode
open LogicUnity.CrossRepo.Wilken2021W95SmallMuMaximalEpisode
#print axioms core_mu_lt_square_episode
#print axioms after_episode_log
#print axioms square_band_small_mu
#print axioms square_band_inside

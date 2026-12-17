import LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand

namespace LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand (full_first_epsilon_band)
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
noncomputable section
private abbrev O := Ordinal.{0}

theorem first_band_index_lt {i : O} (hi : i< F) : i<ε_ i := by
  have le : i≤ε_ i := (isNormal_veblen 1).strictMono.le_apply
  rcases le.eq_or_lt with e|e
  · have hp : i∈Set.range (veblen 2) := by
      rw [mem_range_veblen (by norm_num : (2:O)≠0)]
      intro b bh
      have b1 : b≤(1:O) := by
        apply Order.lt_add_one_iff.1
        simpa [show (1:O)+1=2 by norm_num] using bh
      rcases b1.eq_or_lt with rfl|b0
      · exact e.symm
      · rw [Order.lt_one_iff.mp b0,veblen_zero_apply]
        exact e.symm ▸ omega0_opow_epsilon i
    obtain ⟨r,rfl⟩ := hp
    exact (hi.not_ge ((veblen_right_strictMono 2).monotone zero_le)).elim
  · exact e

theorem first_band_limit_sup {i : O} (hi : i< F) (lim : IsSuccLimit i) :
    supBelow stdΩ (stdΩ 1) i=ε_ i := by
  let values := (fun j => thetaLim stdΩ 0 (stdΩ 1+j)) '' Iio i
  have upper : ∀ y∈values, y≤ε_ i := by
    rintro y ⟨j,hj,rfl⟩
    change thetaLim stdΩ 0 (stdΩ 1+j)≤ε_ i
    rw [full_first_epsilon_band j (hj.trans hi)]
    exact ((veblen_right_strictMono 1) hj).le
  have bd : BddAbove values := ⟨ε_ i,upper⟩
  change sSup values=ε_ i
  refine le_antisymm (csSup_le' upper) ?_
  · apply le_of_forall_lt
    intro a h
    obtain ⟨j,hj,gt⟩ := ((isNormal_veblen 1).lt_iff_exists_lt lim).1 h
    apply gt.trans_le
    apply le_csSup bd
    exact ⟨j,hj,(full_first_epsilon_band j (hj.trans hi))⟩

theorem zeta_full_band {i : O} (hi : i< F) :
    zetaDeg stdΩ (ε_ i)=logend i := by
  obtain ⟨T,_,D,E⟩ := epsilon_band_data hi
  rw [zetaDeg_eq stdLadder T,D,E]
  by_cases lim : IsSuccLimit i
  · rw [first_band_limit_sup hi lim,if_pos (first_band_index_lt hi)]
  · have z : logend i=0 := by
      by_cases z : i=0
      · simp [z,logend]
      · have np : ¬IsSuccPrelimit i := fun h => lim ((isSuccLimit_iff_of_orderBot).2 ⟨z,h⟩)
        obtain ⟨j,_,k⟩ := not_isSuccPrelimit_iff_succ_eq.1 np
        rw [Order.succ_eq_add_one] at k
        rw [← k,logend_add_one]
    simp [z]

theorem lambda_full_band_exact {i : O} (hi : i< F) :
    lambdaOp stdΩ (baseΩ (ε_ i)) (ε_ i)=ε_ i+logend i := by
  rw [(rho_lambda_full_band hi).2,zeta_full_band hi]

theorem lambda_full_band_below_double {i : O} (hi : i< F) :
    lambdaOp stdΩ (baseΩ (ε_ i)) (ε_ i)<ε_ i+ε_ i := by
  rw [lambda_full_band_exact hi]
  exact (add_lt_add_iff_left _).2 ((logend_le_self i).trans_lt (first_band_index_lt hi))

theorem logend_zero_iff_zero_or_succ (i : O) :
    logend i=0 ↔ i=0 ∨ ∃ j, i=j+1 := by
  constructor
  · intro z
    by_cases e : i=0
    · exact .inl e
    · right
      have h := (logend_eq_zero_iff_tEnd e).1 z
      obtain ⟨j,n⟩ := exists_eq_tEnd_mul e
      exact ⟨j,by simpa [h] using n⟩
  · rintro (rfl|⟨j,rfl⟩)
    · simp [logend]
    · exact logend_add_one j

theorem lambda_full_band_epsilon_iff {i : O} (hi : i< F) :
    IsEps (lambdaOp stdΩ (baseΩ (ε_ i)) (ε_ i)) ↔ i=0 ∨ ∃ j, i=j+1 := by
  rw [lambda_full_band_exact hi,← logend_zero_iff_zero_or_succ]
  constructor
  · intro h
    by_contra z
    have pos : 0< logend i := pos_iff_ne_zero.2 z
    have a : ε_ i<ε_ i+logend i := by simpa using (add_lt_add_iff_left (ε_ i)).2 pos
    have b : logend i<ε_ i+logend i :=
      ((logend_le_self i).trans_lt (first_band_index_lt hi)).trans_le le_self_add
    exact (lt_irrefl _) (principal_of_eps h a b)
  · intro h
    rw [h,add_zero]
    exact omega0_opow_epsilon i

end
end LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda

open LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
#print axioms first_band_index_lt
#print axioms first_band_limit_sup
#print axioms zeta_full_band
#print axioms lambda_full_band_exact
#print axioms lambda_full_band_below_double
#print axioms lambda_full_band_epsilon_iff

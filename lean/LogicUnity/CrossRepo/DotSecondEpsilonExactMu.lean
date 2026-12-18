import LogicUnity.CrossRepo.DotSecondEpsilonLinkedPairBarrier

namespace LogicUnity.CrossRepo.DotSecondEpsilonExactMu
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel1_le)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeKappaWallRecurrence RelativeBelowEpsilon
open RelativeRowTwoSkeleton RelativeRowTwoReach RelativeRowTwoLaws
open DotRelativeSecondEpsilonTriple DotSecondEpsilonLong DotSecondEpsilonGrid DotSecondEpsilonRail
open DotRelativeGridDerivative DotRelativeSecondEpsilonTriple DotSecondEpsilonLinkedPairBarrier

theorem secondEps_ordinal_comparison {e : O} (e0 : 0<e) :
    e*(ω+1)+e*(ω+1)<e*(ω:O)^2 := by
  rw [←mul_add,pow_two]
  apply (Ordinal.isNormal_mul_right e0).strictMono
  have o : (1:O)+ω=ω := (show IsPrincipal (·+·) (ω:O) from by
    simpa using Ordinal.isPrincipal_add_omega0_opow (1:O)).add_eq_right one_lt_omega0
  rw [←add_assoc,add_assoc ω 1 ω,o]
  have x : ω+ω+1<ω*(3:O) := by
    have u : ω*(2:O)=ω+ω := Ordinal.mul_two _
    rw [←u,show (3:O)=2+1 from by norm_num,mul_add_one]
    exact (add_lt_add_iff_left _).2 one_lt_omega0
  exact x.trans ((Ordinal.isNormal_mul_right omega0_pos).strictMono (Ordinal.lt_omega0.2 ⟨3,by simp⟩))

theorem rel_second_index_le_quotient {ρ k L : O} (p : 0<ρ) (B : RelBlockLaws ρ k L) :
    ∀ i, i≤relMuVal ρ k L → i≤relNuVal ρ k L i/k := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro im
    by_contra! lt
    let j := relNuVal ρ k L i/k
    have jm := lt.le.trans im
    have R := (nuVal_lt_nuVal_iff p B jm im).2 lt
    have N (u : O) (um : u≤relMuVal ρ k L) : k*(relNuVal ρ k L u/k)=relNuVal ρ k L u := by
      have d := (nuVal_mem_nuSet p B um).2.1
      obtain ⟨q,E⟩ := d
      rw [E,Ordinal.mul_div_cancel _ B.pos.ne']
    have t : relNuVal ρ k L j/k<j := by
      apply ((Ordinal.isNormal_mul_right B.pos).strictMono.lt_iff_lt).1
      rwa [N _ jm,N _ im]
    exact t.not_ge (ih j lt jm)

theorem finite_relative_nu {ρ k L : O} (p : 0<ρ) (B : RelBlockLaws ρ k L) :
    ∀ n : ℕ,(n:O)≤relMuVal ρ k L → relNuVal ρ k L (n:O)=k*((n:O)+1) := by
  intro n
  induction n with
  | zero => intro _; simpa using relNuVal_zero p B
  | succ n ih =>
    intro h
    have nL : (n:O)<relMuVal ρ k L := (lt_add_one (n:O)).trans_le (by simpa only [Nat.cast_succ] using h)
    have q : relLh2 ρ (relNuVal ρ k L (n:O))=relNuVal ρ k L (n:O) := by
      cases n with
      | zero => simpa using (relLh2_nuVal_zero p B).trans (relNuVal_zero p B).symm
      | succ j =>
        have jL : (j:O)<relMuVal ρ k L :=
          (lt_add_one (j:O)).trans (by simpa only [Nat.cast_succ] using nL)
        simpa only [Nat.cast_succ] using relLh2_nuVal_succ_eq_self p B jL
    rw [Nat.cast_succ,relNuVal_succ_eq_lh2_add_kappa p B nL,q,ih nL.le]
    exact (mul_add_one _ _).symm

/-- The second relative epsilon has exactly μ=ω and ν_ω=e·ω.
Its exact row-one wall need not be supplied to obtain this calculation. -/
theorem secondEps_mu_omega {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) :
    let L := relLh ρ e
    relMuVal ρ e L=ω ∧ relNuVal ρ e L ω=e*ω ∧
      L<e*(ω+1)+e := by
  let L := relLh ρ e
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have ⟨M,dbl⟩ := secondEps_long hρ H J
  have Bdd : BoundedReach (rel1 ρ) e := by
    let t := e*(ω+1)+e*(ω+1)
    have et : e≤t := (by
      nth_rw 1 [←mul_one e]
      exact mul_le_mul_right (one_lt_omega0.le.trans le_self_add) e : e≤e*(ω+1)).trans le_self_add
    exact ⟨t+1,et.trans_lt (lt_add_one t),fun r=>
      (lt_add_one t).not_ge (secondEps_row_one_bound hρ H J _ r)⟩
  have R := relLh_spec p Bdd
  have B := blockLaws_of_smallIntervals p (secondEps_divisible hρ H J) M R
    ((lt_add_of_pos_right _ e0).trans_le (R.2 dbl)) (secondEps_smallIntervals hρ H J)
  let μ := relMuVal ρ e L
  have rail : rel1 ρ e (e*ω) := by simpa using secondEps_rail hρ H J 1 (by decide)
  have eS : e≤e*ω := rel1_le rail
  have Smem : e*ω∈RelNuSet ρ e L :=
    ⟨⟨eS,R.2 rail⟩,dvd_mul_right _ _,omega_grid_min2 hρ H J⟩
  obtain ⟨ξ,ξμ,νξ⟩ := nuVal_surj p B Smem
  have ξω : ω≤ξ := by
    by_contra! lt
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 lt
    have hn : (n:O)≤μ := N ▸ ξμ
    have eq := finite_relative_nu p B n hn
    have eq' : e*ω=e*((n:O)+1) := νξ.symm.trans ((congrArg (relNuVal ρ e L) N).trans eq)
    have nf : (n:O)+1<ω := Ordinal.lt_omega0.2 ⟨n+1,by simp⟩
    exact (((Ordinal.isNormal_mul_right e0).strictMono.lt_iff_lt).2 nf).ne eq'.symm
  have ωμ : ω≤μ := ξω.trans ξμ
  have Bmax := secondEps_row_one_bound hρ H J _ R.1
  have μsq : μ<(ω:O)^2 := by
    by_contra! big
    have nu := (nuVal_mem_nuSet p B (show μ≤μ from le_rfl)).2.1
    have comp := (rel_second_index_le_quotient p B μ le_rfl)
    have lo : e*μ≤relNuVal ρ e L μ := by
      obtain ⟨q,E⟩ := nu
      rw [E,Ordinal.mul_div_cancel _ e0.ne'] at comp
      exact (mul_le_mul_right comp e).trans_eq E.symm
    have up := (nuVal_mem_nuSet p B (show μ≤μ from le_rfl)).1.2
    exact (secondEps_ordinal_comparison e0).not_ge ((mul_le_mul_right big e).trans (lo.trans (up.trans Bmax)))
  have spec := relMuVal_addIndecomp p B (R.2 dbl)
  have ind : IsPrincipal (·+·) μ := by
    intro x y xμ yμ
    exact ((add_lt_add_iff_left x).2 yμ).trans_eq (spec.2 x xμ)
  obtain ⟨b,E⟩ := ((isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left spec.1.ne'
  change (ω:O)^b=μ at E
  have β1 : (1:O)≤b := by
    by_contra! lt
    have v := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 lt)
    rw [E,Ordinal.opow_one] at v
    exact v.not_ge ωμ
  have β2 : b<(1:O)+1 := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (by
    rw [E,Ordinal.opow_add_one,Ordinal.opow_one,←pow_two]
    exact μsq)
  have μω : μ=ω := by rw [←E,(Order.lt_add_one_iff.1 β2).antisymm β1,Ordinal.opow_one]
  have xω : ξ=ω := (ξμ.trans_eq μω).antisymm ξω
  have νω : relNuVal ρ e L ω=e*ω := xω ▸ νξ
  have lh := L_lt_lh2_muVal_add_kappa p B
  change L<relLh2 ρ (relNuVal ρ e L μ)+e at lh
  rw [μω,νω,IsGreatest.unique
    (relLh2_isGreatest_of_rel1 (fun y hy=>R.2 (relative_first_trans p rail hy)))
    (secondEps_omega_pair_exact hρ H J)] at lh
  exact ⟨μω,νω,lh⟩

#print axioms rel_second_index_le_quotient
#print axioms finite_relative_nu
#print axioms secondEps_mu_omega
end LogicUnity.CrossRepo.DotSecondEpsilonExactMu

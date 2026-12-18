import LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence
import LogicUnity.CrossRepo.DotRelativeTripleWall

namespace LogicUnity.CrossRepo.DotRelativeSecondEpsilon
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel1_laws rel2_le_rel1 admissible_epsilon)
open RnCarlson2016Part1Sec2 (AddIndec)
open RnKappaIndex (Min1 IsLh)
open DotWilkenHeight RelativeMinShift RelativeKappaWallRecurrence RelativeBelowEpsilon
open DotRelativeWitnessedRecurrence DotRelativeTripleWall DotRelativeFirstPairKappaInputs

theorem firstEps_data {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) : RecData ρ d := by
  obtain ⟨g,pow⟩ := ((isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  have F : FirstEpsOver ρ d := ⟨hρ,⟨g,pow.symm⟩,H.1,H.2.1,
    fun y yd hy=>le_of_not_gt (fun ry=>H.2.2 y ry yd hy)⟩
  obtain ⟨K,eq⟩ := fixed_kappa_at_firstEps F
  have W : IsLh (rel1 ρ) (relKappa ρ d) (d*(ω+1)) := eq.symm ▸ first_relative_component_wall hρ H
  have wall := relLh_eq_of_isLh W
  have absorb : d+d*(ω+1)=d*(ω+1) := by
    have oneω : (1:O)+ω=ω := (show IsPrincipal (·+·) (ω:O) from by
      simpa using isPrincipal_add_omega0_opow (1:O)).add_eq_right one_lt_omega0
    conv_lhs => lhs; rw [←mul_one d]
    rw [←mul_add,←add_assoc,oneω]
  have only (q β : O) (E : d=ρ*(q+(ω:O)^β)) : β=d := by
    have le : β≤d := calc
      β≤(ω:O)^β := right_le_opow _ one_lt_omega0
      _≤q+(ω:O)^β := le_add_self
      _≤ρ*(q+(ω:O)^β) := by
        simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hρ.pos) (q+(ω:O)^β)
      _=d := E.symm
    refine le.antisymm (le_of_not_gt (fun small=>?_))
    have qd : q<d := calc
      q<q+(ω:O)^β := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      _≤ρ*(q+(ω:O)^β) := by
        simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hρ.pos) (q+(ω:O)^β)
      _=d := E.symm
    exact (eps_mul_lt H.2.1 H.1 (eps_add_lt H.2.1 qd (eps_opow_lt H.2.1 small))).ne E.symm
  refine ⟨K,W.boundedReach (rel1_laws hρ.pos),wall.symm ▸ first_relative_wall_witnessed hρ H,?_ ,?_⟩
  · intro q β bp E
    rw [only q β E,wall,eq,absorb]
  · intro β E
    rw [only 0 β (by simpa using E),wall,eq,absorb]

theorem fixed_index_is_later_epsilon {ρ i : O} (hρ : AddIndec ρ)
    (fix : ρ*(ω:O)^i=i) : ρ < i ∧ (ω:O)^i=i := by
  have lo : (ω:O)^i ≤ ρ*(ω:O)^i := by
    simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hρ.pos) ((ω:O)^i)
  have eps : (ω:O)^i=i := (lo.trans_eq fix).antisymm (right_le_opow _ one_lt_omega0)
  refine ⟨?_,eps⟩
  by_contra! h
  have one := (admissible_epsilon eps).1
  have strict : i < i*i := by
    simpa using (mul_lt_mul_iff_right₀ (zero_lt_one.trans one)).2 one
  have le : i*i ≤ ρ*i := mul_le_mul_left h i
  rw [eps] at fix
  exact strict.not_ge (le.trans_eq fix)

theorem secondEps_data_below {ρ d e i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (ie : i < e) : RecData ρ i := by
  apply master_with_witnessed_exceptions hρ
  intro j ji fixed
  obtain ⟨rj,ej⟩ := fixed_index_is_later_epsilon hρ fixed
  have dj := nextEps_le H rj ej
  have jd : j=d := (le_of_not_gt (fun dj'=>J.2.2 j dj' (ji.trans_lt ie) ej)).antisymm dj
  exact jd.symm ▸ firstEps_data hρ H

theorem short_below_secondEps_except {ρ d e i : O} (hρ : AddIndec ρ) (H₀ : NextEps ρ d)
    (J : NextEps d e) (hi : i < e) (id : i≠d) :
    relLh ρ (relKappa ρ i) = relKappa ρ i ∨
      relLh ρ (relKappa ρ i) < relKappa ρ i + relKappa ρ i := by
  have p := hρ.pos
  obtain ⟨H, -, -, Radd, -⟩ := secondEps_data_below hρ H₀ J hi
  have D : ρ * (i / ρ) + i % ρ = i := Ordinal.div_add_mod i ρ
  have rl : i % ρ < ρ := Ordinal.mod_lt i p.ne'
  have qle : ρ * (i / ρ) ≤ i := Ordinal.mul_div_le i ρ
  obtain ⟨Hq, Bq, -⟩ := secondEps_data_below hρ H₀ J (qle.trans_lt hi)
  rcases eq_zero_or_pos (i % ρ) with r0 | rpos
  · rw [r0, add_zero] at D
    rcases Ordinal.zero_or_succ_or_isSuccLimit (i / ρ) with q0 | ⟨q0, hq⟩ | ql
    · left
      rw [← D, q0, mul_zero, relKappa_zero, relLh_zero p]
    · left
      have hq' : i / ρ = q0 + 1 := hq.symm
      have I : ρ * q0 + ρ = i := by rw [← D, hq', mul_add_one]
      have qq : ρ * q0 ≤ i := I ▸ le_self_add
      obtain ⟨H0, B0, -⟩ := secondEps_data_below hρ H₀ J (qq.trans_lt hi)
      have E := relKappa_cell_endpoint hρ H0 B0
      rw [← I, E.2.1]
      exact relLh_eq_of_isLh E.2.2.2.1
    · right
      obtain ⟨q0, β, E, -⟩ := RnCarlsonRecurrence.exists_add_opow_last (i / ρ) ql.bot_lt
      have β0 : 0 < β := by
        rcases eq_zero_or_pos β with b0 | b0
        · rw [b0, Ordinal.opow_zero] at E
          exact False.elim ((ql.add_one_lt (lt_add_one q0 |>.trans_eq E.symm)).ne E.symm)
        · exact b0
      have Ii : i = ρ * (q0 + (ω : O) ^ β) := by rw [← E]; exact D.symm
      rw [Radd q0 β β0 Ii]
      apply (add_lt_add_iff_left _).2
      apply relLh_lt_relKappa_of_lt p H
      have le : β ≤ i := by
        calc β ≤ (ω : O) ^ β := Ordinal.right_le_opow _ Ordinal.one_lt_omega0
          _ ≤ q0 + (ω : O) ^ β := le_add_self
          _ ≤ ρ * (q0 + (ω : O) ^ β) := by
              simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) (q0 + (ω : O) ^ β)
          _ = i := Ii.symm
      refine lt_of_le_of_ne le ?_
      intro bi
      have big : ρ * (ω : O) ^ i ≤ i := by
        calc ρ * (ω : O) ^ i ≤ ρ * (q0 + (ω : O) ^ β) := by rw [bi]; exact mul_le_mul_right le_add_self ρ
          _ = i := Ii.symm
      have other : i ≤ ρ*(ω:O)^i := by
        refine (Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans ?_
        simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) ((ω:O)^i)
      obtain ⟨ri,ep⟩ := fixed_index_is_later_epsilon hρ (big.antisymm other)
      have di := nextEps_le H₀ ri ep
      exact id ((le_of_not_gt (fun dit=>J.2.2 i dit hi ep)).antisymm di)
  · left
    have E := relKappa_cell_interior hρ Hq Bq (i % ρ) rpos rl
    rw [← D, E.2.1]
    exact relLh_eq_of_isLh E.2.2.2.1

#print axioms firstEps_data
#print axioms secondEps_data_below
#print axioms short_below_secondEps_except
end LogicUnity.CrossRepo.DotRelativeSecondEpsilon

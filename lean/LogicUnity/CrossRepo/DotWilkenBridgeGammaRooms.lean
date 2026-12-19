import LogicUnity.CrossRepo.DotWilkenBridgePhaseRooms
import LogicUnity.CrossRepo.OriginalGammaOffset

namespace LogicUnity.CrossRepo.DotWilkenBridgeGammaRooms
open Classical Ordinal OriginalProblems.Patterns Proofs.Dec8
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgePhaseRooms DotWilkenBridgeVeblenLower DotWilkenBridgeFirstPhaseCut
open RnTernaryVeblen
noncomputable section
set_option maxHeartbeats 1200000

theorem gamma_epsilon (i : O) : (ω:O)^((Ordinal.gamma i))=(Ordinal.gamma i) := by
  have G := veblen_gamma_zero i
  have P : 0 < (Ordinal.gamma i) := veblen_pos.trans_eq G
  rw [←veblen_zero_apply]
  simpa only [G] using veblen_veblen_of_lt P (0:O)

theorem gamma_admits_first_omega_phase {R : Rows} (hR : presents (· ≤ 2) false R)
    {i : O} (I : (Ordinal.gamma i) < A) : ((Ordinal.gamma i))*ω ≤ muVal R ((Ordinal.gamma i)) := by
  have E := gamma_epsilon i
  have H := self_exceeding_mu_at_every_gamma hR I (admissible_epsilon E).1.pos (veblen_gamma_zero i)
  exact mu_self_exceeds_to_mul_omega hR I E H

/-- Divisibility of the Γ-enumeration index by ω^r supplies
an actual ordinal residue of size r in the native component.
This uses the finite two-row transfer, not additive R₁ charts. -/
theorem native_gamma_phase_room_by_index {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ r i : O, r < (Ordinal.gamma i) → (Ordinal.gamma i) ≤ nativeChainIndex 1 → (ω:O)^r∣i →
      (0 < r → 0 < i) → Room R ((Ordinal.gamma i)) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r IH =>
    intro i ra ah dvd nz
    let a : O := (Ordinal.gamma i)
    have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := gamma_epsilon i
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
    have H := gamma_admits_first_omega_phase hR aA
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · exact zero_room hR aA E H
    · have qr : q < Order.succ q := Order.lt_succ q
      have qa : q < a := qr.trans ra
      have ip := nz (zero_le.trans_lt qr)
      have D : (ω:O)^q∣i := (opow_dvd_opow_of_le qr.le).trans dvd
      have S := IH q qr i qa ah D (fun _=>ip)
      rw [Order.succ_eq_add_one] at dvd ⊢
      refine room_succ_of_cofinal_room hR aA E K H S ?_
      have cm : ∀ x < i, ∃ w : O, x < (ω:O)^q*w ∧ (ω:O)^q*w < i := by
        obtain ⟨u,J⟩ := dvd
        have up : 0 < u := pos_iff_ne_zero.2 (fun z=>ip.ne' (by simpa only [z,mul_zero] using J))
        have E' : (ω:O)^q*(ω*u)=i := by rw [←mul_assoc,←opow_add_one,←J]
        have lm : Order.IsSuccLimit ((ω:O)*u) := Ordinal.isSuccLimit_mul_left
          Ordinal.isSuccLimit_omega0 up
        intro x xi
        have L := (isNormal_mul_right (opow_pos q omega0_pos)).lt_iff_exists_lt (b:=x) lm
        obtain ⟨w,wi,xw⟩ := L.mp (xi.trans_eq E'.symm)
        exact ⟨w,xw,((isNormal_mul_right (opow_pos q omega0_pos)).strictMono wi).trans_eq E'⟩
      have il : Order.IsSuccLimit i := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit i with z|⟨j,e⟩|l
        · exact (ip.ne' z).elim
        · obtain ⟨w,X,W⟩ := cm j ((Order.lt_succ j).trans_eq e)
          exact ((Order.lt_succ_iff.1 (W.trans_eq e.symm)).not_gt X).elim
        · exact l
      intro z za
      obtain ⟨x,xi,px⟩ := (isNormal_gamma.lt_iff_exists_lt il).mp (max_lt za qa)
      obtain ⟨w,xw,wi⟩ := cm x xi
      let j := (ω:O)^q*w
      have gd : max z q < (Ordinal.gamma j) := px.trans (strictMono_gamma xw)
      have qj := (le_max_right z q).trans_lt gd
      have jlt : (Ordinal.gamma j) < a := strictMono_gamma wi
      have jaH := jlt.le.trans ah
      have jA := jlt.trans aA
      have jp : 0 < j := zero_le.trans_lt xw
      refine ⟨(Ordinal.gamma j),(le_max_left z q).trans_lt gd,jlt,gamma_epsilon j,
        gamma_admits_first_omega_phase hR jA,?_⟩
      exact IH q qr j qj jaH ⟨w,rfl⟩ (fun _=>jp)
    · refine room_of_succLimit hR aA E H (ra.trans_eq K.symm) lim ?_
      intro s st
      exact IH s st i (st.trans ra) ah ((opow_dvd_opow_of_le st.le).trans dvd)
        (fun p=> nz (p.trans st))

theorem gamma_fixed_epsilon_strict_first_omega_phase {R : Rows}
    (hR : presents (· ≤ 2) false R) {a : O} (F : (Ordinal.gamma a)=a) (ah : a ≤ nativeChainIndex 1) :
    a*ω < muVal R a := by
  have E : (ω:O)^a=a := by simpa only [F] using gamma_epsilon a
  have Pg := (admissible_epsilon E).1.pos
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have Ha : a*ω ≤ muVal R a := by
    have H := gamma_admits_first_omega_phase hR (i:=a) (F.trans_lt aA)
    simpa only [F] using H
  have all (r : O) (ra : r < a) : Room R a r := by
    have j : r < (Ordinal.gamma a) := ra.trans_eq F.symm
    have H : (Ordinal.gamma a) ≤ nativeChainIndex 1 := F.trans_le ah
    have D : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
    simpa only [F] using native_gamma_phase_room_by_index hR r a j H D (fun _=>Pg)
  by_contra N
  have μ := Ha.antisymm (not_lt.1 N)
  have Eq : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  obtain ⟨r,rb,P⟩ := successor_power_terminal_residue hR aA E (Eq.trans μ)
  have Q : a < a*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 Pg)
  rw [Eq,E,DotWilkenBridgeFirstPhaseBar.width_of_moving_power hR aA E (Q.trans_le Ha)] at P
  have W : lhVal a=crest R a+r := P
  have r1 : r+1 < a := (NativeMuFirstLevel.eps_limit E Pg).add_one_lt (rb.trans_eq K)
  have wall := room_wall hR aA E Ha (all (r+1) r1)
  rw [W] at wall
  exact (lt_add_one r).not_ge ((add_le_add_iff_left _).1 wall)

theorem ternary_limit_fixed_gamma : Ordinal.gamma phiOmega00=phiOmega00 := by
  let a := phiOmega00
  have H : a∈Set.range (FiniteArityVeblen.Sec 1 RnTernaryVeblen.F ω) := by
    refine ⟨0,?_⟩
    simp [a,phiOmega00,FiniteArityVeblen.V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]
  have e := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos omega0_ne_zero).1 H (1:O) one_lt_omega0
  have F : tveb 1 a 0=a := by
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using e
  have P := (admissible_epsilon omega0_opow_phiOmega00).1.pos
  have G := veblenWith_veblenWith_of_lt (sec_normal 1) P (0:O)
  change veblenWith (sec 1) a 0=a at F
  rw [F,veblenWith_zero,sec_one_eq_gamma] at G
  exact G

theorem ternary_mu_strict_first_omega_phase {R : Rows} (hR : presents (· ≤ 2) false R) :
    phiOmega00*ω < muVal R phiOmega00 :=
  gamma_fixed_epsilon_strict_first_omega_phase hR ternary_limit_fixed_gamma phiOmega00_le_valueIndex_chain2


theorem finite_positive_ternary_fixed_gamma (n : ℕ) :
    Ordinal.gamma (sec (n+2) 0)=sec (n+2) 0 := by
  let a : O := sec (n+2) 0
  have H : a∈Set.range (FiniteArityVeblen.Sec 1 RnTernaryVeblen.F ((n+2:ℕ):O)) := ⟨0,rfl⟩
  have np : (0:O) < ((n+2:ℕ):O) := by exact_mod_cast (Nat.zero_lt_succ (n+1))
  have N : (1:O) < ((n+2:ℕ):O) := by exact_mod_cast (Nat.succ_lt_succ (Nat.zero_lt_succ n))
  have e := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos np.ne').1 H (1:O) N
  have F : tveb 1 a 0=a := by
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using e
  have P := sec_pos (n+2)
  have G := veblenWith_veblenWith_of_lt (sec_normal 1) P (0:O)
  change veblenWith (sec 1) a 0=a at F
  rw [F,veblenWith_zero,sec_one_eq_gamma] at G
  exact G

theorem native_mu_beyond_first_phase_at_positive_ternary {R : Rows}
    (hR : presents (·≤2) false R) (n : ℕ) :
    (sec (n+2) 0)*ω < muVal R (sec (n+2) 0) :=
  gamma_fixed_epsilon_strict_first_omega_phase hR (finite_positive_ternary_fixed_gamma n)
    ((sec_lt_phiOmega00 (n+2)).le.trans phiOmega00_le_valueIndex_chain2)

theorem next_native_power_of_strict_first_phase {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a < A) (E : (ω:O)^a=a) (H : a*ω < muVal R a) :
    a*(ω:O)^(2:O) ≤ muVal R a := by
  have F : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  obtain ⟨d,_,D⟩ := muVal_exists_opow hR aA E
  have J : a+1 < d := (opow_lt_opow_iff_right one_lt_omega0).1 (F.trans_lt (H.trans_eq D))
  have P := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt J)
  rw [show a+1+1=a+2 by rw [add_assoc,one_add_one_eq_two],opow_add,E] at P
  exact P.trans_eq D.symm

theorem ternary_limit_native_second_omega_power {R : Rows} (hR : presents (·≤2) false R) :
    phiOmega00*(ω:O)^(2:O) ≤ muVal R phiOmega00 :=
  next_native_power_of_strict_first_phase hR phiOmega00_lt_canonicalAnswer omega0_opow_phiOmega00
    (ternary_mu_strict_first_omega_phase hR)

#print axioms native_gamma_phase_room_by_index
#print axioms gamma_fixed_epsilon_strict_first_omega_phase
#print axioms ternary_mu_strict_first_omega_phase
#print axioms native_mu_beyond_first_phase_at_positive_ternary
#print axioms ternary_limit_native_second_omega_power
end
end LogicUnity.CrossRepo.DotWilkenBridgeGammaRooms

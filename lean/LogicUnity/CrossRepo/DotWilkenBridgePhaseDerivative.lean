import LogicUnity.CrossRepo.DotWilkenBridgeArbitraryPhaseRooms

namespace LogicUnity.CrossRepo.DotWilkenBridgePhaseDerivative
open Classical Ordinal OriginalProblems.Patterns
open Order (IsNormal)
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHigherPhaseBar (phase)
open DotWilkenBridgeHigherPhaseRooms (phase_as_power_of_epsilon)
open DotWilkenBridgeArbitraryPhaseRooms
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open DotWilkenBridgeGammaRooms (gamma_epsilon gamma_admits_first_omega_phase)
noncomputable section
set_option maxHeartbeats 1400000

private theorem multiples_cofinal {d i : O} (dp : 0 < d) (ip : 0 < i)
    (D : d*ω∣i) :
    Order.IsSuccLimit i ∧ ∀ x < i, ∃ w : O, x < d*w ∧ d*w < i := by
  obtain ⟨u,J⟩ := D
  have up : 0 < u := pos_iff_ne_zero.2 (fun z=>ip.ne' (by simpa only [z,mul_zero] using J))
  have E : d*(ω*u)=i := by rw [←mul_assoc,←J]
  have lm : Order.IsSuccLimit ((ω:O)*u) := Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 up
  have cm (x : O) (xi : x < i) : ∃ w : O, x < d*w ∧ d*w < i := by
    have L := (isNormal_mul_right dp).lt_iff_exists_lt (b:=x) lm
    obtain ⟨w,wi,xw⟩ := L.mp (xi.trans_eq E.symm)
    exact ⟨w,xw,((isNormal_mul_right dp).strictMono wi).trans_eq E⟩
  refine ⟨?_,cm⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with z|⟨j,e⟩|l
  · exact (ip.ne' z).elim
  · obtain ⟨w,X,W⟩ := cm j ((Order.lt_succ j).trans_eq e)
    exact ((Order.lt_succ_iff.1 (W.trans_eq e.symm)).not_gt X).elim
  · exact l

/-- For any normal indexing family of native-admitted phases,
the trailing omega exponent of the index supplies corresponding
last-cell room at every successor or limit phase exponent. -/
theorem phase_room_by_normal_index {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (ep : 0 < η) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^(G i)=G i)
    (GH : ∀ i, η < G i → G i ≤ nativeChainIndex 1 → phase (G i) η ≤ muVal R (G i)) :
    ∀ r i : O, r < G i → η < G i → G i ≤ nativeChainIndex 1 → (ω:O)^r∣i →
      (0 < r → 0 < i) → Room R (G i) η r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r IH =>
    intro i ra na ah dvd nz
    let a := G i
    have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := GE i
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
    have H := GH i na ah
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨q,rfl⟩|lim
    · exact zero_room hR aA E ep na H
    · have qr : q < Order.succ q := Order.lt_succ q
      have qa : q < a := qr.trans ra
      have ip := nz (zero_le.trans_lt qr)
      have D : (ω:O)^q∣i := (opow_dvd_opow_of_le qr.le).trans dvd
      have S := IH q qr i qa na ah D (fun _=>ip)
      rw [Order.succ_eq_add_one] at dvd ⊢
      refine higher_room_succ_of_cofinal hR aA E ep na K H S ?_
      have div : ((ω:O)^q*ω)∣i := by simpa only [opow_add_one] using dvd
      obtain ⟨il,cm⟩ := multiples_cofinal (opow_pos q omega0_pos) ip div
      intro z za
      have t : max z (max q η) < a := max_lt za (max_lt qa na)
      obtain ⟨x,xi,px⟩ := (GN.lt_iff_exists_lt il).mp t
      obtain ⟨w,xw,wi⟩ := cm x xi
      let j := (ω:O)^q*w
      have gd : max z (max q η) < G j := px.trans (GN.strictMono xw)
      have qj := (le_max_left q η).trans_lt ((le_max_right z _).trans_lt gd)
      have nj := (le_max_right q η).trans_lt ((le_max_right z _).trans_lt gd)
      have jlt : G j < a := GN.strictMono wi
      have jaH := jlt.le.trans ah
      have jp : 0 < j := zero_le.trans_lt xw
      exact ⟨G j,(le_max_left z _).trans_lt gd,jlt,GE j,GH j nj jaH,
        IH q qr j qj nj jaH ⟨w,rfl⟩ (fun _=>jp)⟩
    · refine room_of_limit hR aA E na H (ra.trans_eq K.symm) lim ?_
      intro s st
      exact IH s st i (st.trans ra) na ah ((opow_dvd_opow_of_le st.le).trans dvd)
        (fun p=>nz (p.trans st))

theorem strict_phase_at_normal_fixed {R : Rows} (hR : presents (· ≤ 2) false R)
    {a η : O} (ep : 0 < η) (na : η < a) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^(G i)=G i)
    (GH : ∀ i, η < G i → G i ≤ nativeChainIndex 1 → phase (G i) η ≤ muVal R (G i))
    (fixed : G a=a) (ah : a ≤ nativeChainIndex 1) :
    phase a η < muVal R a := by
  have E : (ω:O)^a=a := by simpa only [fixed] using GE a
  have Pg := (admissible_epsilon E).1.pos
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have H : phase a η ≤ muVal R a := by
    simpa only [fixed] using GH a (na.trans_eq fixed.symm) (fixed.trans_le ah)
  have all (r : O) (ra : r < a) : Room R a η r := by
    have j : r < G a := ra.trans_eq fixed.symm
    have h : G a ≤ nativeChainIndex 1 := fixed.trans_le ah
    have dv : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
    simpa only [fixed] using phase_room_by_normal_index hR ep G GN GE GH r a j
      (na.trans_eq fixed.symm) h dv (fun _=>Pg)
  by_contra N
  have μ := H.antisymm (not_lt.1 N)
  obtain ⟨r,rb,W⟩ := phase_terminal_wall_residue hR aA E ep na μ
  have r1 : r+1 < a := (NativeMuFirstLevel.eps_limit E Pg).add_one_lt (rb.trans_eq K)
  have wall := wall_of_room hR aA E H (all (r+1) r1)
  rw [W] at wall
  exact (lt_add_one r).not_ge ((add_le_add_iff_left _).1 wall)

theorem next_phase_of_strict {R : Rows} (hR : presents (· ≤ 2) false R) {a η : O}
    (aA : a < A) (E : (ω:O)^a=a) (H : phase a η < muVal R a) :
    phase a (η+1) ≤ muVal R a := by
  obtain ⟨d,_,D⟩ := muVal_exists_opow hR aA E
  have P := phase_as_power_of_epsilon (η:=η) E
  have J : a+η < d := (opow_lt_opow_iff_right one_lt_omega0).1 (P.symm.trans_lt (H.trans_eq D))
  rw [phase_as_power_of_epsilon E,←add_assoc,D]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt J)

theorem gamma_veblen_epsilon (η i : O) :
    (ω:O)^(veblenWith Ordinal.gamma η i)=veblenWith Ordinal.gamma η i := by
  rcases eq_zero_or_pos η with rfl|p
  · rw [veblenWith_zero]
    exact gamma_epsilon i
  · have Q := veblenWith_veblenWith_of_lt isNormal_gamma p i
    rw [veblenWith_zero] at Q
    have E := gamma_epsilon (veblenWith Ordinal.gamma η i)
    simpa only [Q] using E

theorem phase_admitted_on_gamma_veblen {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ η i : O, η < veblenWith Ordinal.gamma η i → veblenWith Ordinal.gamma η i ≤ nativeChainIndex 1 →
      phase (veblenWith Ordinal.gamma η i) η ≤ muVal R (veblenWith Ordinal.gamma η i) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro i ηa ah
    let a := veblenWith Ordinal.gamma η i
    have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := gamma_veblen_epsilon η i
    have ap := (admissible_epsilon E).1.pos
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨d,rfl⟩|lim
    · unfold phase
      simp only [veblenWith_zero,opow_zero,mul_one]
      change veblenWith Ordinal.gamma 0 i < A at aA
      have H := gamma_admits_first_omega_phase hR (i:=i) (by simpa only [veblenWith_zero] using aA)
      exact (Ordinal.le_mul_left _ omega0_pos).trans H
    · have ju : d < Order.succ d := Order.lt_succ d
      have da : d < a := ju.trans ηa
      have fix : veblenWith Ordinal.gamma d a=a := veblenWith_veblenWith_of_lt isNormal_gamma ju i
      rcases eq_zero_or_pos d with rfl|dp
      · rw [veblenWith_zero] at fix
        have H := gamma_admits_first_omega_phase hR (i:=a) (fix.trans_lt aA)
        rw [fix] at H
        change phase a (Order.succ 0) ≤ muVal R a
        simpa only [phase,Order.succ_eq_add_one,zero_add,opow_one] using H
      · have K := strict_phase_at_normal_fixed hR dp da (veblenWith Ordinal.gamma d)
          (isNormal_veblenWith isNormal_gamma d) (gamma_veblen_epsilon d)
          (IH d ju) fix ah
        change phase a (Order.succ d) ≤ muVal R a
        rw [Order.succ_eq_add_one]
        exact next_phase_of_strict hR aA E K
    · change phase a η ≤ muVal R a
      have Q : IsNormal (phase a) := (Ordinal.isNormal_mul_right ap).comp (isNormal_opow one_lt_omega0)
      rw [Q.apply_of_isSuccLimit lim]
      refine Ordinal.iSup_le fun q=>?_ 
      have fix : veblenWith Ordinal.gamma q.1 a=a := veblenWith_veblenWith_of_lt isNormal_gamma q.2 i
      have T := IH q.1 q.2 a ((q.2.trans ηa).trans_eq fix.symm) (fix.trans_le ah)
      simpa only [fix] using T


theorem square_admitted_at_gamma_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (E : (ω:O)^a=a) (D : veblenWith Ordinal.gamma a 0=a)
    (ah : a≤nativeChainIndex 1) : a*a≤muVal R a := by
  have ap := (admissible_epsilon E).1.pos
  have L := NativeMuFirstLevel.eps_limit E ap
  have Q : IsNormal (phase a) := (Ordinal.isNormal_mul_right ap).comp (isNormal_opow one_lt_omega0)
  have P (i : Set.Iio a) : phase a i.1≤muVal R a := by
    have F := veblenWith_veblenWith_of_lt isNormal_gamma i.2 (0:O)
    rw [D] at F
    have T := phase_admitted_on_gamma_veblen hR i.1 a (i.2.trans_eq F.symm) (F.trans_le ah)
    simpa only [F] using T
  have T : phase a a≤muVal R a := by
    rw [Q.apply_of_isSuccLimit L]
    exact Ordinal.iSup_le P
  simpa only [phase,E] using T

open RnTernaryVeblen
theorem ternary_limit_gamma_diagonal : veblenWith Ordinal.gamma phiOmega00 0=phiOmega00 := by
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
  change veblenWith (sec 1) a 0=a at F
  simpa only [sec_one_eq_gamma] using F

theorem positive_ternary_gamma_diagonal (n : ℕ) :
    veblenWith Ordinal.gamma (sec (n+2) 0) 0=sec (n+2) 0 := by
  let a : O := sec (n+2) 0
  have H : a∈Set.range (FiniteArityVeblen.Sec 1 RnTernaryVeblen.F ((n+2:ℕ):O)) := ⟨0,rfl⟩
  have np : (0:O)<((n+2:ℕ):O) := by exact_mod_cast (Nat.zero_lt_succ (n+1))
  have N : (1:O)<((n+2:ℕ):O) := by exact_mod_cast (Nat.succ_lt_succ (Nat.zero_lt_succ n))
  have e := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos np.ne').1 H (1:O) N
  have F : tveb 1 a 0=a := by
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using e
  change veblenWith (sec 1) a 0=a at F
  simpa only [sec_one_eq_gamma] using F

theorem native_ternary_limit_second_base_power {R : Rows} (hR : presents (·≤2) false R) :
    phiOmega00*phiOmega00≤muVal R phiOmega00 :=
  square_admitted_at_gamma_diagonal hR omega0_opow_phiOmega00 ternary_limit_gamma_diagonal
    phiOmega00_le_valueIndex_chain2

theorem native_positive_ternary_second_base_power {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    sec (n+2) 0*sec (n+2) 0≤muVal R (sec (n+2) 0) :=
  square_admitted_at_gamma_diagonal hR (DotWilkenBridgeTernaryFinite.finite_ternary_fixed (n+1))
    (positive_ternary_gamma_diagonal n) ((sec_lt_phiOmega00 (n+2)).le.trans phiOmega00_le_valueIndex_chain2)

#print axioms phase_room_by_normal_index
#print axioms strict_phase_at_normal_fixed
#print axioms phase_admitted_on_gamma_veblen
#print axioms native_ternary_limit_second_base_power
#print axioms native_positive_ternary_second_base_power
end
end LogicUnity.CrossRepo.DotWilkenBridgePhaseDerivative

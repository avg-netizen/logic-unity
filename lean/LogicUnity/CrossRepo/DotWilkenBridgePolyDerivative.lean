import LogicUnity.CrossRepo.DotWilkenBridgePolyRooms
import LogicUnity.CrossRepo.DotWilkenBridgeAlignedPhase

namespace LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative
open Classical Ordinal OriginalProblems.Patterns
open Order (IsNormal)
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgePolyPhase DotWilkenBridgePolyRooms DotWilkenBridgeAlignedPhase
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
    {η : O} {m : ℕ} (mp : 0<m) (ep : 0 < η) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^(G i)=G i)
    (GH : ∀ i, η < G i → G i ≤ nativeChainIndex 1 → phase (G i) m η ≤ muVal R (G i)) :
    ∀ r i : O, r < G i → η < G i → G i ≤ nativeChainIndex 1 → (ω:O)^r∣i →
      (0 < r → 0 < i) → Room R (G i) m η r := by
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
      refine higher_room_succ_of_cofinal hR aA E mp ep na K H S ?_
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
    {a η : O} {m : ℕ} (mp : 0<m) (ep : 0 < η) (na : η < a) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^(G i)=G i)
    (GH : ∀ i, η < G i → G i ≤ nativeChainIndex 1 → phase (G i) m η ≤ muVal R (G i))
    (fixed : G a=a) (ah : a ≤ nativeChainIndex 1) :
    phase a m η < muVal R a := by
  have E : (ω:O)^a=a := by simpa only [fixed] using GE a
  have Pg := (admissible_epsilon E).1.pos
  have aA : a < A := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have H : phase a m η ≤ muVal R a := by
    simpa only [fixed] using GH a (na.trans_eq fixed.symm) (fixed.trans_le ah)
  have all (r : O) (ra : r < a) : Room R a m η r := by
    have j : r < G a := ra.trans_eq fixed.symm
    have h : G a ≤ nativeChainIndex 1 := fixed.trans_le ah
    have dv : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
    simpa only [fixed] using phase_room_by_normal_index hR mp ep G GN GE GH r a j
      (na.trans_eq fixed.symm) h dv (fun _=>Pg)
  by_contra N
  have μ := H.antisymm (not_lt.1 N)
  obtain ⟨r,rb,W⟩ := phase_terminal_wall_residue hR aA E ep na μ
  have r1 : r+1 < a := (NativeMuFirstLevel.eps_limit E Pg).add_one_lt (rb.trans_eq K)
  have wall := wall_of_room hR aA E H (all (r+1) r1)
  rw [W] at wall
  exact (lt_add_one r).not_ge ((add_le_add_iff_left _).1 wall)

theorem next_phase_of_strict {R : Rows} (hR : presents (· ≤ 2) false R) {a η : O} {m : ℕ}
    (aA : a < A) (E : (ω:O)^a=a) (H : phase a m η < muVal R a) :
    phase a m (η+1) ≤ muVal R a := by
  obtain ⟨d,_,D⟩ := muVal_exists_opow hR aA E
  have P := phase_power E m η
  have J : a*(m:O)+η < d := (opow_lt_opow_iff_right one_lt_omega0).1 (P.symm.trans_lt (H.trans_eq D))
  rw [phase_power E m (η+1),←add_assoc,D]
  exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt J)


theorem veblen_family_epsilon (G : O→O) (GN : IsNormal G)
    (GE : ∀ x : O, (ω:O)^G x=G x) (η i : O) :
    (ω:O)^(veblenWith G η i)=veblenWith G η i := by
  rcases eq_zero_or_pos η with rfl|p
  · rw [veblenWith_zero]
    exact GE i
  · have Q := veblenWith_veblenWith_of_lt GN p i
    rw [veblenWith_zero] at Q
    have E := GE (veblenWith G η i)
    simpa only [Q] using E

theorem positive_scale {a : O} (p : 0<a) (m : ℕ) : 0<scale a m := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos p ih

theorem phase_admitted_in_family_veblen {R : Rows} (hR : presents (·≤2) false R)
    {m : ℕ} (mp : 0<m) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^G i=G i)
    (Base : ∀ i, G i≤nativeChainIndex 1 → scale (G i) m≤muVal R (G i)) :
    ∀ η i : O, η<veblenWith G η i → veblenWith G η i≤nativeChainIndex 1 →
      phase (veblenWith G η i) m η≤muVal R (veblenWith G η i) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro i ηa ah
    let a := veblenWith G η i
    have aA : a<A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := veblen_family_epsilon G GN GE η i
    have ap := (admissible_epsilon E).1.pos
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨d,rfl⟩|lim
    · simp only [veblenWith_zero,phase,opow_zero,mul_one] at ah ⊢
      exact Base i ah
    · have ju : d < Order.succ d := Order.lt_succ d
      have da : d<a := ju.trans ηa
      have fix : veblenWith G d a=a := veblenWith_veblenWith_of_lt GN ju i
      rcases eq_zero_or_pos d with rfl|dp
      · rw [veblenWith_zero] at fix
        have H := Base a (fix.trans_le ah)
        rw [fix] at H
        change phase a m (Order.succ 0)≤muVal R a
        simpa only [Order.succ_eq_add_one,zero_add] using next_phase_at_aligned hR aA E mp H
      · have K := strict_phase_at_normal_fixed hR mp dp da (veblenWith G d)
          (isNormal_veblenWith GN d) (veblen_family_epsilon G GN GE d)
          (IH d ju) fix ah
        change phase a m (Order.succ d)≤muVal R a
        rw [Order.succ_eq_add_one]
        exact next_phase_of_strict hR aA E K
    · change phase a m η≤muVal R a
      have Q : IsNormal (phase a m) :=
        (Ordinal.isNormal_mul_right (positive_scale ap m)).comp (isNormal_opow one_lt_omega0)
      rw [Q.apply_of_isSuccLimit lim]
      refine Ordinal.iSup_le fun q=>?_
      have fix : veblenWith G q.1 a=a := veblenWith_veblenWith_of_lt GN q.2 i
      have T := IH q.1 q.2 a ((q.2.trans ηa).trans_eq fix.symm) (fix.trans_le ah)
      simpa only [fix] using T

theorem next_base_power_at_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (E : (ω:O)^a=a) {m : ℕ} (mp : 0<m) (G : O→O) (GN : IsNormal G)
    (GE : ∀ i : O, (ω:O)^G i=G i)
    (Base : ∀ i, G i≤nativeChainIndex 1 → scale (G i) m≤muVal R (G i))
    (D : veblenWith G a 0=a) (ah : a≤nativeChainIndex 1) :
    scale a (m+1)≤muVal R a := by
  have ap := (admissible_epsilon E).1.pos
  have L := NativeMuFirstLevel.eps_limit E ap
  have Q : IsNormal (phase a m) :=
    (Ordinal.isNormal_mul_right (positive_scale ap m)).comp (isNormal_opow one_lt_omega0)
  have P (i : Set.Iio a) : phase a m i.1≤muVal R a := by
    have F := veblenWith_veblenWith_of_lt GN i.2 (0:O)
    rw [D] at F
    have T := phase_admitted_in_family_veblen hR mp G GN GE Base i.1 a
      (i.2.trans_eq F.symm) (F.trans_le ah)
    simpa only [F] using T
  have T : phase a m a≤muVal R a := by
    rw [Q.apply_of_isSuccLimit L]
    exact Ordinal.iSup_le P
  have V : phase a m a=scale a (m+1) := by
    calc
      phase a m a=(ω:O)^(a*(m:O)+a) := phase_power E m a
      _ = (ω:O)^(a*((m+1:ℕ):O)+0) := by rw [Nat.cast_succ,mul_add_one,add_zero]
      _ = phase a (m+1) 0 := (phase_power E (m+1) 0).symm
      _ = scale a (m+1) := by rw [phase,opow_zero,mul_one]
  exact V ▸ T

open RnTernaryVeblen

theorem positive_section_epsilon (n : ℕ) (i : O) : (ω:O)^(sec (n+1) i)=sec (n+1) i := by
  simpa only [tveb,veblenWith_zero] using
    omega0_opow_tveb (n+1) (α:=0) (Or.inl (Nat.succ_pos n)) i

theorem native_mu_admits_finite_section_degree {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (n : ℕ) (i : O), sec (n+1) i≤nativeChainIndex 1 →
      scale (sec (n+1) i) (n+1)≤muVal R (sec (n+1) i) := by
  intro n
  induction n with
  | zero =>
    intro i ih
    have aA := ih.trans_lt (nativeChainIndex_lt_A 1)
    rw [sec_one_eq_gamma] at aA ⊢
    have H := gamma_admits_first_omega_phase hR aA
    change (Ordinal.gamma i)*1≤muVal R (Ordinal.gamma i)
    rw [mul_one]
    exact (Ordinal.le_mul_left _ omega0_pos).trans H
  | succ n IH =>
    intro i ah
    let a := sec (n+2) i
    have Q : IsNormal (fun x=>tveb (n+1) x 0) :=
      isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1))
    have K := deriv_fp Q i
    have E : (ω:O)^a=a := positive_section_epsilon (n+1) i
    have Z : deriv (fun x=>tveb (n+1) x 0) i=a := by
      rw [←sec_succ_eq]
    rw [Z] at K
    change veblenWith (sec (n+1)) a 0=a at K
    exact next_base_power_at_diagonal hR E (Nat.succ_pos n) (sec (n+1))
      (sec_normal (n+1)) (positive_section_epsilon n) IH K ah

theorem ternary_limit_fixed_section_diagonal (j : ℕ) :
    veblenWith (sec j) phiOmega00 0=phiOmega00 := by
  let a := phiOmega00
  have H : a∈Set.range (FiniteArityVeblen.Sec 1 RnTernaryVeblen.F ω) := by
    refine ⟨0,?_⟩
    simp [a,phiOmega00,FiniteArityVeblen.V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]
  have e := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos omega0_ne_zero).1 H (j:O) (natCast_lt_omega0 j)
  have F : tveb j a 0=a := by
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using e
  exact F

theorem ternary_limit_native_finite_powers {R : Rows} (hR : presents (·≤2) false R) (m : ℕ) :
    scale phiOmega00 m≤muVal R phiOmega00 := by
  let a := phiOmega00
  have K : a≤nativeChainIndex 1 := phiOmega00_le_valueIndex_chain2
  have aA : a<A := phiOmega00_lt_canonicalAnswer
  cases m with
  | zero =>
    exact one_lt_omega0.le.trans (omega0_le_muVal hR aA omega0_opow_phiOmega00)
  | succ n =>
    cases n with
    | zero =>
      have F : Ordinal.gamma a=a := DotWilkenBridgeGammaRooms.ternary_limit_fixed_gamma
      have H := gamma_admits_first_omega_phase hR (i:=a) (F.trans_lt aA)
      rw [F] at H
      change a*1≤muVal R a
      rw [mul_one]
      exact (Ordinal.le_mul_left _ omega0_pos).trans H
    | succ n =>
      exact next_base_power_at_diagonal hR omega0_opow_phiOmega00 (Nat.succ_pos n) (sec (n+1))
        (sec_normal (n+1)) (positive_section_epsilon n)
        (native_mu_admits_finite_section_degree hR n) (ternary_limit_fixed_section_diagonal (n+1)) K

/-- Native admission reaches the full ternary-limit Wilken
cutoff, not just every separately stated finite numerical check. -/
theorem ternary_limit_native_mu_ge_wilken {R : Rows} (hR : presents (·≤2) false R) :
    phiOmega00^ω≤muVal R phiOmega00 := by
  let a := phiOmega00
  have E := omega0_opow_phiOmega00
  have a1 := (admissible_epsilon E).1
  have N : IsNormal (fun η : O=>a^η) := isNormal_opow a1
  refine (N.apply_of_isSuccLimit isSuccLimit_omega0).trans_le (Ordinal.iSup_le fun i=>?_)
  obtain ⟨m,M⟩ := lt_omega0.1 i.2
  have T := ternary_limit_native_finite_powers hR m
  simpa only [scale_power E m,←M] using T

#print axioms phase_room_by_normal_index
#print axioms next_base_power_at_diagonal
#print axioms native_mu_admits_finite_section_degree
#print axioms ternary_limit_native_mu_ge_wilken
end
end LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative

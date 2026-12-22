import LogicUnity.CrossRepo.DotWilkenBinaryPhaseTransfer
import LogicUnity.CrossRepo.DotWilkenBridgePolyRooms
import LogicUnity.CrossRepo.DotWilkenBridgeAlignedPhase

namespace LogicUnity.CrossRepo.DotWilkenBinaryPhaseDerivative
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
    {η : O} {m : ℕ} (ep : 0 < η) (G : O→O) (GN : IsNormal G)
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
      refine DotWilkenBinaryPhaseTransfer.all_degree_room_succ_of_cofinal hR aA E ep na K H S ?_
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
    {a η : O} {m : ℕ} (ep : 0 < η) (na : η < a) (G : O→O) (GN : IsNormal G)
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
    simpa only [fixed] using phase_room_by_normal_index hR ep G GN GE GH r a j
      (na.trans_eq fixed.symm) h dv (fun _=>Pg)
  by_contra N
  have μ := H.antisymm (not_lt.1 N)
  obtain ⟨r,rb,W⟩ := phase_terminal_wall_residue hR aA E ep na μ
  have r1 : r+1 < a := (NativeMuFirstLevel.eps_limit E Pg).add_one_lt (rb.trans_eq K)
  have wall := wall_of_room hR aA E H (all (r+1) r1)
  rw [W] at wall
  exact (lt_add_one r).not_ge ((add_le_add_iff_left _).1 wall)


#print axioms strict_phase_at_normal_fixed
end
end LogicUnity.CrossRepo.DotWilkenBinaryPhaseDerivative

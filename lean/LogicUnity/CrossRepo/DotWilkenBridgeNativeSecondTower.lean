import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly
import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnChainVeblenCube DotWilkenHeight
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgePolyDerivative
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open RnTernaryVeblen FiniteArityVeblen
noncomputable section
set_option maxHeartbeats 1400000

private theorem multiples_cofinal {d i : O} (dp : 0<d) (ip : 0 < i)
    (D : d*ω∣i) :
    IsSuccLimit i ∧ ∀ x < i, ∃ w : O, x<d*w ∧ d*w < i := by
  obtain ⟨u,J⟩ := D
  have up : 0<u := pos_iff_ne_zero.2 (fun z=>ip.ne' (by simpa only [z,mul_zero] using J))
  have E : d*(ω*u)=i := by rw [←mul_assoc,←J]
  have lm : IsSuccLimit ((ω:O)*u) := Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 up
  have cm (x : O) (xi : x < i) : ∃ w : O, x<d*w ∧ d*w < i := by
    obtain ⟨w,wi,xw⟩ := ((isNormal_mul_right dp).lt_iff_exists_lt (b:=x) lm).mp (xi.trans_eq E.symm)
    exact ⟨w,xw,((isNormal_mul_right dp).strictMono wi).trans_eq E⟩
  refine ⟨?_,cm⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with z|⟨j,e⟩|l
  · exact (ip.ne' z).elim
  · obtain ⟨w,X,W⟩ := cm j ((Order.lt_succ j).trans_eq e)
    exact ((Order.lt_succ_iff.1 (W.trans_eq e.symm)).not_gt X).elim
  · exact l

theorem room_by_omega_index {R : Rows} (hR : presents (·≤2) false R)
    (G : O→O) (GN : IsNormal G) (GE : ∀ i, (ω:O)^G i=G i)
    (GH : ∀ i, G i≤nativeChainIndex 1 → idx (G i)≤muVal R (G i)) :
    ∀ r i : O, r<G i → G i≤nativeChainIndex 1 → (ω:O)^r∣i →
      (0<r → 0 < i) → Room R (G i) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r IH =>
    intro i ra ah DVD nz
    let a := G i
    have aA : a<A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := GE i
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
    have H := GH i ah
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with z|⟨q,e⟩|lim
    · subst r
      refine ⟨ra,?_⟩
      exact ((add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 zero_le)).trans
        (room_of_one hR aA E K H).2
    · subst r
      have qr : q<Order.succ q := Order.lt_succ q
      have qa : q<a := qr.trans ra
      have ip := nz (zero_le.trans_lt qr)
      have D : (ω:O)^q∣i := (opow_dvd_opow_of_le qr.le).trans DVD
      have S := IH q qr i qa ah D (fun _=>ip)
      rw [Order.succ_eq_add_one] at DVD ⊢
      refine cycle_limit_room_succ_of_cofinal hR aA E K H S ?_
      have div : ((ω:O)^q*ω)∣i := by simpa only [opow_add_one] using DVD
      obtain ⟨il,cm⟩ := multiples_cofinal (opow_pos q omega0_pos) ip div
      intro z za
      have t : max z q<a := max_lt za qa
      obtain ⟨x,xi,px⟩ := (GN.lt_iff_exists_lt il).mp t
      obtain ⟨w,xw,wi⟩ := cm x xi
      let j := (ω:O)^q*w
      have gd : max z q<G j := px.trans (GN.strictMono xw)
      have qj := (le_max_right z q).trans_lt gd
      have ja : G j<a := GN.strictMono wi
      have jh := ja.le.trans ah
      have jp : 0 < j := zero_le.trans_lt xw
      have Kj := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR jh (GE j)
      exact ⟨G j,(le_max_left z q).trans_lt gd,ja,GE j,Kj,GH j jh,
        IH q qr j qj jh ⟨w,rfl⟩ (fun _=>jp)⟩
    · refine ⟨ra,?_⟩
      let v := nuVal R a (idx a)
      change v+offset a r≤lhVal a
      rw [offset,←add_assoc,(Ordinal.isNormal_add_right (v+a*(a*ω+1))).apply_of_isSuccLimit lim]
      exact Ordinal.iSup_le fun s=>by
        simpa only [offset,add_assoc] using
          (IH s.1 s.2 i (s.2.trans ra) ah ((opow_dvd_opow_of_le s.2.le).trans DVD)
            (fun p=>nz (p.trans s.2))).2

theorem strict_at_cycle_limit_of_normal_fixed {R : Rows} (hR : presents (·≤2) false R)
    (G : O→O) (GN : IsNormal G) (GE : ∀ i, (ω:O)^G i=G i)
    (GH : ∀ i, G i≤nativeChainIndex 1 → idx (G i)≤muVal R (G i))
    {a : O} (fix : G a=a) (ah : a≤nativeChainIndex 1) :
    idx a < muVal R a := by
  have E : (ω:O)^a=a := by simpa only [fix] using GE a
  have a0 := (admissible_epsilon E).1.pos
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have H : idx a≤muVal R a := by simpa only [fix] using GH a (fix.trans_le ah)
  refine room_strict_if_all hR aA E K H ?_
  intro r ra
  have d : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
  simpa only [fix] using room_by_omega_index hR G GN GE GH r a (ra.trans_eq fix.symm)
    (fix.trans_le ah) d (fun _=>a0)

def G : O→O := Sec 1 RnTernaryVeblen.F ω

theorem G_diagonal (n : Nat) (i : O) : veblenWith (sec n) (G i) 0=G i := by
  have E : G i∈Set.range (Sec 1 RnTernaryVeblen.F ω) := ⟨i,rfl⟩
  have h := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading
    0 RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos omega0_ne_zero).1 E
      (n:O) (natCast_lt_omega0 n)
  simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
    FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
    LogicUnity.Lanes.AstraA6.finiteVeblen] using h

theorem G_eps (i : O) : (ω:O)^G i=G i := by
  rw [←G_diagonal 1 i]
  exact omega0_opow_tveb 1 (Or.inl (by decide)) 0

theorem G_admits_limit {R : Rows} (hR : presents (·≤2) false R)
    (i : O) (H : G i≤nativeChainIndex 1) : idx (G i)≤muVal R (G i) := by
  let a := G i
  have E := G_eps i
  have a1 := (admissible_epsilon E).1
  rw [idx_power E,(isNormal_opow a1).apply_of_isSuccLimit isSuccLimit_omega0]
  refine Ordinal.iSup_le fun q=>?_
  obtain ⟨n,N⟩ := lt_omega0.1 q.2
  have G := next_base_power_at_diagonal hR E (Nat.succ_pos n) (sec (n+1))
    (sec_normal (n+1)) (positive_section_epsilon n)
    (native_mu_admits_finite_section_degree hR n) (G_diagonal (n+1) i) H
  rw [DotWilkenBridgePolyPhase.scale_power E] at G
  have J : q.1≤((n+1+1:ℕ):O) := by rw [N]; exact_mod_cast (by omega : n≤n+1+1)
  exact ((isNormal_opow a1).monotone J).trans G

theorem G_normal : IsNormal G := by
  exact (FiniteArityVeblen.sec_props 1 RnTernaryVeblen.F_normal RnTernaryVeblen.F_pos ω).1

def nextCheck : O := deriv G 0

theorem nextCheck_fixed : G nextCheck=nextCheck := deriv_fp G_normal 0

theorem nextCheck_native_second_tower {R : Rows} (hR : presents (·≤2) false R)
    (H : nextCheck≤nativeChainIndex 1) :
    nextCheck^ω*ω≤muVal R nextCheck := by
  have L := strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR)
    nextCheck_fixed H
  have E : (ω:O)^nextCheck=nextCheck := by simpa only [nextCheck_fixed] using G_eps nextCheck
  have aA := H.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR aA E
  have P : nextCheck*ω<e := (opow_lt_opow_iff_right one_lt_omega0).1 (L.trans_eq M)
  rw [←idx_power E,idx,←opow_add_one,M]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt P)

#print axioms G_admits_limit
#print axioms strict_at_cycle_limit_of_normal_fixed
#print axioms nextCheck_native_second_tower
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower

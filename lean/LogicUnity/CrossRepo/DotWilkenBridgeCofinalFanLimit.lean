import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryArithMinimal

namespace LogicUnity.CrossRepo.DotWilkenBridgeCofinalFanLimit
open Classical Ordinal OriginalProblems.Patterns
open Order (IsNormal)
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgePolyPhase DotWilkenBridgePolyRooms DotWilkenBridgeAlignedPhase
open DotWilkenBridgePolyDerivative (positive_scale next_phase_of_strict)
open DotWilkenBridgeCofinalDonors (small_mu_eventually_bounds_earlier_mu)
open DotWilkenBridgeFiniteFanMin
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
noncomputable section
set_option maxHeartbeats 1450000

theorem nonterminal_room {R : Rows} (hR : presents (·≤2) false R)
    {a η r : O} {m : ℕ} (aA : a<A) (E : (ω:O)^a=a) (N : η<a)
    (H : phase a m η<muVal R a) (rk : r<kappaVal R a) :
    Room R a m η r := by
  refine ⟨rk,?_⟩
  unfold blockJBar
  rw [if_pos H]
  exact ⟨le_self_add.trans le_self_add,((add_lt_add_iff_left _).2 rk).trans_eq
    (phase_crest_gate_exact hR aA E N H)⟩

theorem phase_lt_next_scale {a η : O} (E : (ω:O)^a=a) (N : η<a) (m : ℕ) :
    phase a m η<scale a (m+1) := by
  rw [phase_power E m η]
  have P := phase_power E (m+1) 0
  rw [phase,opow_zero,mul_one,add_zero,Nat.cast_succ,mul_add_one] at P
  rw [P]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left _).2 N)

theorem cofinal_scale_donors_fill_phase {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) {m : ℕ} (M : 0<m)
    (base : scale a m≤muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ scale b (m+1)≤muVal R b) :
    ∀ η<a, phase a m η≤muVal R a := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro N
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨d,rfl⟩|lim
    · simpa only [phase,opow_zero,mul_one] using base
    · have dt : d < Order.succ d := Order.lt_succ d
      have da := dt.trans N
      rcases eq_zero_or_pos d with rfl|dp
      · rw [Order.succ_eq_add_one,zero_add]
        exact next_phase_at_aligned hR aA E M base
      · have H := IH d dt da
        have S : phase a m d<muVal R a := by
          by_contra Z
          have eq := H.antisymm (not_lt.1 Z)
          obtain ⟨r,rb,P⟩ := phase_terminal_wall_residue hR aA E dp da eq
          have S := room_of_wall hR aA E da H rb P.symm.le
          have ra := rb.trans_eq K
          have S' := higher_room_succ_of_cofinal hR aA E M dp da K H S (fun z za=>by
            obtain ⟨b,l,ba,F,B⟩ := D (max z (max d r)) (max_lt za (max_lt da ra))
            have J := (le_max_right z _).trans_lt l
            have db := (le_max_left d r).trans_lt J
            have rb := (le_max_right d r).trans_lt J
            have B' := (phase_lt_next_scale F db m).trans_le B
            have bA := ba.trans aA
            exact ⟨b,(le_max_left z _).trans_lt l,ba,F,B'.le,
              nonterminal_room hR bA F db B' (rb.trans_le (le_kappaVal hR bA))⟩)
          have W := wall_of_room hR aA E H S'
          rw [P] at W
          exact (lt_add_one _).not_ge ((add_le_add_iff_left _).1 W)
        rw [Order.succ_eq_add_one]
        exact next_phase_of_strict hR aA E S
    · have Q : IsNormal (phase a m) :=
        (Ordinal.isNormal_mul_right (positive_scale (admissible_epsilon E).1.pos m)).comp
          (isNormal_opow one_lt_omega0)
      rw [Q.apply_of_isSuccLimit lim]
      exact Ordinal.iSup_le (fun q=>IH q.1 q.2 (q.2.trans N))

theorem cofinal_scale_donors_next_power {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) {m : ℕ} (M : 0<m)
    (base : scale a m≤muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ scale b (m+1)≤muVal R b) :
    scale a (m+1)≤muVal R a := by
  have ap := (admissible_epsilon E).1.pos
  have Q : IsNormal (phase a m) :=
    (Ordinal.isNormal_mul_right (positive_scale ap m)).comp (isNormal_opow one_lt_omega0)
  have W : phase a m a≤muVal R a := by
    rw [Q.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit E ap)]
    exact Ordinal.iSup_le (fun i=>cofinal_scale_donors_fill_phase hR aA E K M base D i.1 i.2)
  have V : phase a m a=scale a (m+1) := by
    calc
      phase a m a=(ω:O)^(a*(m:O)+a) := phase_power E m a
      _ = (ω:O)^(a*((m+1:ℕ):O)+0) := by rw [Nat.cast_succ,mul_add_one,add_zero]
      _ = phase a (m+1) 0 := (phase_power E (m+1) 0).symm
      _ = scale a (m+1) := by rw [phase,opow_zero,mul_one]
  exact V ▸ W

theorem cofinal_native_fans_force_infinite_carry {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (E : (ω:O)^a=a) (ah : a≤nativeChainIndex 1)
    (D : ∀ m : ℕ, ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ scale b m≤muVal R b) :
    a^ω≤muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have a1 := (admissible_epsilon E).1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have base : a≤muVal R a := by
    by_contra! N
    obtain ⟨z,za,W⟩ := small_mu_eventually_bounds_earlier_mu hR aA E N.le
    obtain ⟨b,L,ba,F,B⟩ := D 1 (max z (muVal R a)) (max_lt za N)
    have B' : b≤muVal R b := by
      have q : scale b 1=b := by change b*1=b; rw [mul_one]
      rwa [q] at B
    exact ((le_max_right z _).trans_lt L).not_ge
      (B'.trans (W b ((le_max_left z _).trans_lt L) ba F))
  have all (m : ℕ) : scale a m≤muVal R a := by
    induction m with
    | zero => exact one_lt_omega0.le.trans (omega0_le_muVal hR aA E)
    | succ m IH =>
      rcases Nat.eq_zero_or_pos m with rfl|mp
      · change a*1≤muVal R a
        rwa [mul_one]
      · exact cofinal_scale_donors_next_power hR aA E K mp IH (D (m+1))
  have P : IsNormal (fun t : O=>a^t) := isNormal_opow a1
  refine (P.apply_of_isSuccLimit isSuccLimit_omega0).trans_le (Ordinal.iSup_le fun i=>?_)
  obtain ⟨m,M⟩ := lt_omega0.1 i.2
  simpa only [scale_power E m,←M] using all m


/-- The least infinite-carry host is exactly the supremum of
the intrinsic least finite fan hosts. There can be no gap between
the entire native finite staircase and the first infinite carry. -/
theorem first_tail_host_is_sup_finite_hosts {R : Rows} (hR : presents (·≤2) false R) :
    ∃ f : ℕ→O, StrictMono f ∧ (∀ n, FanHost R (n+1) (f n)) ∧
      IsLeast {a | TailHost R a} (⨆ n,f n) := by
  obtain ⟨t,f,T,FS,F⟩ := native_fan_staircase hR
  have tH : t<nativeChainIndex 1 := by
    obtain ⟨_,_,v,V,vh,_⟩ := DotWilkenBridgeLeastPureTail.least_tail_host_exact_native_mu hR
    exact (T.2 V.1).trans_lt vh
  let a := ⨆ n,f n
  have a_le_t : a≤t := Ordinal.iSup_le (fun n=>(F n).1.le)
  have ah := a_le_t.trans tH.le
  have E (n : ℕ) : (ω:O)^(f n)=f n := (fanHost_first_admitted_power hR (Nat.succ_pos n) (F n).2).1.2.1
  have ea : (ω:O)^a=a := by
    change (ω:O)^(⨆ n,f n)=⨆ n,f n
    rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    simp only [E]
  have D (m : ℕ) (z : O) (za : z<a) :
      ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ scale b m≤muVal R b := by
    obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.1 za
    let n := max j m
    let b := f n
    have bL := (FS (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup f (n+1))
    have Q := (fanHost_first_admitted_power hR (Nat.succ_pos n) (F n).2).1.2.2
    have N : (m:O)≤((n+1:ℕ):O) := by exact_mod_cast (le_max_right j m).trans (Nat.le_succ n)
    have W := opow_le_opow_right omega0_pos (mul_le_mul_right N b)
    have U : scale b m=(ω:O)^(b*(m:O)) := by
      simpa only [phase,opow_zero,mul_one,add_zero] using phase_power (E n) m 0
    refine ⟨b,J.trans_le (FS.monotone (le_max_left j m)),bL,E n,?_⟩
    rw [U]
    exact W.trans Q
  have low := cofinal_native_fans_force_infinite_carry hR ea ah D
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have P : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,ea]
  have H := (grid_root_pure_limit_tail_gate hR aA ea).1 (P.trans_le low)
  have eq : a=t := a_le_t.antisymm (T.2 ⟨aA,ea,H⟩)
  refine ⟨f,FS,fun n=>(F n).2,?_⟩
  change IsLeast {a | TailHost R a} a
  rwa [eq]

theorem earlier_native_limit_witness_or_ternary_match {R : Rows}
    (hR : presents (·≤2) false R) :
    muVal R RnTernaryVeblen.phiOmega00=Wilken2021.muBase 1 RnTernaryVeblen.phiOmega00 ∨
      ∃ f : ℕ→O, StrictMono f ∧ (∀ n, FanHost R (n+1) (f n)) ∧
        let a := ⨆ n,f n
        a<RnTernaryVeblen.phiOmega00 ∧ Wilken2021.muBase 1 a<muVal R a := by
  obtain ⟨f,FS,F,T⟩ := first_tail_host_is_sup_finite_hosts hR
  let τ := RnTernaryVeblen.phiOmega00
  let a := ⨆ n,f n
  have E := RnTernaryVeblen.omega0_opow_phiOmega00
  have τA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have L := DotWilkenBridgePolyDerivative.ternary_limit_native_mu_ge_wilken hR
  have P : (ω:O)^(τ*ω)=τ^ω := by rw [opow_mul,E]
  have τH : TailHost R τ := ⟨τA,E,(grid_root_pure_limit_tail_gate hR τA E).1 (P.trans_le L)⟩
  have aτ : a≤τ := T.2 τH
  rcases aτ.lt_or_eq with lt|eq
  · exact Or.inr ⟨f,FS,F,lt,(DotWilkenBridgeTernaryArithMinimal.earlier_limit_host_disagreement hR T).1 lt⟩
  · refine Or.inl ?_
    rw [DotWilkenBridgeTernaryLimit.ternary_limit_wilken_mu]
    refine le_antisymm ?_ L
    by_contra! N
    obtain ⟨x,y,z,u,xy,yz,zu,ub,U,V,W⟩ :=
      strict_overshoot_reflects_pure_tail hR τA E (P.trans_lt N)
    obtain ⟨q,Q,v,H,vh,_⟩ := DotWilkenBridgeLeastPureTail.least_tail_host_exact_native_mu hR
    have va : v=a := (H.2 T.1).antisymm (T.2 H.1)
    have qa : τ≤q := by
      obtain ⟨c,d,e,G⟩ := Q.1
      -- The minimizing tail's component index was v; its
      -- least numerical placement is given by the explicit theorem.
      obtain ⟨w,S,_,_,S'⟩ := DotWilkenBridgeLeastPureTail.least_tail_absolute_value_at_first_host hR
      have eqw : w=τ := (S.2 T.1).antisymm (T.2 S.1) |>.trans eq
      have qW := (Q.2 S'.1).antisymm (S'.2 Q.1)
      rw [qW,eqw]
      exact (Ordinal.le_mul_left _ (opow_pos _ (admissible_epsilon E).1.pos)).trans
        (le_self_add.trans le_self_add)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      RnTernaryVeblen.phiOmega00_le_valueIndex_chain2 E
    rw [K] at ub
    exact ub.not_ge (qa.trans (Q.2 ⟨x,y,z,xy,yz,zu,U,V,W⟩))

#print axioms cofinal_scale_donors_next_power
#print axioms cofinal_native_fans_force_infinite_carry
#print axioms first_tail_host_is_sup_finite_hosts
#print axioms earlier_native_limit_witness_or_ternary_match
end
end LogicUnity.CrossRepo.DotWilkenBridgeCofinalFanLimit

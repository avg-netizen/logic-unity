import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartRecurrence
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomRecurrence
import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoomOrder

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartSuccessor
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeWeakCycleRoom DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomRecurrence
open AnswerCoreFirstChainThreshold RnCanonicalValueLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartRecurrence
open DotWilkenBridgeStrictRoomSuccessor DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeWeakCycleOrder
noncomputable section
set_option maxHeartbeats 2100000

theorem phase_room_at_root_iff_wall {R : Rows}
    (hR : presents (·≤2) false R) {a x : O} {n : ℕ}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (T : phaseIndex a n≤muVal R a) (xa : x<a) :
    PhaseRoom R a n (kappaVal R x) ↔ PhaseRoom R a n (lhVal x) := by
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have M := T
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos x with rfl|xp
  · rw [kappaVal_zero hR,lhVal_zero]
  constructor
  · intro S
    have xA := xa.trans aA
    have lxa := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
    let v := nuVal R a (phaseIndex a n)
    let w := v+a*(phaseExp a n+1)
    have vD := (nuVal_mem_nuSet hR a1 aA ai M).2.1
    have wd : a∣w := dvd_add (K ▸ vD) (dvd_mul_right _ _)
    obtain ⟨j,J⟩ := wd
    have J' : w=kappaVal R a*j := K.symm ▸ J
    have kL := kappaVal_le_lhVal hR xA
    have R0 : R 1 (kappaVal R x) (lhVal x) := (kappaVal_spec hR xA).2.1.1
    have R1 : R 1 (w+kappaVal R x) (w+lhVal x) := by
      rw [J']
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (xp.trans_le (le_kappaVal hR xA))
        kL (lxa.le.trans_eq K.symm)).1.2 R0
    have V : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aA ai M).1.1
    have lo : a≤w+kappaVal R x := V.trans (le_self_add.trans le_self_add)
    have hi : w+kappaVal R x≤lhVal a := by simpa only [phaseCrest,phaseSpan,w,v] using S.2
    have base : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rw [K] at base
    have R2 : R 1 a (w+kappaVal R x) := (RnKappaIndex.laws hR).between
      base lo hi
    have R3 := (RnKappaIndex.laws hR).trans R2 R1
    have R4 : R 1 (kappaVal R a) (w+lhVal x) := K.symm ▸ R3
    exact ⟨lxa,by simpa only [phaseCrest,phaseSpan,w,v] using (kappaVal_spec hR aA).2.1.2 R4⟩
  · intro S
    have xA := xa.trans aA
    have U := kappaVal_le_lhVal hR xA
    exact ⟨U.trans_lt S.1,(add_le_add_right U _).trans S.2⟩



theorem phase_room_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} {n : ℕ} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : phaseIndex a n≤muVal R a)
    (RA : r<a) (RC : r∈canonicalRange 2) :
    PhaseRoom R a n (r+1) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ phaseIndex b n≤muVal R b ∧ PhaseRoom R b n r := by
  refine ⟨phase_room_successor_reflects hR AH E S RC,?_⟩
  intro D
  have donors (z s : O) (za : z<a) (sr : s≤r) :
      ∃ b,z<b ∧ b<a ∧ IsEps b ∧ phaseIndex b n≤muVal R b ∧ PhaseRoom R b n s := by
    obtain ⟨b,Z,B,eb,mb,rb⟩ := D z za
    exact ⟨b,Z,B,eb,mb,sr.trans_lt rb.1,(add_le_add_right sr _).trans rb.2⟩
  have L (s : O) : s≤r → PhaseRoom R a n s := by
    induction s using Ordinal.lt_wf.induction with
    | h s IH =>
      intro sr
      rcases Ordinal.zero_or_succ_or_isSuccLimit s with R0|⟨c,R1⟩|Lim
      · subst s
        exact phase_room_zero hR AH E S
      · subst s
        have u : c≤r := (Order.lt_succ c).le.trans sr
        simpa only [Order.succ_eq_add_one] using phase_room_successor_of_cofinal hR AH E S
          (IH c (Order.lt_succ c) u) (fun z Z=>donors z c Z u)
      · refine ⟨sr.trans_lt RA,?_⟩
        rw [(Ordinal.isNormal_add_right (phaseCrest R a n)).apply_of_isSuccLimit Lim]
        exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
  exact phase_room_successor_of_cofinal hR AH E S (L r le_rfl) D

theorem phase_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} {n : ℕ} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : phaseIndex a n≤muVal R a)
    (XA : x<a) :
    PhaseRoom R a n (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ phaseIndex b n≤muVal R b ∧ PhaseRoom R b n (kappaVal R x) := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W : lhVal x<a := (lhVal_lt_kappaVal_of_lt hR XA aA).trans_eq K
  have xA := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt XA |>.trans aA
  rw [kappaVal_succ hR xA]
  refine (phase_room_successor_iff_cofinal hR AH E S W (lhVal_mem (XA.trans aA))).trans ?_
  constructor
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,V⟩ := C z za
    have XB : x<b := (le_kappaVal hR (XA.trans aA)).trans
      (kappaVal_le_lhVal hR (XA.trans aA)) |>.trans_lt V.1
    exact ⟨b,Z,B,Bε,Bμ,(phase_room_at_root_iff_wall hR (B.le.trans AH) Bε Bμ XB).2 V⟩
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,V⟩ := C z za
    have XB : x<b := (le_kappaVal hR (XA.trans aA)).trans_lt V.1
    exact ⟨b,Z,B,Bε,Bμ,(phase_room_at_root_iff_wall hR (B.le.trans AH) Bε Bμ XB).1 V⟩

def PhaseCycle (R : Rows) (n : ℕ) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ phaseIndex a n≤muVal R a

abbrev PhaseCycleUpTo (R : Rows) (n : ℕ) (a : O) := {b : O // b≤a ∧ PhaseCycle R n b}

theorem phase_cycle_strict {R : Rows} {n : ℕ} {a : O}
    (P : PhaseCycle R n a) : StrictCycle R a := by
  refine ⟨P.1,P.2.1,?_⟩
  rw [←idx_power P.2.1]
  exact ((isNormal_opow one_lt_omega0).strictMono
    (le_self_add.trans_lt (phaseExp_before_succ a n))).trans_le P.2.2

theorem phase_next_iff_index_lt {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (H : a<A) (E : IsEps a) :
    phaseIndex a (n+1)≤muVal R a ↔ phaseIndex a n<muVal R a := by
  refine ⟨fun N=>?_,phaseIndex_succ_le_of_lt hR H E⟩
  have L : phaseIndex a n<phaseIndex a (n+1) := (isNormal_opow one_lt_omega0).strictMono
    ((lt_add_one (phaseExp a n)).trans_eq (phaseExp_succ a n).symm)
  exact L.trans_le N

theorem phase_cycle_lower {R : Rows} {n : ℕ} {a : O}
    (P : PhaseCycle R (n+1) a) : PhaseCycle R n a := by
  refine ⟨P.1,P.2.1,?_⟩
  have L : phaseIndex a n≤phaseIndex a (n+1) := by
    rw [phaseIndex,phaseIndex,phaseExp_succ]
    exact (isNormal_opow one_lt_omega0).monotone (lt_add_one _).le
  exact L.trans P.2.2

theorem phase_cycle_closed {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n : ℕ, ∀ {a : O}, 0<a → a≤nativeChainIndex 1 →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ PhaseCycle R n b) → PhaseCycle R n a := by
  intro n
  induction n with
  | zero =>
    intro a AP AB C
    have S := strict_cycle_of_cofinal_cycles hR AP AB fun z Z=>by
      obtain ⟨b,L,B,W⟩ := C z Z
      exact ⟨b,L,B,phase_cycle_strict W⟩
    have J := restart_index_admitted hR (AB.trans_lt (nativeChainIndex_lt_A 1)) S.2.1 S.2.2
    exact ⟨AB,S.2.1,by simpa only [phaseIndex,phaseExp,Nat.cast_zero,add_zero,restartIndex] using J⟩
  | succ n IH =>
    intro a AP AB C
    have P := IH AP AB fun z Z=>by
      obtain ⟨b,L,B,W⟩ := C z Z
      exact ⟨b,L,B,phase_cycle_lower W⟩
    have aA := AB.trans_lt (nativeChainIndex_lt_A 1)
    refine ⟨AB,P.2.1,(phase_next_iff_index_lt hR aA P.2.1).2
      ((higher_phase_iff_all_room hR AB P.2.1 P.2.2).2 ?_)⟩
    intro r
    induction r using Ordinal.lt_wf.induction with
    | h r I =>
      intro RA
      rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|L
      · exact phase_room_zero hR AB P.2.1 P.2.2
      · have SA : s<a := (Order.lt_succ s).trans RA
        rw [Order.succ_eq_add_one]
        refine phase_room_successor_of_cofinal hR AB P.2.1 P.2.2
          (I s (Order.lt_succ s) SA) ?_
        intro z ZA
        obtain ⟨b,BZ,BA,B⟩ := C (max z s) (max_lt ZA SA)
        have BS := (le_max_right z s).trans_lt BZ
        have HV := (phase_next_iff_index_lt hR (BA.trans aA) B.2.1).1 B.2.2
        exact ⟨b,(le_max_left _ _).trans_lt BZ,BA,B.2.1,HV.le,
          higher_phase_has_all_room hR B.1 B.2.1 HV BS⟩
      · refine ⟨RA,?_⟩
        rw [(isNormal_add_right (phaseCrest R a n)).apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun u=>(I u.1 u.2 (u.2.trans RA)).2

#print axioms phase_room_at_root_iff_wall
#print axioms phase_wall_index_successor_iff_cofinal
#print axioms phase_cycle_closed
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartSuccessor

import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomRecurrence
import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoomOrder

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomSuccessor
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeWeakCycleRoom DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomRecurrence
open AnswerCoreFirstChainThreshold RnCanonicalValueLimit
noncomputable section
set_option maxHeartbeats 2100000

theorem restart_room_at_root_iff_room_at_wall {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (T : a^ω<muVal R a) (xa : x<a) :
    RestartRoom R a (kappaVal R x) ↔ RestartRoom R a (lhVal x) := by
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have M := restart_index_admitted hR aA E T
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos x with rfl|xp
  · rw [kappaVal_zero hR,lhVal_zero]
  constructor
  · intro S
    have xA := xa.trans aA
    have lxa := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
    let v := nuVal R a (restartIndex a)
    let w := v+a*(a*ω+2)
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
    have hi : w+kappaVal R x≤lhVal a := by simpa only [restartCrest,w,v] using S.2
    have base : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rw [K] at base
    have R2 : R 1 a (w+kappaVal R x) := (RnKappaIndex.laws hR).between
      base lo hi
    have R3 := (RnKappaIndex.laws hR).trans R2 R1
    have R4 : R 1 (kappaVal R a) (w+lhVal x) := K.symm ▸ R3
    exact ⟨lxa,by simpa only [restartCrest,w,v] using (kappaVal_spec hR aA).2.1.2 R4⟩
  · intro S
    have xA := xa.trans aA
    have U := kappaVal_le_lhVal hR xA
    exact ⟨U.trans_lt S.1,(add_le_add_right U _).trans S.2⟩



theorem restart_room_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a)
    (RA : r<a) (RC : r∈canonicalRange 2) :
    RestartRoom R a (r+1) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b r := by
  refine ⟨restart_room_successor_reflects hR AH E S RC,?_⟩
  intro D
  have donors (z s : O) (za : z<a) (sr : s≤r) :
      ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b s := by
    obtain ⟨b,Z,B,eb,mb,rb⟩ := D z za
    exact ⟨b,Z,B,eb,mb,sr.trans_lt rb.1,(add_le_add_right sr _).trans rb.2⟩
  have L (s : O) : s≤r → RestartRoom R a s := by
    induction s using Ordinal.lt_wf.induction with
    | h s IH =>
      intro sr
      rcases Ordinal.zero_or_succ_or_isSuccLimit s with R0|⟨c,R1⟩|Lim
      · subst s
        exact restart_room_zero hR AH E S
      · subst s
        have u : c≤r := (Order.lt_succ c).le.trans sr
        simpa only [Order.succ_eq_add_one] using restart_room_successor_of_cofinal hR AH E S
          (IH c (Order.lt_succ c) u) (fun z Z=>donors z c Z u)
      · refine ⟨sr.trans_lt RA,?_⟩
        rw [(Ordinal.isNormal_add_right (restartCrest R a)).apply_of_isSuccLimit Lim]
        exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
  exact restart_room_successor_of_cofinal hR AH E S (L r le_rfl) D

theorem restart_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a)
    (XA : x<a) :
    RestartRoom R a (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b (kappaVal R x) := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W : lhVal x<a := (lhVal_lt_kappaVal_of_lt hR XA aA).trans_eq K
  have xA := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt XA |>.trans aA
  rw [kappaVal_succ hR xA]
  refine (restart_room_successor_iff_cofinal hR AH E S W (lhVal_mem (XA.trans aA))).trans ?_
  constructor
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,V⟩ := C z za
    have XB : x<b := (le_kappaVal hR (XA.trans aA)).trans
      (kappaVal_le_lhVal hR (XA.trans aA)) |>.trans_lt V.1
    exact ⟨b,Z,B,Bε,Bμ,(restart_room_at_root_iff_room_at_wall hR (B.le.trans AH) Bε Bμ XB).2 V⟩
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,V⟩ := C z za
    have XB : x<b := (le_kappaVal hR (XA.trans aA)).trans_lt V.1
    exact ⟨b,Z,B,Bε,Bμ,(restart_room_at_root_iff_room_at_wall hR (B.le.trans AH) Bε Bμ XB).1 V⟩

theorem cofinal_strict_cycles_supply_strict {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (S : ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b) :
    a^ω<muVal R a := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W := cofinal_weak_cycle_hosts_supply_limit hR AH E (fun z Z=>by
    obtain ⟨b,L,B,EB,SB⟩ := S z Z
    exact ⟨b,L,B,EB,SB.le⟩)
  have C : ∀ r<a, Room R a r := by
    intro r
    induction r using Ordinal.lt_wf.induction with
    | h r IH =>
      intro RA
      rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨k,rfl⟩|L
      · exact ⟨(one_lt_of_eps E).pos,(add_le_add_right
          (add_le_add_right (show (0:O)≤1 from zero_le) _) _).trans (room_of_one hR aA E K W).2⟩
      · have KR := (Order.lt_succ k).trans RA
        rw [Order.succ_eq_add_one]
        refine cycle_limit_room_succ_of_cofinal hR aA E K W (IH k (Order.lt_succ k) KR)
          (fun z Z=>?_ )
        obtain ⟨b,H,BA,EB,SB⟩ := S (max z k) (max_lt Z KR)
        have KBH := BA.le.trans AH
        exact ⟨b,(le_max_left _ _).trans_lt H,BA,EB,
          HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR KBH EB,
          (idx_power EB).trans_le SB.le,strict_cycle_has_all_room hR KBH EB SB
            ((le_max_right _ _).trans_lt H)⟩
      · refine ⟨RA,?_⟩
        rw [offset,←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit L]
        exact Ordinal.iSup_le fun q=>by simpa only [offset,add_assoc] using (IH q.1 q.2 (q.2.trans RA)).2
  exact (idx_power E).symm.trans_lt (room_strict_if_all hR aA E K W C)

#print axioms restart_room_at_root_iff_room_at_wall
#print axioms restart_wall_index_successor_iff_cofinal
#print axioms cofinal_strict_cycles_supply_strict
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomSuccessor

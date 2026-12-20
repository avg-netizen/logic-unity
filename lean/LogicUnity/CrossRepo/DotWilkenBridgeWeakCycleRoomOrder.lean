import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoomOrder
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeWeakCycleRoom DotWilkenBridgeStrictCycleReflection
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open AnswerCoreFirstChainThreshold RnCanonicalValueLimit Proofs.N27 Proofs.N61
noncomputable section
set_option maxHeartbeats 2000000
theorem weak_cycle_room_at_root_iff_room_at_wall {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (T : a^ω≤muVal R a) (xp : 0<x) (xa : x<a) :
    Room R a (kappaVal R x) ↔ Room R a (lhVal x) := by
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have M : idx a≤muVal R a := (idx_power E).trans_le T
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  constructor
  · intro S
    have xA := xa.trans aA
    have lxa := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
    let v := nuVal R a (idx a)
    let w := v+a*(a*ω+1)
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
    have hi : w+kappaVal R x≤lhVal a := by simpa only [offset,w,add_assoc] using S.2
    have base : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rw [K] at base
    have R2 : R 1 a (w+kappaVal R x) := (RnKappaIndex.laws hR).between
      base lo hi
    have R3 := (RnKappaIndex.laws hR).trans R2 R1
    have R4 : R 1 (kappaVal R a) (w+lhVal x) := K.symm ▸ R3
    exact ⟨lxa,by simpa only [offset,w,add_assoc] using (kappaVal_spec hR aA).2.1.2 R4⟩
  · intro S
    have xA := xa.trans aA
    have U := kappaVal_le_lhVal hR xA
    exact ⟨U.trans_lt S.1,(add_le_add_right (add_le_add_right U _) _).trans S.2⟩


theorem weak_cycle_room_successor_iff_cofinal {R : Rows}
    (hR : presents (·≤2) false R) {a r : O}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (M : a^ω≤muVal R a) (rp : 0<r) (ra : r<a) (rC : r ∈ canonicalRange 2) :
    Room R a (r+1) ↔
      ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω≤muVal R b ∧ Room R b r := by
  constructor
  · intro S
    rcases M.lt_or_eq with LT|EQ
    · intro z za
      obtain ⟨b,bz,ba,BE,H⟩ := strict_cycle_has_cofinal_donors hR aH E LT (max z r) r (max_lt za ra) ra
      refine ⟨b,(le_max_left z r).trans_lt bz,ba,BE,?_,?_⟩
      · exact H.elim le_of_lt (fun Z=>Z.1.ge)
      · exact H.elim (fun Z=>strict_cycle_has_all_room hR (ba.le.trans aH) BE Z ((le_max_right z r).trans_lt bz)) And.right
    · exact exact_cycle_room_reflects_to_weak_carriers hR aH E EQ.symm rp rC S
  · intro D
    have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
    have H : idx a≤muVal R a := (idx_power E).trans_le M
    have donors (z s : O) (za : z<a) (sr : s≤r) :
        ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
          idx b≤muVal R b ∧ Room R b s := by
      obtain ⟨b,Z,B,eb,mb,rb⟩ := D z za
      refine ⟨b,Z,B,eb,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one
        hR (B.le.trans aH) eb,(idx_power eb).trans_le mb,sr.trans_lt rb.1,?_⟩
      exact (add_le_add_right (add_le_add_right sr _) _).trans rb.2
    have L (s : O) : s≤r → Room R a s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with R0|⟨c,R1⟩|Lim
        · subst s
          exact ⟨zero_le.trans_lt ra,
            (add_le_add_right (add_le_add_right (show (0:O)≤1 from zero_le) _) _).trans
              (room_of_one hR aA E K H).2⟩
        · subst s
          have u : c≤r := (Order.lt_succ c).le.trans sr
          simpa only [Order.succ_eq_add_one] using cycle_limit_room_succ_of_cofinal hR aA E K H
            (IH c (Order.lt_succ c) u) (fun z Z=>donors z c Z u)
        · refine ⟨sr.trans_lt ra,?_⟩
          rw [offset,←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>by simpa only [offset,add_assoc] using
            (IH q.1 q.2 (q.2.le.trans sr)).2
    exact cycle_limit_room_succ_of_cofinal hR aA E K H (L r le_rfl) (fun z Z=>donors z r Z le_rfl)


/-- The successor operation on native wall indices is literally the
order-derived-set operation on all weak-cycle carriers. -/
theorem weak_cycle_wall_index_successor_iff_cofinal {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (M : a^ω≤muVal R a) (xp : 0<x) (xa : x<a) :
    Room R a (kappaVal R (x+1)) ↔
      ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω≤muVal R b ∧ Room R b (kappaVal R x) := by
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have W : lhVal x<a := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
  have rx := xp.trans_le (le_kappaVal hR (xa.trans aA)) |>.trans_le (kappaVal_le_lhVal hR (xa.trans aA))
  have xA := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt xa |>.trans aA
  rw [kappaVal_succ hR xA]
  refine (weak_cycle_room_successor_iff_cofinal hR aH E M rx W (lhVal_mem (xa.trans aA))).trans ?_
  constructor
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,S⟩ := C z za
    have xa' : x<b := (le_kappaVal hR (xa.trans aA)).trans
      (kappaVal_le_lhVal hR (xa.trans aA)) |>.trans_lt S.1
    exact ⟨b,Z,B,Bε,Bμ,(weak_cycle_room_at_root_iff_room_at_wall
      hR (B.le.trans aH) Bε Bμ xp xa').2 S⟩
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,S⟩ := C z za
    have xa' : x<b := (le_kappaVal hR (xa.trans aA)).trans_lt S.1
    exact ⟨b,Z,B,Bε,Bμ,(weak_cycle_room_at_root_iff_room_at_wall
      hR (B.le.trans aH) Bε Bμ xp xa').1 S⟩

#print axioms weak_cycle_room_at_root_iff_room_at_wall
#print axioms weak_cycle_room_successor_iff_cofinal
#print axioms weak_cycle_wall_index_successor_iff_cofinal
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoomOrder

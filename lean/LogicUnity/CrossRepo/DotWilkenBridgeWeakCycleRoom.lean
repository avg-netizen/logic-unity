import LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity
import LogicUnity.CrossRepo.DotWilkenBridgeNextCycleNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeStrictCycleReflection

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoom
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeNativeCellFold RnTernaryVeblen
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeInclusiveRoomDemand DotWilkenBridgeNativeResidualUsesEarlierWall
open DotWilkenBridgeLeastNativeRoomWall DotWilkenBridgeSeededTailNormalize
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open AnswerCoreFirstChainThreshold
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
open DotWilkenBridgeAnchoredRoomReverse
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeEpsilonHull hiding O
open WilkenBridgeCodeSupplyAndSecondLandmark DotWilkenBridgeRestartAccumulation
open private markMult markMult_fits markMult_high markMult_at from LogicUnity.CrossRepo.DotWilkenBridgeRestartAccumulation
noncomputable section
set_option maxHeartbeats 3200000

/-- A strict native μ-carrier has room for its entire base in the
nonterminal limit-power bar, not just the eventual terminal ν bar. -/
theorem strict_cycle_has_all_room {R : Rows}
    (hR : presents (·≤2) false R) {a r : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (H : a^ω<muVal R a) (RA : r<a) :
    Room R a r := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Q : idx a<muVal R a := (idx_power E).trans_lt H
  have W := powerCap_image hR aA E Q
  rw [powerCap_cycle_limit_exact hR aA E Q,←add_zero (a*(a*ω+2)),
    lift_mul_add a1.pos,kappaVal_zero hR,add_zero,K] at W
  have ED := (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt Q)).1.2
  refine ⟨RA,?_⟩
  rw [offset,←add_assoc]
  have I : nuVal R a (idx a)+a*(a*ω+1)+a=nuVal R a (idx a+1) := by
    rw [add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    exact W
  exact (((add_lt_add_iff_left _).2 RA).trans_eq I).le.trans ED

theorem exact_normalized_anchor_payload_in_room {R : Rows}
    (hR : presents (·≤2) false R) {a e x y z s m : O} {Y : Finset O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (M : muVal R a=idx a)
    (xC : x∈CompI R a) (d : kappaVal R a∣x) (T : Tail4 R x y z s)
    (se : s≤e) (eL : e≤lhVal a) {f : O→O}
    (G : SeedMap R Y f) (P : ∀ p∈Y,s≤f p ∧ f p≤e)
    (F : ∀ f : O→O, SeedMap R Y f → (∀ p∈Y,0<f p) →
      ∀ t : O,(∀ p∈Y,f p≤t) → m≤t) :
    Room R a m := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let w := crest R a
  have Ws : w+1≤s := by
    have W := exact_power_tail_lower hR aA E M xC d T
    rw [K,M] at W
    simpa only [w,crest,offset,add_zero] using W
  have we : w≤e := (le_self_add.trans Ws).trans se
  have WC : lhVal a<w+a := by
    by_contra! C
    have a1 := one_lt_of_eps E
    have V := (nuVal_mem_nuSet hR a1 aA (admissible_epsilon E).2 M.ge).1.2
    have Eq : liftChart R a (nuVal R a (idx a)) (a*(a*ω+2))=w+a := by
      rw [←add_zero (a*(a*ω+2)),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,K]
      dsimp only [w,crest,offset,add_zero]
      simp only [add_zero]
      change nuVal R a (idx a)+a*(a*ω+2)=nuVal R a (idx a)+a*(a*ω+1)+a
      rw [add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    rw [←Eq] at C
    have U := (chart_adjunction hR aA E V).1 C
    have T := (terminalCap_cycle_limit_exact_bounds hR aA E (show (ω:O)^(a*ω)=muVal R a from M.symm)).2
    change a*(a*ω+2)≤lowerChart R a (nuVal R a ((ω:O)^(a*ω))) (lhVal a) at U
    exact T.not_ge U
  have wl : e-w<a := (add_lt_add_iff_left w).1
    ((Ordinal.add_sub_cancel_of_le we).trans_lt (eL.trans_lt WC))
  have wd : a∣w := by
    have nv := (nuVal_mem_nuSet hR (one_lt_of_eps E) aA (admissible_epsilon E).2 M.ge).2.1
    rw [K] at nv
    change a∣nuVal R a (idx a)+offset a 0
    rw [offset,add_zero]
    exact dvd_add nv (dvd_mul_right _ _)
  obtain ⟨j,J⟩ := wd
  let g (p : O) : O := f p-w
  have gE (p : O) (P' : p∈Y) : w+g p=f p :=
    Ordinal.add_sub_cancel_of_le ((le_self_add.trans Ws).trans (P p P').1)
  have gL (p : O) (P' : p∈Y) : g p≤e-w :=
    (add_le_add_iff_left w).1 ((gE p P').trans_le
      ((P p P').2.trans_eq (Ordinal.add_sub_cancel_of_le we).symm))
  have g0 (p : O) (P' : p∈Y) : 0<g p :=
    (add_lt_add_iff_left w).1 (by
      rw [add_zero,gE p P']
      exact (lt_add_one w).trans_le (Ws.trans (P p P').1))
  have g_lt (p : O) (P' : p∈Y) (q : O) (Q : q∈Y) (L : p<q) : g p<g q :=
    (add_lt_add_iff_left w).1 ((gE p P').trans_lt ((G.1 p P' q Q L).trans_eq (gE q Q).symm))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have GG : SeedMap R Y g := by
    refine ⟨g_lt,?_,?_⟩
    · intro p P' q Q L V
      have U := G.2.1 p P' q Q L V
      rw [←gE p P',←gE q Q,J,←K] at U
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (g0 p P') (g_lt p P' q Q L).le
        ((gL q Q).trans_lt wl |>.le.trans_eq K.symm)).1.1 U
    · intro p P' q Q L V
      have U := G.2.2 p P' q Q L V
      rw [←gE p P',←gE q Q,J,←K] at U
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (g0 p P') (g_lt p P' q Q L).le
        ((gL q Q).trans_lt wl |>.le.trans_eq K.symm)).2.1 U
  have me : m≤e-w := F g GG g0 _ gL
  have W : w+m≤e := (add_le_add_iff_left w).2 me |>.trans_eq (Ordinal.add_sub_cancel_of_le we)
  exact ⟨me.trans_lt wl,by simpa only [w,crest,offset,add_zero,add_assoc] using W.trans eL⟩

theorem exact_cycle_room_reflects_to_weak_carriers {R : Rows}
    (hR : presents (·≤2) false R) {a r : O}
    (aH : a≤nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=a^ω) (rp : 0<r) (rC : r ∈ canonicalRange 2)
    (S : Room R a (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω≤muVal R b ∧ Room R b r := by
  intro z za
  have rA0 : r<a := (lt_add_one r).trans S.1
  let q := max z r
  have qa := max_lt za rA0
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have za' : q+1<a := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt qa
  have zA := za'.trans aA
  have lz : lhVal (q+1)<a := (lhVal_lt_kappaVal_of_lt hR za' aA).trans_eq K
  obtain ⟨Z,ZB,LZ⟩ := canonical_positive_seed_rank hR (lhVal_mem zA) lz
  have rA := (lt_add_one r).trans S.1
  obtain ⟨Y,YB,LY⟩ :=
    canonical_positive_seed_rank hR rC (lt_add_one r)
  let t := crest R a+r
  have U : Room R a r := ⟨rA,(add_le_add_right (add_le_add_right (lt_add_one r).le _) _).trans S.2⟩
  have UL : t<lhVal a := by
    change crest R a+r<lhVal a
    calc
      crest R a+r < crest R a+(r+1) := (add_lt_add_iff_left _).2 (lt_add_one r)
      _ ≤ lhVal a := by simpa only [crest,offset,add_zero,add_assoc] using S.2
  have T : AnchoredTail R Y Z t := exact_cycle_realizes_anchored_tail_demand hR aA E K M U rp Y Z
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB
  have C : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
  rw [K] at C
  obtain ⟨e,ea,J⟩ := reflect_anchored_tail_below_reaching_root hR C UL T
  let u := sInf {u | AnchoredTail R Y Z u}
  have P : IsLeast {u | AnchoredTail R Y Z u} u := isLeast_csInf ⟨e,J⟩
  have ua := (P.2 J).trans_lt ea
  obtain ⟨b,BH,B,bA,uL,bK,x,y,v,s,X,Gd,TT,se,f,FF,FP,g,G,Gp⟩ :=
    least_anchored_tail_normalizes hR (ua.trans_le aH) P
  have ba : b<a := ((le_kappaVal hR bA).trans_lt bK).trans ua
  have D := LZ g G (fun p I=>zero_le.trans_lt (Gp p I).1) _ (fun p I=>(Gp p I).2)
  have qb : q<b := by
    by_contra! R0
    exact (lhVal_strictMono (R0.trans_lt (lt_add_one q)) zA).not_ge (D.trans uL)
  have BM := (grid_root_pure_limit_tail_gate hR bA B).2 ⟨x,X,Gd,y,v,s,TT⟩
  have BW : b^ω≤muVal R b := (idx_power B).symm.trans_le BM
  refine ⟨b,(le_max_left z r).trans_lt qb,ba,B,BW,?_⟩
  rcases BW.lt_or_eq with LT|EQ
  · exact strict_cycle_has_all_room hR BH.le B LT ((le_max_right z r).trans_lt qb)
  · exact exact_normalized_anchor_payload_in_room hR BH.le B (EQ.symm.trans (idx_power B).symm)
      X Gd TT se uL FF FP LY

theorem cofinal_weak_cycle_hosts_supply_limit {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (ah : a≤nativeChainIndex 1) (E : IsEps a)
    (S : ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω≤muVal R b) :
    idx a≤muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have a1 := one_lt_of_eps E
  have a2 : (2:O)<a := (by simpa only [Nat.cast_two] using
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E))
  have P (n : Nat) : a^((n+1:ℕ):O)≤muVal R a := by
    let t : Code := .cons (markMult n) (.low 0)
    have Tf : Fits a 2 t := .cons (markMult_fits a n) (.low (by norm_num))
      (markMult_high n) (fun h=>False.elim h)
    have val {b : O} (Eb : IsEps b) : atBase b t=(ω:O)^(b*((n+1:ℕ):O)) := by
      change (ω:O)^atBase b (markMult n)+0=_
      rw [add_zero,markMult_at Eb]
    have Supply : CodeSupply R a t := by
      intro z Z
      obtain ⟨b,bz,ba,Eb,Mu⟩ := S z Z
      have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (ba.le.trans ah) Eb
      refine ⟨b,bz,ba,Eb,Kb,?_⟩
      rw [val Eb,opow_mul,Eb]
      exact ((isNormal_opow (one_lt_of_eps Eb)).strictMono (natCast_lt_omega0 _)).trans_le Mu
    have N := code_supply_forces_opow_le hR aA E K (by norm_num : (0:O)<2) a2 Tf
      ⟨a*((n+1:ℕ):O),(val E).symm⟩ Supply
    rwa [val E,opow_mul,E] at N
  rw [idx_power E,(isNormal_opow a1).apply_of_isSuccLimit isSuccLimit_omega0]
  apply Ordinal.iSup_le
  intro x
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 x.2
  rw [N]
  exact ((isNormal_opow a1).monotone (by exact_mod_cast Nat.le_succ n)).trans (P n)


#print axioms cofinal_weak_cycle_hosts_supply_limit
#print axioms strict_cycle_has_all_room
#print axioms exact_normalized_anchor_payload_in_room
#print axioms exact_cycle_room_reflects_to_weak_carriers
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleRoom

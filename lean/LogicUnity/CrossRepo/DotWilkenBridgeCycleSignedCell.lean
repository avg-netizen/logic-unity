import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenBridgeTailNestedRank
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleSignedCell
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnCarlsonRecurrence Proofs.N27 Proofs.N61
open RnCarlsonIncompressible RnCarlsonRow2Recurrence RnKappaRecursion DotWilkenHeight
open DotWilkenBridgeMarkedNativeCut DotWilkenBridgeNativeCellFold
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection (Q fan_yields_Q)
open RnTernaryVeblen (tveb)
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 2100000

private theorem q_before_omega {a : O} (E : IsEps a) (n k : ℕ) :
    a*((n+1:ℕ):O)+(k:O)<a*ω := by
  have ap := (one_lt_of_eps E).pos
  have T : (k:O)<a := (natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self E)
  have L : a*((n+1:ℕ):O)+(k:O)<a*((n+1+1:ℕ):O) := by
    rw [show ((n+1+1:ℕ):O)=((n+1:ℕ):O)+1 from Nat.cast_succ (n+1),mul_add_one]
    exact (add_lt_add_iff_left _).2 T
  exact L.trans ((Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))


open DotWilkenBridgeTailNestedRank
/-- Within one actual terminal bar, install an entire signed finite payload
after a disjoint row-two fan. Every payload point is positively row-one
but negatively row-two from the fixed root. Further actual row-two
targets remain after the payload, for any finite requested count. -/
theorem cycle_bar_preserves_full_signed_payload {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=a^ω) (n : ℕ) :
    ∃ v w d : O, a∣w ∧ v∈CompI R a ∧ Q R (n+1) v w ∧ d=w+a ∧ d<lhVal a ∧ R 1 w d ∧ R 2 v d ∧
      (∀ p, 0<p → p<a → w<w+p ∧ w+p<d ∧ R 1 v (w+p) ∧ ¬R 2 v (w+p)) ∧
      (∀ p q, 0<p → p≤q → q<a → (R 1 (w+p) (w+q) ↔ R 1 p q)) ∧
      (∀ p q, 0<p → p≤q → q<a → (R 2 (w+p) (w+q) ↔ R 2 p q)) ∧
      (∀ k : ℕ, ∃ h : Fin k → O, StrictMono h ∧ ∀ i, d≤h i ∧ R 2 v (h i)) := by
  let η := a*ω
  let ξ := (ω:O)^η
  let v := nuVal R a ξ
  let g := cutGrid R a ξ
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have X : ξ=muVal R a := (idx_power E).trans M.symm
  have room := room_of_one hR aA E K X.le
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have V := nuVal_mem_nuSet hR a1 aA ai X.le
  have gm : StrictMono g := fun i j h=>(add_lt_add_iff_left _).2
    ((Ordinal.isNormal_mul_right kp).strictMono h)
  have g0 : g 0=v := by simp [g,cutGrid,v]
  have wing : g (η+1)≤lhVal a := by
    have H : g (η+1)+1≤lhVal a := by
      simp only [g,cutGrid,K]
      change nuVal R a (idx a)+a*(η+1)+1≤lhVal a
      simpa only [offset,add_assoc] using room.2
    exact le_self_add.trans H
  have bar (i : O) (I : i≤η+1) : g i∈blockJBar R a ξ := by
    rw [blockJBar,if_neg X.not_lt]
    exact ⟨g0.symm.trans_le (gm.monotone zero_le),(gm.monotone I).trans wing⟩
  have row (i : O) (I : i≤η+1) : R 2 v (g i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai X.le).2
      ⟨bar i I,dvd_add V.2.1 (dvd_mul_right _ _)⟩
  have qlim : IsSuccLimit η := by
    rw [show η=(ω:O)^(a+1) by rw [opow_add_one,E]]
    exact RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one _))
  let q := a*((n+1+1:ℕ):O)
  have qη : q<η := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)
  let lo (i : Fin (n+1)) : O := a*((i.val+1:ℕ):O)
  have lo1 (i : Fin (n+1)) : lo i+1<q := by
    have J : lo i≤a*((n+1:ℕ):O) := mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) a
    rw [show q=a*((n+1:ℕ):O)+a by rw [←mul_add_one,Nat.cast_succ]; rfl]
    exact (add_le_add_left J 1).trans_lt ((add_lt_add_iff_left _).2 a1)
  have midQ : Q R (n+1) v (g q) :=
    fan_yields_Q (g0.symm.trans_lt (gm (mul_pos ap (by exact_mod_cast Nat.succ_pos (n+1)))))
      (row _ (qη.le.trans (lt_add_one _).le))
      (fun i=>g (lo i)) (fun i=>g (lo i+1)) (fun i=>by
        have loη : lo i+1≤η+1 := ((lo1 i).trans qη).le.trans (lt_add_one _).le
        exact ⟨g0.symm.trans_lt (gm (mul_pos ap (by exact_mod_cast Nat.succ_pos i.val))),
          gm (lt_add_one _),gm.monotone (lo1 i).le,
          row _ ((lt_add_one _).le.trans loη),row _ loη,
          (native_marked_carry_at_restart hR aA E X.le i.val (bar _ loη)).1⟩)
      (by
        intro i j ij
        apply gm
        have J : lo i≤a*(j.val:O) := mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt ij) a
        change lo i+1<a*((j.val+1:ℕ):O)
        rw [Nat.cast_succ,mul_add_one]
        exact (add_le_add_left J 1).trans_lt ((add_lt_add_iff_left _).2 a1))
  let w := g q
  have N : g (q+1)=w+a := by simp only [g,w,cutGrid,K,mul_add_one,add_assoc]
  obtain ⟨j,J⟩ : a∣w := by
    change a∣v+kappaVal R a*q
    rw [K]
    exact dvd_add (by simpa only [v,K] using V.2.1) (dvd_mul_right _ _)
  have Eq : w=kappaVal R a*j := K.symm ▸ J
  have step := (qlim.add_one_lt qη).le.trans (lt_add_one _).le
  have WW : R 1 w (g (q+1)) := native_marked_carry_at_restart hR aA E X.le (n+1)
      (bar _ step) |>.1
  have wall : g (q+1)<lhVal a := (gm ((qlim.add_one_lt qη).trans (lt_add_one η))).trans_le wing
  refine ⟨v,w,g (q+1),show a∣w from ⟨j,J⟩,V.1,midQ,N,wall,WW,row _ step,?_,?_,?_,?_⟩
  · intro p PP Pa
    have B : w+p<g (q+1) := N.symm ▸ (add_lt_add_iff_left _).2 Pa
    have wp : w < w + p := lt_add_of_pos_right w PP
    have notgrid : ¬ kappaVal R a∣w+p := by
      have bE : w+kappaVal R a=kappaVal R a*(j+1) := by rw [Eq,mul_add_one]
      have BB : w+p<w+kappaVal R a := (add_lt_add_iff_left _).2 (Pa.trans_eq K.symm)
      intro div
      obtain ⟨i,II⟩ := div
      have New : kappaVal R a*j < kappaVal R a*i := Eq.symm.trans_lt (wp.trans_eq II)
      have C : j < i := ((Ordinal.isNormal_mul_right kp).strictMono.lt_iff_lt).1 New
      exact BB.not_ge ((bE.trans_le ((Ordinal.isNormal_mul_right kp).monotone (Order.add_one_le_of_lt C))).trans_eq II.symm)
    refine ⟨wp,B,?_,fun bad=>notgrid ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai X.le).1 bad).2⟩
    have Vw := RnSerialCalibration.rows2_rows1 hR (row _ (qη.le.trans (lt_add_one _).le))
    exact (RnKappaIndex.laws hR).trans Vw ((RnKappaIndex.laws hR).between WW wp.le B.le)
  · intro p q PP pq Qa
    have B := (Qa.trans_eq K.symm).le
    rw [Eq]
    exact (smallInterval_recurrence hR a1 aA ai j p q PP pq B).1
  · intro p q PP pq Qa
    have B := (Qa.trans_eq K.symm).le
    rw [Eq]
    exact (smallInterval_recurrence hR a1 aA ai j p q PP pq B).2
  · intro k
    let f (i : Fin k) := g ((q+1)+(i.val:O))
    refine ⟨f,?_,?_⟩
    · intro i l L
      exact gm ((add_lt_add_iff_left _).2 (by exact_mod_cast L))
    · intro i
      have bound : (q+1)+(i.val:O)≤η+1 := by
        rw [add_assoc,←show ((i.val+1:ℕ):O)=1+(i.val:O) by
          simpa only [Nat.cast_add,Nat.cast_one] using
            congrArg (fun v : ℕ=>(v:O)) (Nat.add_comm i.val 1)]
        exact (q_before_omega E (n+1) (i.val+1)).le.trans (lt_add_one _).le
      exact ⟨gm.monotone le_self_add,row _ bound⟩

open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection)
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)

/-- Pull a whole decorated cell back below the very epsilon that hosts it.
Both internal signs and the split between row-one and row-two neighbours
survive. The earlier cut is fixed, not chosen by the copy. -/
theorem cofinal_signed_mixed_cells_below_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a z : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=a^ω) (Z : z<a) (n : Nat)
    (S : Finset O) (W : ∀ p∈S, 0<p ∧ p<a) :
    ∃ r w d : O, ∃ f : O→O, z<r ∧ Q R (n+1) r w ∧ w<d ∧ d<a ∧
      R 1 w d ∧ R 2 r d ∧
      (∀ p∈S, w<f p ∧ f p<d ∧ R 1 r (f p) ∧ ¬ R 2 r (f p)) ∧
      (∀ p∈S, ∀ q∈S, (f p<f q ↔ p<q)) ∧
      (∀ p∈S, ∀ q∈S, (R 1 (f p) (f q) ↔ R 1 p q) ∧
        (R 2 (f p) (f q) ↔ R 2 p q)) := by
  obtain ⟨v,w,d,_,VC,FW,DA,DL,W1,V2,P,K1,K2,_⟩ :=
    cycle_bar_preserves_full_signed_payload hR aH E M n
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have Ka := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have av : a≤v := Ka ▸ VC.1
  have aL : R 1 a (lhVal a) := by
    have J : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    simpa only [Ka] using J
  have wd : w<d := DA.symm ▸ lt_add_of_pos_right w ((one_lt_of_eps E).pos)
  obtain ⟨T,vT,wT,TB,TP⟩ := Q.cover_support FW
  let U : Finset O := insert z (insert d (T ∪ S.image (w+·)))
  have TU : T⊆U := Finset.subset_union_left.trans
    ((Finset.subset_insert d _).trans (Finset.subset_insert z _))
  have dU : d∈U := by simp [U]
  have zU : z∈U := by simp [U]
  have SP (p : O) (hp : p∈S) : w+p∈U := by
    have B : w+p∈S.image (w+·) := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    exact Finset.subset_insert _ _ (Finset.subset_insert _ _ (Finset.mem_union_right _ B))
  have UB (p : O) (pU : p∈U) : p<lhVal a := by
    rcases Finset.mem_insert.1 pU with rfl|pU
    · exact Z.trans_le (av.trans VC.2)
    rcases Finset.mem_insert.1 pU with rfl|pU
    · exact DL
    rcases Finset.mem_union.1 pU with pT|pS
    · exact (TB p pT).trans_lt (wd.trans DL)
    obtain ⟨s,sS,rfl⟩ := Finset.mem_image.1 pS
    exact (P s (W s sS).1 (W s sS).2).2.1.trans DL
  have ag := RnWilken313.agree hR
  rw [ag.1] at aL
  obtain ⟨g,L,Fx,H⟩ := ((R1_iff_finiteReflection a (lhVal a)).1 aL).2 U UB
  have ORD (p : O) (pU : p∈U) (q : O) (qU : q∈U) :
      g p < g q ↔ p<q := by
    exact (H.2.1 p pU q qU)
  have Q1 (p : O) (pU : p∈U) (q : O) (qU : q∈U) :
      R 1 (g p) (g q) ↔ R 1 p q := by
    rw [ag.1]
    exact H.2.2.1 p pU q qU
  have Q2 (p : O) (pU : p∈U) (q : O) (qU : q∈U) :
      R 2 (g p) (g q) ↔ R 2 p q := by
    rw [ag.2]
    exact H.2.2.2 p pU q qU
  have Fix := Fx z zU Z
  have Oa : z<g v := by
    rw [←Fix]
    exact (ORD z zU v (TU vT)).2 (Z.trans_le av)
  have QW := TP g (show IsCovering R T g from
    ⟨fun p pT q qT=> (ORD p (TU pT) q (TU qT)).2,
      fun p pT q qT=> (Q1 p (TU pT) q (TU qT)).2,
      fun p pT q qT=> (Q2 p (TU pT) q (TU qT)).2⟩)
  refine ⟨g v,g w,g d,fun p=>g (w+p),Oa,QW,(ORD _ (TU wT) _ dU).2 wd,L _ dU,
    (Q1 _ (TU wT) _ dU).2 W1,(Q2 _ (TU vT) _ dU).2 V2,?_,?_,?_⟩
  · intro p pS
    obtain ⟨L,B,R1,R2⟩ := P p (W p pS).1 (W p pS).2
    exact ⟨(ORD _ (TU wT) _ (SP p pS)).2 L,(ORD _ (SP p pS) _ dU).2 B,
      (Q1 _ (TU vT) _ (SP p pS)).2 R1,fun H=>R2 ((Q2 _ (TU vT) _ (SP p pS)).1 H)⟩
  · intro p pS q qS
    exact (ORD _ (SP p pS) _ (SP q qS)).trans (add_lt_add_iff_left _)
  · intro p pS q qS
    by_cases pq : p≤q
    · exact ⟨(Q1 _ (SP p pS) _ (SP q qS)).trans (K1 p q (W p pS).1 pq (W q qS).2),
        (Q2 _ (SP p pS) _ (SP q qS)).trans (K2 p q (W p pS).1 pq (W q qS).2)⟩
    · have N : ¬ w+p≤w+q := fun L=>pq ((add_le_add_iff_left _).1 L)
      exact ⟨(Q1 _ (SP p pS) _ (SP q qS)).trans (iff_of_false
        (fun h=>N (RnSerialCalibration.rows_le hR (by decide) h))
        (fun h=>pq (RnSerialCalibration.rows_le hR (by decide) h))),
        (Q2 _ (SP p pS) _ (SP q qS)).trans (iff_of_false
        (fun h=>N (RnSerialCalibration.rows_le hR (by decide) h))
        (fun h=>pq (RnSerialCalibration.rows_le hR (by decide) h)))⟩

/-- A cycle beyond τ supports cofinally a single linked fan containing any
chosen finite rank depth from the new leaf, with the non-grid signs
checked on both endpoints of the payload. -/
theorem cofinal_nested_tail_fans_below_later_cycle {R : Rows}
    (hR : presents (·≤2) false R) {a z : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (B : RnTernaryVeblen.phiOmega00<a) (M : muVal R a=a^ω) (Z : z<a)
    (n m : Nat) :
    ∃ r w x e d : O, z<r ∧ Q R (n+1) r w ∧ w<x ∧ NestedTail R m x e ∧ e<d ∧ d<a ∧
      R 1 w d ∧ R 2 r d ∧ R 1 r x ∧ R 1 r e ∧ ¬R 2 r x ∧ ¬R 2 r e := by
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  obtain ⟨x,e,X,EB,T⟩ := nested_tail_realized_below_each_later_fixed_epsilon hR aA E K B m
  obtain ⟨S,XS,ES,SBound,ST⟩ := tail_support T
  have C (p : O) (pS : p∈S) : 0<p ∧ p<a :=
    ⟨X.trans_le (SBound p pS).1,(SBound p pS).2.trans_lt EB⟩
  obtain ⟨r,w,d,f,ZR,Fan,_,DA,W1,R2,H,ORD,ROW⟩ :=
    cofinal_signed_mixed_cells_below_cycle hR aH E M Z n S C
  have F : IsCovering R S f :=
    ⟨fun p pS q qS=>(ORD p pS q qS).2,fun p pS q qS=>(ROW p pS q qS).1.2,
      fun p pS q qS=>(ROW p pS q qS).2.2⟩
  obtain ⟨xB,_,x1,x2⟩ := H x XS
  obtain ⟨_,eB,e1,e2⟩ := H e ES
  exact ⟨r,w,f x,f e,d,ZR,Fan,xB,ST f F,eB,DA,W1,R2,x1,e1,x2,e2⟩

#print axioms cycle_bar_preserves_full_signed_payload
#print axioms cofinal_signed_mixed_cells_below_cycle
#print axioms cofinal_nested_tail_fans_below_later_cycle
end
end LogicUnity.CrossRepo.DotWilkenBridgeCycleSignedCell

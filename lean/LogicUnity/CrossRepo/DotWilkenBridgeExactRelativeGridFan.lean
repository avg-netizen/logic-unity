import LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridChainTowers

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactRelativeGridFan
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O rel1 rel1_le rel1_laws rel1_between proper_rel1_dvd admissible_epsilon)
open RnCarlsonRecurrence (exists_add_opow_last)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RelativeMinShift
open NativeMuFirstLevel (nextEps_spec)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRelativeKappaLast
open DotWilkenBridgeEpsilonHullWalls DotWilkenBridgeEpsilonHullReach
open DotWilkenBridgeRelativeGridChainTowers
noncomputable section
set_option maxHeartbeats 1750000

def rootPower (a : O) : Nat→O
  | 0 => a
  | n+1 => a*(ω:O)^rootPower a n

def leastRack (a : O) (n : Nat) : O := relativeWallIndex a (rootPower a n)

theorem rootPower_pos {a : O} (A : (ω:O)^a=a) (n : Nat) : 0<rootPower a n := by
  have ap := (admissible_epsilon A).1.pos
  cases n with
  | zero => exact ap
  | succ n => exact mul_pos ap (opow_pos _ omega0_pos)

theorem rootPower_below {a : O} (A : (ω:O)^a=a) (n : Nat) :
    rootPower a n<nextEps a := by
  induction n with
  | zero => exact lt_nextEps a
  | succ n IH =>
    have E := nextEps_isEps a
    exact (epsMult₁₉ E).1 (lt_nextEps a) (((isNormal_opow one_lt_omega0).strictMono IH).trans_eq E)

theorem leastRack_below {a : O} (A : (ω:O)^a=a) (n : Nat) : leastRack a n<nextEps a :=
  relLh_lt_nextEps (addIndec_of_eps A) (nextEps_spec a) (rootPower_below A n)

theorem leastRack_zero {a : O} (A : (ω:O)^a=a) : leastRack a 0=a := wall_mark A

theorem leastRack_succ {a : O} (A : (ω:O)^a=a) (n : Nat) :
    leastRack a (n+1)=rootPower a (n+1)+leastRack a n :=
  relativeWall_principal_grid A (rootPower_below A (n+1))

theorem leastRack_root_le {a : O} (A : (ω:O)^a=a) (n : Nat) :
    rootPower a n≤leastRack a n := by
  obtain ⟨I,R⟩ := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) (rootPower_below A n)
  exact (le_relKappa I).trans (relKappa_le_relLh (admissible_epsilon A).1.pos R)

theorem relativeWallIndex_strict {a : O} (A : (ω:O)^a=a) {x y : O} (XY : x<y)
    (Y : y<nextEps a) : relativeWallIndex a x<relativeWallIndex a y := by
  obtain ⟨I,R⟩ := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) Y
  have a0 := (admissible_epsilon A).1.pos
  exact (relLh_lt_relKappa_of_lt a0 I XY).trans_le (relKappa_le_relLh a0 R)

theorem grid_chain_minimum_top {a : O} (A : (ω:O)^a=a) :
    ∀ (n : Nat) (l : List O) (z : O), l.length=n+1 → GridChain a l →
        (∀ x∈l,x≤z) → leastRack a n≤z := by
  intro n
  induction n with
  | zero =>
    intro l z N P D
    cases l with
    | nil => simp at N
    | cons x l =>
      have hx : x∈x::l := List.mem_cons_self
      obtain ⟨px,⟨j,J⟩⟩ := P.2 x hx
      have jp : 0<j := pos_iff_ne_zero.2 (fun e=>px.ne' (by simp [J,e]))
      rw [leastRack_zero A]
      exact ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 jp) _)).trans
        (J.symm.trans_le (D x hx))
  | succ n IH =>
    intro l z N P D
    by_cases Z : z<nextEps a
    · cases l with
      | nil => simp at N
      | cons x l =>
        have Len : l.length=n+1 := Nat.succ.inj N
        have hx : x∈x::l := List.mem_cons_self
        have xp := (P.2 x hx).1
        obtain ⟨i,I,J,M⟩ := initial_root A ((D x hx).trans_lt Z)
        let u := relKappa a i
        let w := relativeWallIndex a i
        have ap := (admissible_epsilon A).1.pos
        obtain ⟨Hi,Hw⟩ := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) I
        have R : RnKappaIndex.IsLh (rel1 a) u w := relLh_spec ap Hw
        have Ux : rel1 a u x := rel1_between J M R.1
        have line (y) (hy : y∈l) : x<y ∧ rel1 a x y := (List.pairwise_cons.1 P.1).1 y hy
        have low (y) (hy : y∈l) : u<y := J.trans_lt (line y hy).1
        have up (y) (hy : y∈l) : y≤w := R.2 ((rel1_laws ap).trans Ux (line y hy).2)
        have pick : ∃ y,y∈l := by cases l with | nil=>simp at Len | cons y l=>exact ⟨y,by simp⟩
        obtain ⟨y,hy⟩ := pick
        have dv := proper_rel1_dvd ap (low y hy) ((rel1_laws ap).trans Ux (line y hy).2)
        let f := fun t : O=>t-u
        have F (y) (hy : y∈l) : u+f y=y := Ordinal.add_sub_cancel_of_le (low y hy).le
        have Fpos (y) (hy : y∈l) : 0<f y :=
          pos_iff_ne_zero.2 (fun H=>(low y hy).not_ge (Ordinal.sub_eq_zero_iff_le.1 H))
        have D' : GridChain a (l.map f) := by
          refine ⟨?_,?_⟩
          · apply List.pairwise_map.2
            apply (List.pairwise_cons.1 P.1).2.imp_of_mem
            intro y z hy hz yz
            have Y : f y<f z := (add_lt_add_iff_left u).1 ((F y hy).trans_lt (yz.1.trans_eq (F z hz).symm))
            have L := (min1_shift ap dv (relKappa_min1 Hi) (f z) (f y) (Fpos y hy)).1
            rw [F y hy,F z hz] at L
            exact ⟨Y,L.1 yz.2⟩
          · intro y Y
            obtain ⟨p,hp,rfl⟩ := List.mem_map.1 Y
            exact ⟨Fpos p hp,grid_sub ap (P.2 p (List.mem_cons_of_mem _ hp)).2 dv (low p hp).le⟩
        have LL : (l.map f).length=n+1 := by simpa only [List.length_map] using Len
        have left : leastRack a n≤z-u := IH _ _ LL D' (by
          intro y Y
          obtain ⟨p,hp,rfl⟩ := List.mem_map.1 Y
          exact Ordinal.sub_le.2 ((D p (List.mem_cons_of_mem _ hp)).trans_eq
            (Ordinal.add_sub_cancel_of_le (J.trans (D x hx))).symm))
        have right : leastRack a n≤w-u := IH _ _ LL D' (by
          intro y Y
          obtain ⟨p,hp,rfl⟩ := List.mem_map.1 Y
          exact Ordinal.sub_le.2 ((up p hp).trans_eq (Ordinal.add_sub_cancel_of_le (J.trans M)).symm))
        have ip : 0 < i := by
          apply pos_iff_ne_zero.2
          intro H
          subst i
          rw [relKappa_zero] at J
          unfold relativeWallIndex at M
          rw [relKappa_zero,relLh_zero ap] at M
          exact xp.not_ge M
        obtain ⟨b,e,IE,_⟩ := exists_add_opow_last _ ip
        let p : O := (ω:O)^e
        have PP : IsAddPrincipal p := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
        have bc : b+p<nextEps a := IE.symm.trans_lt I
        have Kp := relativeKappa_add_principal A PP bc
        have Wp := relativeWall_add A bc
        have pu : p≤u := le_add_self.trans_eq (Kp.symm.trans (congrArg (relKappa a) IE.symm))
        have pa : a<p := by
          by_contra! H
          have R : relativeWallIndex a p=p := by
            rcases H.lt_or_eq with L|L
            · exact relativeWall_lt_base A L
            · rw [L,wall_mark A]
          have WU : w=u := by
            change relativeWallIndex a i=relKappa a i
            rw [IE,Wp,R,Kp]
          rw [WU,Ordinal.sub_eq_zero_iff_le.2 le_rfl] at right
          exact ((rootPower_pos A n).trans_le (leastRack_root_le A n)).not_ge right
        have ae : a<e := (opow_lt_opow_iff_right one_lt_omega0).1 (A.trans_lt pa)
        have Ewall := wall_pow A ae.le (le_add_self.trans_lt bc)
        have width : w-u=relativeWallIndex a (e-a) := by
          change relativeWallIndex a i-relKappa a i=_
          rw [IE,Wp,Ewall,←add_assoc,←Kp,Ordinal.add_sub_cancel]
        have ec : e-a<nextEps a := ((Ordinal.sub_le_self _ _).trans
          (Ordinal.right_le_opow e one_lt_omega0)).trans_lt (le_add_self.trans_lt bc)
        have powLe : rootPower a n≤e-a := by
          rw [width] at right
          exact le_of_not_gt fun L=>right.not_gt (relativeWallIndex_strict A L (rootPower_below A n))
        have powU : rootPower a (n+1)≤u := by
          change a*(ω:O)^rootPower a n≤u
          have E : a*(ω:O)^(e-a)=p := by
            nth_rw 1 [←A]
            rw [←opow_add,Ordinal.add_sub_cancel_of_le ae.le]
          exact (mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone powLe) a).trans_eq E |>.trans pu
        rw [leastRack_succ A]
        exact (add_le_add powU left).trans_eq (Ordinal.add_sub_cancel_of_le (J.trans (D x hx)))
    · exact (leastRack_below A (n+1)).le.trans (le_of_not_gt Z)

theorem grid_chain_minimum_attained {a : O} (A : (ω:O)^a=a) :
    ∀ n : Nat,∃ l : List O,l.length=n+1 ∧ GridChain a l ∧ ∀ x∈l,x≤leastRack a n := by
  intro n
  induction n with
  | zero =>
    refine ⟨[a],rfl,⟨by simp,?_⟩,?_⟩
    · intro x h
      simp at h
      subst x
      exact ⟨(admissible_epsilon A).1.pos,dvd_rfl⟩
    · intro x h
      simp at h
      subst x
      rw [leastRack_zero A]
  | succ n IH =>
    obtain ⟨l,len,G,H⟩ := IH
    let p := rootPower a (n+1)
    let e := rootPower a n
    have pE : p=a*(ω:O)^e := rfl
    have a0 := (admissible_epsilon A).1.pos
    have pc := rootPower_below A (n+1)
    have B := belowRelEps_of_lt_nextEps a0 (nextEps_spec a) (pE.symm.trans_lt pc)
    have K := relKappa_mul_opow_eq (addIndec_of_eps A) e B
    have ⟨r,s⟩ := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) (pE.symm.trans_lt pc)
    have R := relLh_spec a0 s
    have W := relativeWall_principal_grid A (pE.symm.trans_lt pc)
    have eq : relLh a (relKappa a (a*(ω:O)^e))=p+leastRack a n := by
      change relativeWallIndex a (a*(ω:O)^e)=_
      rw [W,←pE]
      rfl
    rw [eq,K,←pE] at R
    have Min := K ▸ relKappa_min1 r
    have Min' : RnKappaIndex.Min1 (rel1 a) p := pE.symm ▸ Min
    let f := fun x=>p+x
    refine ⟨p::l.map f,by simp [len],⟨?_,?_⟩,?_⟩
    · refine List.pairwise_cons.2 ⟨?_,?_⟩
      · intro x X
        obtain ⟨y,Y,rfl⟩ := List.mem_map.1 X
        exact ⟨lt_add_of_pos_right _ (G.2 y Y).1,rel1_between le_self_add ((add_le_add_iff_left _).2 (H y Y)) R.1⟩
      · apply List.pairwise_map.2
        apply G.1.imp_of_mem
        intro x y hx hy XY
        exact ⟨(add_lt_add_iff_left _).2 XY.1,
          ((min1_shift a0 (pE.symm ▸ dvd_mul_right a ((ω:O)^e)) Min' y x (G.2 x hx).1).1).2 XY.2⟩
    · intro x X
      rcases List.mem_cons.1 X with rfl|X
      · exact ⟨rootPower_pos A (n+1),⟨_,pE⟩⟩
      · obtain ⟨y,Y,rfl⟩ := List.mem_map.1 X
        exact ⟨(rootPower_pos A (n+1)).trans_le le_self_add,dvd_add ⟨_,pE⟩ (G.2 y Y).2⟩
    · intro x X
      rw [leastRack_succ A]
      rcases List.mem_cons.1 X with rfl|X
      · exact le_self_add
      · obtain ⟨y,Y,rfl⟩ := List.mem_map.1 X
        exact (add_le_add_iff_left _).2 (H y Y)

#print axioms grid_chain_minimum_top
#print axioms grid_chain_minimum_attained
end
end LogicUnity.CrossRepo.DotWilkenBridgeExactRelativeGridFan

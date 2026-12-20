import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleLocalRankTransfer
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


private theorem map_q {R : Rows} {f : O→O} (F : StrictMono f) {l h : O}
    (K : ∀ x y, l≤x → x≤y → y≤h → R 1 x y → R 1 (f x) (f y))
    (L : ∀ x y, l≤x → x≤y → y≤h → R 2 x y → R 2 (f x) (f y)) :
    ∀ {n x y}, l≤x → y≤h → Q R n x y → Q R n (f x) (f y)
  | 0,x,y,X,Y,T=>⟨F T.1,L x y X T.1.le Y T.2⟩
  | _+1,x,y,X,Y,⟨⟨d,⟨c,P,C,W⟩,V,D⟩,H⟩=>
    ⟨⟨f d,⟨f c,map_q F K L X ((C.le.trans D).trans Y) P,F C,
      K c d (X.trans P.lt.le) C.le (D.trans Y) W⟩,
       L x d X (P.lt.le.trans C.le) (D.trans Y) V,F.monotone D⟩,
      L x y X (P.lt.le.trans (C.le.trans D)) Y H⟩

private theorem map_succ {R : Rows} {f : O→O} (F : StrictMono f) {l h : O}
    {P : O→O→Prop} (P' : ∀ {x y}, P x y → x<y)
    (Q' : ∀ {x y}, l≤x → y≤h → P x y → P (f x) (f y))
    (L : ∀ x y, l≤x → x≤y → y≤h → R 2 x y → R 2 (f x) (f y)) :
    ∀ {n x y}, l≤x → y≤h → PatSucc R P n x y → PatSucc R P n (f x) (f y) := by
  intro n
  induction n with
  | zero => exact fun X Y H=>Q' X Y H
  | succ n IH =>
    intro x y X Y H
    obtain ⟨⟨d,D,Dy⟩,V⟩ := H
    exact ⟨⟨f d,IH X (Dy.le.trans Y) D,F Dy⟩,
      L x y X ((PatSucc.lt P' D).trans Dy).le Y V⟩


/-- Covariantly transport actual bounded positive pattern data.  The
initial endpoint may be zero: no positive edge of the syntax leaves
that endpoint, so the source for all transported edges is positive. -/
theorem map_cov {R : Rows} {f : O→O} (F : StrictMono f) {h : O}
    (K : ∀ x y, 0<x → x≤y → y≤h → R 1 x y → R 1 (f x) (f y))
    (L : ∀ x y, 0<x → x≤y → y≤h → R 2 x y → R 2 (f x) (f y)) :
    ∀ (t : TTm) {u v}, v≤h → Cov R t u v → Cov R t (f u) (f v)
  | .nil,u,v,_,T=>F.monotone T
  | .zeroNode t r,u,v,H,⟨e,⟨x,X,T,J⟩,V⟩=>
      ⟨f e,⟨f x,F X,map_cov F K L t (V.le.trans H) T,
        K x e (zero_le.trans_lt X) T.le (V.le.trans H) J⟩,map_cov F K L r H V⟩
  | .baseNode j t k b r,u,v,H,⟨e,⟨x,X,⟨d,D,B⟩,J⟩,V⟩=>by
    have xp := zero_le.trans_lt X
    have xh : x≤d := (PatBase.lt D).le
    have dh := B.le.trans (V.le.trans H)
    have P' : ∀ {p q}, PatLim R j t (Cov R t) p q → p<q := PatLim.lt
    have Q' : ∀ {p q}, x≤p → q≤h →
        PatLim R j t (Cov R t) p q → PatLim R j t (Cov R t) (f p) (f q) := by
      intro p q P Q W
      cases t with
      | nil =>
        exact map_q F (fun y z Y=>K y z (xp.trans_le Y))
          (fun y z Y=>L y z (xp.trans_le Y)) P Q W
      | zeroNode b r =>
        obtain ⟨c,M,N,T⟩ := W
        exact ⟨f c,map_q F (fun y z Y=>K y z (xp.trans_le Y))
          (fun y z Y=>L y z (xp.trans_le Y)) P (N.le.trans Q) M,
          map_cov F K L (.zeroNode b r) Q N,
          K c q (xp.trans_le (P.trans M.lt.le)) N.le Q T⟩
      | baseNode j' t' k' b' r' =>
        obtain ⟨c,M,N,T⟩ := W
        exact ⟨f c,map_q F (fun y z Y=>K y z (xp.trans_le Y))
          (fun y z Y=>L y z (xp.trans_le Y)) P (N.le.trans Q) M,
          map_cov F K L (.baseNode j' t' k' b' r') Q N,
          K c q (xp.trans_le (P.trans M.lt.le)) N.le Q T⟩
    have N := map_succ F P' Q' (fun y z Y=>L y z (xp.trans_le Y)) le_rfl dh D
    exact ⟨f e,⟨f x,F X,⟨f d,N,map_cov F K L b (V.le.trans H) B⟩,
      K x e xp (xh.trans B.le) (V.le.trans H) J⟩,map_cov F K L r H V⟩

theorem cycle_bar_supplies_local_rank_pattern {R : Rows}
    (hR : presents (·≤2) false R) {a u : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=a^ω) (n k : ℕ) (t : TTm)
    (U : u<a) (T : Cov R t 0 u) (P : t≠.nil) :
    ∃ v d, v∈CompI R a ∧ PatBase R (n+1) t k v d := by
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
  have LT : w+u<g (q+1) := N.symm ▸ (add_lt_add_iff_left _).2 U
  have CR : R 1 w (w+u) := by
    have G := (native_marked_carry_at_restart hR aA E X.le (n+1)
      (bar _ ((qlim.add_one_lt qη).le.trans (lt_add_one _).le))).1
    exact (RnKappaIndex.laws hR).between G le_self_add LT.le
  have TV : Cov R t w (w+u) := by
    have Map := map_cov (f := fun p=>w+p) (fun _ _ l=>(add_lt_add_iff_left _).2 l)
      (h := u) (fun x y xp xy yH R1=>by
        rw [Eq]
        exact (smallInterval_recurrence hR a1 aA ai j x y xp xy
          ((yH.trans_lt U).le.trans_eq K.symm)).1.2 R1)
      (fun x y xp xy yH R2=>by
        rw [Eq]
        exact (smallInterval_recurrence hR a1 aA ai j x y xp xy
          ((yH.trans_lt U).le.trans_eq K.symm)).2.2 R2) t le_rfl T
    simpa only [add_zero] using Map
  have base : PatLim R (n+1) t (Cov R t) v (w+u) := by
    cases t with
    | nil => exact (P rfl).elim
    | zeroNode b r => exact ⟨w,midQ,TV,CR⟩
    | baseNode j b l d r => exact ⟨w,midQ,TV,CR⟩
  have endP (k : ℕ) :
      PatBase R (n+1) t (k+1) v (g ((q+1)+(k:O))) := by
    have bound (i : ℕ) : (q+1)+(i:O)≤η+1 := by
      rw [add_assoc,←show ((i+1:ℕ):O)=1+(i:O) by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun v : ℕ=>(v:O)) (Nat.add_comm i 1)]
      exact (q_before_omega E (n+1) (i+1)).le.trans (lt_add_one _).le
    induction k with
    | zero => exact ⟨⟨w+u,base,by simpa only [Nat.cast_zero,add_zero] using LT⟩,row _ (bound 0)⟩
    | succ k IH =>
      exact ⟨⟨_,IH,gm ((add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self k))⟩,row _ (bound _)⟩
  cases k with
  | zero => exact ⟨v,w+u,V.1,base⟩
  | succ k => exact ⟨v,_,V.1,endP k⟩

#print axioms map_cov
#print axioms cycle_bar_supplies_local_rank_pattern

open RnIndexOmegaOmega
open RnKappaIndex
open RnCanonicalValueLimit (valueIndex)

theorem exact_cycle_host_divisible_by_every_local_pattern_level {R : Rows}
    (hR : presents (·≤2) false R) {a u : O} (aH : a<nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=a^ω) (n k : ℕ) (t : TTm)
    (U : u<a) (T : Cov R t 0 u) (P : t≠.nil) :
    tveb (n+1) (ω*val t+(k:O)) 0 ∣ a := by
  obtain ⟨v,d,V,T⟩ := cycle_bar_supplies_local_rank_pattern hR aH E M n k t U T P
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have H := kappaVal_spec hR aA
  have Rv := (laws hR).between H.2.1.1 V.1 V.2
  have Rv' := root_le_of Rv
  have Eq : root (R 1) v=kappaVal R a := Rv'.antisymm (le_of_not_gt fun N=>
    H.1 _ N ((laws hR).between (root_mem (laws hR) v) Rv' V.1))
  have L : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,Eq,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  have J := veblen_dvd_idxBelow_patBase hR (V.2.trans_lt (lhVal_lt_coreBound aA)) T
  rwa [L] at J

#print axioms exact_cycle_host_divisible_by_every_local_pattern_level
end
end LogicUnity.CrossRepo.DotWilkenBridgeCycleLocalRankTransfer

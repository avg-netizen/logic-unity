import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalDonors
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps_isEps lt_nextEps nextEps)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 4700000

def GuardedPost (R : Rows) (n : ℕ) (Z : Finset O) (x t : O) : Prop :=
  PostFan R x n t ∧ ∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤t

theorem reflect_guarded_post {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {n : ℕ} {Z : Finset O} (H : R 1 a L) (T : t<L)
    (P : ∃ x,0<x ∧ GuardedPost R n Z x t) :
    ∃ e<a,∃ x,0<x ∧ GuardedPost R n Z x e := by
  obtain ⟨x,X,F,g,G,GB⟩ := P
  obtain ⟨D,DX,DT,B,M⟩ := post_fan_support F
  let Y := (insert (0:O) D) ∪ Z.image g
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_union_left _ (Finset.mem_insert_of_mem U)
  have M0 : (0:O)∈Y := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have MG (u) (U : u∈Z) : g u∈Y := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  have Below (u) (U : u∈Y) : u<L := by
    simp only [Y,Finset.mem_union,Finset.mem_insert,Finset.mem_image] at U
    rcases U with (rfl|U)|⟨v,V,rfl⟩
    · exact X.trans ((post_fan_root_and_rows F).1.trans T)
    · exact (B _ U).2.trans_lt T
    · exact (GB v V).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  refine ⟨f t,FA _ (I DT),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩,
    f∘g,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q J; exact C.1 _ (MG p P) _ (MG q Q) (G.1 p P q Q J)
  · intro p P q Q J R; exact C.2.1 _ (MG p P) _ (MG q Q) (G.2.1 p P q Q J R)
  · intro p P q Q J R; exact C.2.2 _ (MG p P) _ (MG q Q) (G.2.2 p P q Q J R)
  · intro p P
    refine ⟨C.1 _ (I DX) _ (MG p P) (GB p P).1,?_⟩
    rcases (GB p P).2.lt_or_eq with L|L
    · exact (C.1 _ (MG p P) _ (I DT) L).le
    · exact (congrArg f L).le

theorem guarded_post_normalizes_to_host {R : Rows} (hR : presents (·≤2) false R)
    {x t z : O} {n : ℕ} {Z : Finset O} (N : 0<n) (TH : t<nativeChainIndex 1) (X : 0<x) (P : GuardedPost R n Z x t) (ZA : z+1<A) (Rank : SeedRank R Z (lhVal (z+1))) :
    ∃ b<t,z<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b := by
  obtain ⟨P,g,G,GB⟩ := P
  obtain ⟨e,ET,C⟩ := post_fan_base P
  obtain ⟨y,zz,s,d,p,F,DP,PE,_,_,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR TH X (show GridFan R x y zz s 0 d from F)
    ((DP.trans PE).le.trans ET) (post_fan_root_and_rows P).2.2
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨D,DX,DT,Bounds,Map⟩ := post_fan_support P
  have P' : PostFan R v n (t-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨j,J,JP⟩ := post_fan_grid_lower_bound hR AA E W.admitted P'
  have Carry := post_fan_base P'
  have Low : diagonalPower a≤muVal R a := by
    by_contra! Small
    have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1
      (post_fan_root_and_rows P').2.1).1
    have J0 := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
      Cut Small W.admitted Z J
    exact J0.not_ge (le_self_add.trans (le_self_add.trans JP))
  have XT := (post_fan_root_and_rows P).1.le
  have G0 := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have GP (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have GL0 (u) (U : u∈Z) : g u-k≤t-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have C := Rank _ G0 GP _ GL0
  have ZB : z<a := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one z)) ZA).not_ge (C.trans W.endpoint)
  refine ⟨a,W.base_lt,ZB,AH,E,le_of_not_gt ?_⟩
  intro Small
  have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1
    (post_fan_root_and_rows P').2.1).1
  exact (grid_coeff_below_later_finite_diagonal_mode hR AA E N Low Small W.admitted Z J).not_ge JP

theorem strict_post_diagonal_room_has_earlier_donors {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (NP : 0<n) (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Q : postPower a n≤muVal R a) (T : postCrest R a n<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b := by
  intro z ZA
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have z1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ZA
  have K : kappaVal R a=a := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have L := (lhVal_lt_kappaVal_of_lt hR z1 AA).trans_eq K
  obtain ⟨Z,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem (z1.trans AA)) L
  obtain ⟨⟨P,F⟩,_,_⟩ := actual_post_diagonal_fan_at_root hR AH E Q
  let v := nuVal R a (postPower a n)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have D : a∣v := K ▸ (show kappaVal R a∣v from (nuVal_mem_nuSet hR a1 AA ai Q).2.1)
  have A0 : a≤a*postExp a n := by
    conv_lhs => rw [←mul_one a]
    exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one _).bot_lt) a
  have Guard : GuardedPost R n Z v (postCrest R a n) :=
    ⟨F,(v+·),shift_positive_seed_at_grid hR AA E K D ZB,fun u U=>
      ⟨lt_add_of_pos_right _ (ZB u U).1,(add_le_add_iff_left _).2 ((ZB u U).2.le.trans A0)⟩⟩
  have Reach : R 1 a (lhVal a) :=
    Eq.mp (congrArg (fun u : O=>R 1 u (lhVal a)) K) (kappaVal_spec hR AA).2.1.1
  obtain ⟨t,TA,x,X,F⟩ := reflect_guarded_post hR Reach T ⟨v,P,Guard⟩
  obtain ⟨b,BT,ZB,BH,BE,BQ⟩ := guarded_post_normalizes_to_host hR NP (TA.trans_le AH) X F (z1.trans AA) ZR
  exact ⟨b,ZB,BT.trans TA,BH,BE,BQ⟩

theorem post_diagonal_exact_first_host_above_any_floor {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (NP : 0<n) {z a : O}
    (L : IsLeast {b : O | z<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a) :
    muVal R a=postPower a n ∧ lhVal a=postCrest R a n := by
  obtain ⟨ZA,AH,E,Q⟩ := L.1
  obtain ⟨_,T,S⟩ := actual_post_diagonal_fan hR AH E Q
  have No : ¬postCrest R a n<lhVal a := by
    intro C
    obtain ⟨b,ZB,BA,BH,B,Q⟩ := strict_post_diagonal_room_has_earlier_donors hR NP AH E Q C z ZA
    exact BA.not_ge (L.2 ⟨ZB,BH,B,Q⟩)
  exact ⟨(le_of_not_gt fun J=>No (S J)).antisymm Q,(le_of_not_gt No).antisymm T⟩

theorem post_diagonal_exact_hosts_cofinal_below_native_three_chain {R : Rows}
    (hR : presents (·≤2) false R) {n : ℕ} (NP : 0<n) {z : O} (ZH : z<nativeChainIndex 1) :
    ∃ a,IsLeast {b : O | z<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=postPower a n ∧ lhVal a=postCrest R a n := by
  let H := nativeChainIndex 1
  obtain ⟨_,E,M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have H0 : postExp H n<nextEps H := by
    have C := nextEps_isEps H
    exact (principal_of_eps C)
      ((principal_of_eps C) (diagonal_exp_lt_next E) ((natCast_lt_omega0 n).trans
        ((omega0_le_of_opow_self E).trans_lt (lt_nextEps H))))
      (one_lt_of_eps C)
  have HT := ((isNormal_opow one_lt_omega0).strictMono H0).trans_eq (nextEps_isEps H)
  let S := {b : O | z<b ∧ b≤H ∧ IsEps b ∧ postPower b n≤muVal R b}
  have HV : H∈S := ⟨ZH,le_rfl,E,HT.le.trans M⟩
  let a := sInf S
  have L : IsLeast S a := isLeast_csInf ⟨H,HV⟩
  obtain ⟨U,V⟩ := post_diagonal_exact_first_host_above_any_floor hR NP L
  refine ⟨a,L,(L.2 HV).lt_of_ne ?_,U,V⟩
  intro Eeq
  have Q : postPower H n=muVal R H := Eq.mp (congrArg (fun v : O=>postPower v n=muVal R v) Eeq) U.symm
  exact (HT.trans_le M).ne Q

theorem post_diagonal_first_hosts_strictMono {R : Rows} {n m : ℕ} (H : n<m)
    {z a b : O}
    (A : IsLeast {c : O | z<c ∧ c≤nativeChainIndex 1 ∧ IsEps c ∧ postPower c n≤muVal R c} a)
    (B : IsLeast {c : O | z<c ∧ c≤nativeChainIndex 1 ∧ IsEps c ∧ postPower c m≤muVal R c} b)
    (M : muVal R a=postPower a n) : a<b := by
  have Lt : postPower b n<postPower b m := (isNormal_opow one_lt_omega0).strictMono
    ((add_one_le_of_lt ((add_lt_add_iff_left (diagonalExp b)).2
      (show (n:O) < (m:O) by exact_mod_cast H))).trans_lt (lt_add_one _))
  have L := A.2 ⟨B.1.1,B.1.2.1,B.1.2.2.1,Lt.le.trans B.1.2.2.2⟩
  rcases L.lt_or_eq with L|rfl
  · exact L
  · exact ((Lt.trans_le B.1.2.2.2).not_ge M.le).elim

theorem strict_post_room_has_cofinal_exact_donors {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (NP : 0<n) (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Q : postPower a n≤muVal R a) (T : postCrest R a n<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=postPower b n ∧ lhVal b=postCrest R b n := by
  intro z Z
  obtain ⟨b0,Z0,A0,H0,E0,Q0⟩ := strict_post_diagonal_room_has_earlier_donors hR NP AH E Q T z Z
  let S := {b : O | z<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b}
  let b := sInf S
  have B0 : b0∈S := ⟨Z0,H0,E0,Q0⟩
  have L : IsLeast S b := isLeast_csInf ⟨b0,B0⟩
  obtain ⟨M,W⟩ := post_diagonal_exact_first_host_above_any_floor hR NP L
  exact ⟨b,L.1.1,(L.2 B0).trans_lt A0,L.1.2.2.1,M,W⟩

#print axioms reflect_guarded_post
#print axioms guarded_post_normalizes_to_host
#print axioms strict_post_diagonal_room_has_earlier_donors
#print axioms post_diagonal_exact_first_host_above_any_floor
#print axioms post_diagonal_exact_hosts_cofinal_below_native_three_chain
#print axioms post_diagonal_first_hosts_strictMono
#print axioms strict_post_room_has_cofinal_exact_donors
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalDonors

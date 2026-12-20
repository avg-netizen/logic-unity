import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakRealize
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomAligned
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartOrder

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakPhaseAnchor
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnDepthTwo (Ex)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideHeadCells
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeLimitWeakLayer DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeLimitWeakRealize
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeUniformRestartSuccessor DotWilkenBridgeUniformRestartOrder
open DotWilkenBridgeStrictRoomFrame DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeRootedRoofSeed
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3800000

theorem anchor_seed_from_layer_loft {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {P : RoofPredicate} (AH : a < nativeChainIndex 1) (E : IsEps a)
    (X : ∀ R,Ex R (P R)) (T : Transports P)
    (Bare : ∀ R x e,P R x e→WeakBare R x e)
    (Loft : ∀ u e,e < nativeChainIndex 1→Head P R u e→
      ∃ b < e,a ≤ b ∧ ∃ x y,u < x ∧ y < e ∧ R 2 x y ∧ Cell R x y b)
    {ι : Type} {F : ι→O} (FL : ∀ i,F i < a) (Cof : ∀ b < a,∃ i,b < F i)
    (Seeds : ∀ i,WideSeed R (F i)) (W : ∃ e ≤ lhVal a,Head P R 0 e) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  have HC : WideHeadCell R P a := by
    intro u e EH H
    obtain ⟨b,_,BA,x,y,U,Y,Row,C⟩ := Loft u e EH H
    exact ⟨x,y,b,U,Y,BA,Row,C⟩
  obtain ⟨Seed⟩ := wide_seed_from_arbitrary_family hR AH E HC X
    (fun R x e H=>weak_bare_lt (Bare R x e H)) T FL Cof Seeds W
  exact ⟨⟨⟨P,X,T,Bare,fun u e EH H=>by
    obtain ⟨b,BE,BA,_⟩ := Loft u e EH H
    exact BA.trans_lt BE,W⟩,Seed⟩⟩

theorem build_finite_phase_anchor_seed {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AH : a < nativeChainIndex 1) (E : IsEps a)
    (MU : muVal R a=phaseIndex a n)
    (Earlier : ∀ b < a,PhaseCycle R n b→Nonempty (RestartAnchor R b))
    {ι : Type} {F : ι→O} (FL : ∀ i,F i < a) (Cof : ∀ b < a,∃ i,b < F i)
    (Seeds : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  let A : PhaseCycle R n a := ⟨AH.le,E,MU.ge⟩
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have ap := (one_lt_of_eps E).pos
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VX : 0 < nuVal R a (phaseIndex a n) := ap.trans_le (K.symm.trans_le
    (nuVal_mem_nuSet hR a1 aA ai MU.ge).1.1)
  obtain ⟨j,_,⟨f⟩⟩ := exists_phase_cycle_order R n a
  let top : PhaseCycleUpTo R n a := ⟨a,le_rfl,A⟩
  let i := (f top).1
  have iA : i < a := (phase_cycle_position_le_base f top).lt_of_ne fun Eq=>
    MU.not_gt ((phase_cycle_overshoot_iff_position_eq_base hR f top).2 Eq)
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨p,J⟩|L
  · let P := Layer n none
    have Loft (u e : O) (EH : e < nativeChainIndex 1) (H : Head P R u e) :
        ∃ b < e,a ≤ b ∧ ∃ x y,u < x ∧ y < e ∧ R 2 x y ∧ Cell R x y b := by
      obtain ⟨x,U,H⟩ := H
      obtain ⟨y,z,s,Fan,_,Re⟩ := layer_fan H
      obtain ⟨N⟩ := normalized_layer_fan hR EH U Fan le_rfl Re
      refine ⟨N.a,N.base_lt,le_of_not_gt ?_,N.cell⟩
      intro B
      let b : PhaseCycleUpTo R n a := ⟨N.a,B.le,N.phase⟩
      exact (not_lt_zero (Z ▸ (show (f b).1 < i from f.strictMono (show b < top from B))))
    have W : ∃ e ≤ lhVal a,Head P R 0 e :=
      ⟨phaseCrest R a n,by simpa only [add_zero] using (phase_room_zero hR AH.le E MU.ge).2,
        _,VX,actual_bare_layer hR A⟩
    exact anchor_seed_from_layer_loft hR AH E
      (fun R=>layer_ex (fun _ H=>by cases H))
      (layer_moves n none (fun _ H=>by cases H) (fun _ H=>by cases H))
      (fun _ _ _=>layer_bare) Loft FL Cof Seeds W
  · let w : Set.Iio j := ⟨p,(Order.lt_succ p).trans (J.trans_lt (f top).2)⟩
    let q := f.symm w
    have FI : f q=w := f.apply_symm_apply w
    have QT : q < top := (f.symm.strictMono (show w < f top from (Order.lt_succ p).trans_eq J)).trans_eq
      (f.symm_apply_apply top)
    obtain ⟨Q⟩ := Earlier q.1 QT q.2.2
    let P := Layer n (some Q.pred)
    have Loft (u e : O) (EH : e < nativeChainIndex 1) (H : Head P R u e) :
        ∃ b < e,a ≤ b ∧ ∃ x y,u < x ∧ y < e ∧ R 2 x y ∧ Cell R x y b := by
      obtain ⟨x,U,H⟩ := H
      obtain ⟨y,z,s,Fan,Pay,Re⟩ := layer_fan H
      obtain ⟨d,D,⟨xy,yz,zs,sd,Ry,Rz,Rd,Rs⟩⟩ := Fan.core
      obtain ⟨N⟩ := normalized_layer_fan hR EH U Fan le_rfl Re
      obtain ⟨r,RA,Head⟩ := normalized_layer_payload hR EH N Q.moves Q.bare
        ((yz.trans (zs.trans sd)).le.trans D) Pay
      have BQ := (Q.least 0 r (RA.trans (N.base_lt.trans EH)) Head).trans RA
      refine ⟨N.a,N.base_lt,le_of_not_gt ?_,N.cell⟩
      intro B
      let b : PhaseCycleUpTo R n a := ⟨N.a,B.le,N.phase⟩
      have C := f.strictMono (show q < b from BQ)
      rw [FI] at C
      have D' := f.strictMono (show b < top from B)
      exact (show (f b).1 < i from D').not_ge (J ▸ Order.succ_le_of_lt (show p<(f b).1 from C))
    obtain ⟨b,BA,W0⟩ := Q.actual
    have bA := BA.trans_lt ((lhVal_lt_kappaVal_of_lt hR (show q.1 < a from QT) aA).trans_eq K)
    have Proper (R : Rows) (x e : O) (T : Q.pred R x e) := weak_bare_lt (Q.bare R x e T)
    have X (R : Rows) : Ex R (P R) := layer_ex (fun B H=>by
      cases Option.some.inj H
      exact rooted_head_ex (Q.ex R) (fun x e H=>(Proper R x e H).le))
    have Tr : Transports P := layer_moves n (some Q.pred)
      (fun B H=>Option.some.inj H ▸ Q.moves)
      (fun B H=>Option.some.inj H ▸ (fun R x e H=>(Proper R x e H).le))
    have W : ∃ e ≤ lhVal a,Head P R 0 e :=
      ⟨phaseCrest R a n,by simpa only [add_zero] using (phase_room_zero hR AH.le E MU.ge).2,
        _,VX,actual_planted_layer hR Q.ex Proper Q.moves A bA W0⟩
    exact anchor_seed_from_layer_loft hR AH E X Tr (fun _ _ _=>layer_bare) Loft FL Cof Seeds W
  · obtain ⟨β,BI,η,ηP,Align,I,_⟩ := limit_index_aligned_last_power L
    have ηA : η < a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (show (ω:O)^η ≤ i by rw [I]; exact le_add_self)).trans_lt iA
    let w : Set.Iio j := ⟨β,BI.trans (f top).2⟩
    let v := f.symm w
    have FI : f v=w := f.apply_symm_apply w
    have VT : v < top := (f.symm.strictMono (show w < f top from BI)).trans_eq (f.symm_apply_apply top)
    have EarlierCof := (cofinal_phase_cycle_order_iff hR f top (fun _=>True)).2
      ⟨L.pos,fun k K=>by
        let l : Set.Iio j := ⟨k+1,(L.add_one_lt K).trans (f top).2⟩
        exact ⟨l,lt_add_one _,L.add_one_lt K,trivial⟩⟩
    obtain ⟨q,qV,QT,_⟩ := EarlierCof (max v.1 η) (max_lt VT ηA)
    have QL : β≤(f q).1 := by
      have Y := f.strictMono (show v < q from (le_max_left v.1 η).trans_lt qV)
      rw [FI] at Y
      exact Y.le
    have qη : η < q.1 := (le_max_right _ _).trans_lt qV
    obtain ⟨Q⟩ := Earlier q.1 QT q.2.2
    have DV : (ω:O)^η∣i := I.symm ▸ dvd_add Align (dvd_refl _)
    have R0 := (phase_cycle_room_iff_position_divisibility hR f η top ηA).2 (.inr ⟨L.pos,DV⟩)
    have Room := (phase_room_at_root_iff_wall hR AH.le E MU.ge ηA).1 R0
    obtain ⟨θ,Jθ⟩ := exists_add_of_le (one_le_iff_pos.2 ηP)
    obtain ⟨c,PC,D0⟩ := positive_demand_represents_wall hR
      ((le_add_self.trans_eq Jθ.symm).trans_lt (ηA.trans aA))
    have D (t : O) : PositiveCover c R 0 t ↔ lhVal η ≤ t := by
      simpa only [←Jθ] using D0 t
    let P := LayerDemand n (some Q.pred) (PositiveCover c)
    have Loft (u e : O) (EH : e < nativeChainIndex 1) (H : Head P R u e) :
        ∃ b < e,a ≤ b ∧ ∃ x y,u < x ∧ y < e ∧ R 2 x y ∧ Cell R x y b := by
      obtain ⟨x,U,⟨d,Layer0,C⟩,Re⟩ := H
      have de := positive_cover_bounds PC C
      obtain ⟨y,z,s,Fan,Pay,_⟩ := layer_fan Layer0
      obtain ⟨d₀,D0,⟨xy,yz,zs,sd,Ry,Rz,Rd,Rs⟩⟩ := Fan.core
      obtain ⟨N⟩ := normalized_layer_fan hR EH U Fan de Re
      have yd := (yz.trans (zs.trans sd)).le.trans D0
      have xd := xy.le.trans yd
      obtain ⟨b,BA,Head⟩ := normalized_layer_payload hR EH N Q.moves Q.bare (yd.trans de) Pay
      have BQ := (Q.least 0 b (BA.trans (N.base_lt.trans EH)) Head).trans BA
      refine ⟨N.a,N.base_lt,le_of_not_gt ?_,N.cell⟩
      intro B
      let z' : PhaseCycleUpTo R n a := ⟨N.a,B.le,N.phase⟩
      have QZ : (f q).1<(f z').1 := f.strictMono (show q < z' from BQ)
      have ηZ := qη.trans BQ
      obtain ⟨ZH,ZE,ZM⟩ := N.phase
      have RZ : PhaseRoom R N.a n (kappaVal R η) := by
        rcases ZM.lt_or_eq with M|M
        · exact higher_phase_has_all_room hR ZH ZE M
            ((kappaVal_strictMono hR ηZ (ZH.trans_lt (nativeChainIndex_lt_A 1))).trans_eq
             (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ZH ZE))
        · exact (phase_room_at_root_iff_wall hR ZH ZE ZM ηZ).2
            (normalized_layer_residual hR PC D de xd N C M.symm)
      have DV := ((phase_cycle_room_iff_position_divisibility hR f η z' ηZ).1 RZ).resolve_left ηP.ne'
      have Al := aligned_room_next_index (opow_pos η omega0_pos) Align DV.2 (QL.trans_lt QZ)
      exact (show (f z').1 < i from f.strictMono (show z'<top from B)).not_ge (I.trans_le Al)
    obtain ⟨b,BA,W0⟩ := Q.actual
    have bA := BA.trans_lt ((lhVal_lt_kappaVal_of_lt hR (show q.1 < a from QT) aA).trans_eq K)
    have Proper (R : Rows) (x e : O) (T : Q.pred R x e) := weak_bare_lt (Q.bare R x e T)
    have X (R : Rows) : Ex R (P R) := layer_demand_ex (fun B H=>by
      cases Option.some.inj H
      exact rooted_head_ex (Q.ex R) (fun x e H=>(Proper R x e H).le))
      (positive_cover_ex R c) (fun _ _=>positive_cover_bounds PC)
    have Tr : Transports P := layer_demand_moves
      (fun B H=>Option.some.inj H ▸ Q.moves) (positive_cover_transports hR PC)
      (fun B H=>Option.some.inj H ▸ (fun R x e H=>(Proper R x e H).le))
      (fun _ _ _=>positive_cover_bounds PC)
    have W : ∃ e ≤ lhVal a,Head P R 0 e :=
      ⟨_,Room.2,actual_layer_with_positive_demand hR PC D A Room
        (actual_planted_layer hR Q.ex Proper Q.moves A bA W0)⟩
    exact anchor_seed_from_layer_loft hR AH E X Tr
      (fun _ _ _=>layer_demand_bare (fun _ _=>positive_cover_bounds PC)) Loft FL Cof Seeds W

#print axioms anchor_seed_from_layer_loft
#print axioms build_finite_phase_anchor_seed
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakPhaseAnchor

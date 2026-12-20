import LogicUnity.CrossRepo.DotWilkenThirdDiagonalOrder
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalReflect

/-!
# Position divisibility and strict excess in the native bandMode n order

The induction is adapted from `DotWilkenBridgeMixedRoomRank`.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open AnswerCoreFirstChainThreshold
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open RnCarlsonRecurrence
noncomputable section
set_option maxHeartbeats 5500000

abbrev BandCycleUpTo (n : ℕ) (R : Rows) (δ a : O) := {b : O // b≤a ∧ BandHost n R δ b}


private theorem type_Iio_eq_lift (ξ : O) :
    Ordinal.type (· < · : Set.Iio ξ → Set.Iio ξ → Prop) = Ordinal.lift.{1,0} ξ := by
  let e : Set.Iio ξ ≃o ULift.{1,0} ξ.ToType :=
    { toFun := fun x => ULift.up (Ordinal.ToType.mk x)
      invFun := fun x => Ordinal.ToType.mk.symm x.down
      left_inv := fun x => Ordinal.ToType.mk.symm_apply_apply x
      right_inv := fun x => by cases x; simp
      map_rel_iff' := fun {a b} => by
        change (Ordinal.ToType.mk a : ξ.ToType) ≤ Ordinal.ToType.mk b ↔ a ≤ b
        exact Ordinal.ToType.mk.map_rel_iff }
  rw [Ordinal.type_eq.2 ⟨e.toRelIsoLT⟩]
  change Ordinal.type (ULift.down ⁻¹'o (· < · : ξ.ToType → ξ.ToType → Prop)) = Ordinal.lift.{1,0} ξ
  rw [Ordinal.type_ulift,Ordinal.type_toType]

theorem exists_cycle_order (n : ℕ) (R : Rows) (δ : O) (a : O) :
    ∃ j : O, j≤a+1 ∧ Nonempty (BandCycleUpTo n R δ a ≃o Set.Iio j) := by
  let e : (· < · : BandCycleUpTo n R δ a → BandCycleUpTo n R δ a → Prop) ↪r
      (· < · : Set.Iio (a+1) → Set.Iio (a+1) → Prop) :=
    { toFun := fun b=>⟨b.1,Order.lt_add_one_iff.2 b.2.1⟩
      inj' := fun _ _ H=>Subtype.ext (congrArg (fun z : Set.Iio (a+1)=>z.1) H)
      map_rel_iff' := Iff.rfl }
  have H := e.ordinal_type_le.trans_eq (type_Iio_eq_lift (a+1))
  obtain ⟨j,J⟩ := Ordinal.mem_range_lift_of_le H
  refine ⟨j,Ordinal.lift_le.1 (J.symm ▸ H),?_⟩
  exact ⟨OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.1 (J.symm.trans (type_Iio_eq_lift j).symm)))⟩

/-- Cofinality transfers in both directions through the genuine cycle
order. A gap at a limit position would give a smaller cycle at the
supremum, contradicting that there is no missing enumeration position. -/
theorem cofinal_cycle_order_iff {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a j δ : O} (e : BandCycleUpTo n R δ a ≃o Set.Iio j) (b : BandCycleUpTo n R δ a)
    (P : BandCycleUpTo n R δ a→Prop) :
    (∀ z<b.1,∃ c : BandCycleUpTo n R δ a,z<c.1 ∧ c<b ∧ P c) ↔
    ((0:O)<(e b).1 ∧ ∀ i<(e b).1, ∃ k : Set.Iio j,
      i<k.1 ∧ k.1<(e b).1 ∧ P (e.symm k)) := by
  constructor
  · intro C
    obtain ⟨c,_,L,_⟩ := C 0 (one_lt_of_eps b.2.2.2.2.1).pos
    refine ⟨zero_le.trans_lt (e.strictMono L),?_⟩
    intro i I
    let u : Set.Iio j := ⟨i,I.trans (e b).2⟩
    have U : e.symm u<b := e.symm.strictMono (show u<e b from I) |>.trans_eq (e.symm_apply_apply b)
    obtain ⟨c,L,V,D⟩ := C _ U
    have L' : u<e c := by simpa only [e.apply_symm_apply] using (e.strictMono (show e.symm u<c from L))
    exact ⟨e c,L',e.strictMono V,by simpa only [e.symm_apply_apply] using D⟩
  · rintro ⟨P0,C⟩ z Z
    by_contra! N
    let i₀ := (e b).val
    let f (i : Set.Iio i₀) : BandCycleUpTo n R δ a := e.symm ⟨i.1,(show i.1 < i₀ from i.2).trans (e b).2⟩
    have Lt (i : Set.Iio i₀) : f i<b := by
      apply e.strictMono.lt_iff_lt.1
      change e (e.symm (⟨i.1,(show i.1 < i₀ from i.2).trans (e b).2⟩ : Set.Iio j))<e b
      rw [e.apply_symm_apply]
      exact i.2
    have S : IsSuccLimit i₀ := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit i₀ with Z0|⟨u,U⟩|L
      · exact ((show 0< i₀ from P0).ne' Z0).elim
      · obtain ⟨k,Uk,Ki,_⟩ := C u ((Order.lt_succ u).trans_eq U)
        exact ((Order.lt_succ_iff.1 (Ki.trans_eq U.symm)).not_gt Uk).elim
      · exact L
    have ascending (i : Set.Iio i₀) : (f i).1≤z := by
      obtain ⟨k,Ik,Kb,Q⟩ := C i.1 i.2
      have H : e.symm k<b := e.symm.strictMono (show k<e b from Kb) |>.trans_eq (e.symm_apply_apply b)
      have J : f i<e.symm k := e.symm.strictMono (show (⟨i.1,(show i.1 < i₀ from i.2).trans (e b).2⟩ : Set.Iio j)<k from Ik)
      exact le_of_not_gt fun Z=>N _ (show z<(e.symm k).1 from Z.trans J) H Q
    let v : O := ⨆ i : Set.Iio i₀,(f i).1
    have vz : v≤z := Ordinal.iSup_le ascending
    have fv (i : Set.Iio i₀) : (f i).1<v := by
      let u : Set.Iio i₀ := ⟨i.1+1,S.add_one_lt i.2⟩
      have J : f i<f u := e.symm.strictMono (show _ < _ from lt_add_one i.1)
      exact (show (f i).1<(f u).1 from J).trans_le (Ordinal.le_iSup (fun i : Set.Iio i₀=>(f i).1) u)
    have vp : 0<v := (one_lt_of_eps (f ⟨0,P0⟩).2.2.2.2.1).pos.trans (fv ⟨0,P0⟩)
    have vb := vz.trans_lt Z
    have VQ : ∀ w<v,∃ u,w<u ∧ u<v ∧ BandHost n R δ u := by
      intro w W
      obtain ⟨i,I⟩ := Ordinal.lt_iSup_iff.1 W
      exact ⟨(f i).1,I,fv i,(f i).2.2⟩
    have VH := vb.le.trans b.2.2.2.1
    have vC : BandHost n R δ v := band_host_closed hR n δ vp VH
      (threshold_closed hR n vp VH (fun w W=>by
        obtain ⟨u,J,K,L⟩ := VQ w W
        exact ⟨u,J,K,band_host_threshold L⟩)) VQ
    let c : BandCycleUpTo n R δ a := ⟨v,vb.le.trans b.2.1,vC⟩
    have cp : (e c).1< i₀ := e.strictMono (show c<b from vb)
    have Eq : f ⟨(e c).1,cp⟩=c := by simp [f]
    exact ((fv ⟨(e c).1,cp⟩).trans_eq (show v=c.1 from rfl)).not_ge
      (show c.1≤(f ⟨(e c).1,cp⟩).1 by rw [Eq])


theorem shift_index_lt_base {a δ η : O} (E : IsEps a) (D : δ<a) (H : η<a) :
    logend δ+η<a := (principal_of_eps E) ((Wilken2021.logend_le_self δ).trans_lt D) H

theorem cycle_room_iff_position_divisibility {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a j δ : O} (T : BandMarker n R δ) (e : BandCycleUpTo n R δ a ≃o Set.Iio j) :
    ∀ (η : O) (b : BandCycleUpTo n R δ a), η<b.1 →
      (bandRoom n R b.1 δ (kappaVal R (logend δ+η)) ↔
        η=0 ∨ (0<(e b).1 ∧ (ω:O)^η∣(e b).1)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro b lb
    obtain ⟨D,BH,E,M⟩ := b.2.2
    have B := b.2.2
    have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simp only [add_zero,true_or,iff_true]
      exact band_room_mono (T.baseline B)
        (kappaVal_le_lhVal hR ((Wilken2021.logend_le_self δ).trans_lt (D.trans bA)))
    · have X : Order.succ γ=γ+1 := Order.succ_eq_add_one γ
      have L : γ<b.1 := (Order.lt_succ γ).trans lb
      have LA := shift_index_lt_base E D L
      let P (c : BandCycleUpTo n R δ a) := bandRoom n R c.1 δ (kappaVal R (logend δ+γ))
      have F := wall_index_successor_iff_cofinal hR T B LA (le_self_add : logend δ≤logend δ+γ)
      have C := cofinal_cycle_order_iff hR e b P
      have V : logend δ+Order.succ γ=(logend δ+γ)+1 := by rw [X,add_assoc]
      rw [V]
      constructor
      · intro Input
        obtain ⟨p,Cof⟩ := C.1 (fun z Z=>by
          obtain ⟨c,Q,Lc,Hc,Wc⟩ := F.1 Input z Z
          exact ⟨⟨c,Lc.le.trans b.2.1,Hc⟩,Q,Lc,Wc⟩)
        refine .inr ⟨p,?_⟩
        rw [X]
        apply opow_succ_dvd_of_cofinal
        intro i I
        obtain ⟨k,J,Kb,Q⟩ := Cof i I
        have Xc := (le_add_self : γ≤logend δ+γ).trans
          (le_kappaVal hR (LA.trans bA)) |>.trans_lt Q.1
        have H := (IH γ (Order.lt_succ γ) (e.symm k) Xc).1 Q
        refine ⟨k.1,J,Kb,?_⟩
        rcases H with H0|⟨_,H'⟩
        · rw [H0,opow_zero]; exact one_dvd _
        · simpa only [e.apply_symm_apply] using H'
      · intro Input
        have H : (0:O)<(e b).1 ∧ (ω:O)^(γ+1)∣(e b).1 := by
          rcases Input with Z|Input
          · exact ((Order.lt_succ γ).trans_eq Z).not_ge zero_le |>.elim
          · simpa only [X] using Input
        have DV : ((ω:O)^γ*ω)∣(e b).1 := (opow_add_one (ω:O) γ) ▸ H.2
        obtain ⟨_,Cof⟩ := multiples_cofinal (opow_pos γ omega0_pos) H.1 DV
        let Q (c : BandCycleUpTo n R δ a) := (0:O)<(e c).1 ∧ (ω:O)^γ∣(e c).1
        have C' : ∀ z<b.1,∃ c : BandCycleUpTo n R δ a,z<c.1 ∧ c<b ∧ Q c := by
          apply (cofinal_cycle_order_iff hR e b Q).2
          refine ⟨H.1,fun i I=>?_⟩
          obtain ⟨w,iw,wb⟩ := Cof i I
          refine ⟨⟨(ω:O)^γ*w,wb.trans (e b).2⟩,iw,wb,?_⟩
          simpa only [Q,e.apply_symm_apply] using
            (show (0:O)<(ω:O)^γ*w ∧ (ω:O)^γ∣(ω:O)^γ*w from ⟨zero_le.trans_lt iw,dvd_mul_right _ _⟩)
        apply F.2
        intro z Z
        obtain ⟨c,zc,cb,Qc⟩ := C' (max z γ) (max_lt Z L)
        have Hc := (le_max_right z γ).trans_lt zc
        have Tc := (IH γ (Order.lt_succ γ) c Hc).2 (.inr Qc)
        exact ⟨c.1,(le_max_left z γ).trans_lt zc,cb,c.2.2,Tc⟩
    · have X := shift_index_lt_base E D lb
      have KL : kappaVal R (logend δ+η)<b.1 := (kappaVal_strictMono hR X bA).trans_eq K
      constructor
      · intro WR
        have F (γ : O) (L : γ<η) :
            γ=0 ∨ (0<(e b).1 ∧ (ω:O)^γ∣(e b).1) := by
          have V := (kappaVal_strictMono hR ((add_lt_add_iff_left _).2 L) (X.trans bA)).le
          exact (IH γ L b (L.trans lb)).1 (band_room_mono WR V)
        have P0 : 0<(e b).1 := by
          rcases F 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with N|⟨L,_⟩
          · exact (one_ne_zero N).elim
          · exact L
        refine .inr ⟨P0,opow_dvd_of_forall_lt fun γ L=>?_⟩
        rcases F (γ+1) (Lim.add_one_lt L) with N|⟨_,D'⟩
        · exact ((lt_add_one γ).trans_eq N).not_ge zero_le |>.elim
        · exact D'
      · intro H
        have P0 : 0<(e b).1 ∧ (ω:O)^η∣(e b).1 := by
          rcases H with Z|D
          · exact (Lim.pos.ne' Z).elim
          · exact D
        refine ⟨KL,?_⟩
        have XL := isSuccLimit_add (logend δ) Lim
        haveI : Nonempty (Set.Iio (logend δ+η)) := ⟨⟨0,XL.pos⟩⟩
        rw [kappaVal_limit hR XL (X.trans bA),
          (isNormal_add_right (bandCrest n R b.1 δ)).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro v
        have U : v.1 < ⨆ u : Set.Iio η,logend δ+u.1 :=
          v.2.trans_eq ((isNormal_add_right (logend δ)).apply_of_isSuccLimit Lim)
        obtain ⟨u,V⟩ := Ordinal.lt_iSup_iff.1 U
        have WR := (IH u.1 u.2 b (u.2.trans lb)).2
          (.inr ⟨P0.1,(opow_dvd_opow ω u.2.le).trans P0.2⟩)
        exact (((add_le_add_iff_left _).2 (kappaVal_strictMono hR V
          (((add_lt_add_iff_left _).2 u.2).trans (X.trans bA))).le)).trans WR.2

theorem cycle_position_le_base {R : Rows} {n : ℕ} {δ a j : O}
    {e : BandCycleUpTo n R δ a ≃o Set.Iio j} :
    ∀ b : BandCycleUpTo n R δ a,(e b).1≤b.1 := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b IH =>
    by_contra! N
    let i : Set.Iio j := ⟨b.1,N.trans (e b).2⟩
    have B : e.symm i<b := e.symm.strictMono (show i<e b from N) |>.trans_eq (e.symm_apply_apply b)
    have J := IH _ B
    rw [e.apply_symm_apply] at J
    exact B.not_ge J

theorem cycle_overshoot_iff_position_eq_base {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a j δ : O} (T : BandMarker n R δ) (e : BandCycleUpTo n R δ a ≃o Set.Iio j)
    (b : BandCycleUpTo n R δ a) :
    bandMode n b.1 δ<muVal R b.1 ↔ (e b).1=b.1 := by
  obtain ⟨D,BH,E,M⟩ := b.2.2
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have b1 := one_lt_of_eps E
  have lim := NativeMuFirstLevel.eps_limit E b1.pos
  constructor
  · intro S
    apply (cycle_position_le_base b).antisymm
    by_contra! LT
    let i := (e b).1
    have I : i+1<b.1 := lim.add_one_lt LT
    have XS := shift_index_lt_base E D I
    have RS : kappaVal R (logend δ+(i+1))<b.1 := (kappaVal_strictMono hR XS bA).trans_eq K
    have V := (cycle_room_iff_position_divisibility hR T e (i+1) b I).1
      (bandHigher_all_room hR BH E D S RS)
    have Div := (V.resolve_left (lt_add_one i).bot_lt.ne').2
    have iP := (V.resolve_left (lt_add_one i).bot_lt.ne').1
    exact (lt_add_one i).not_ge
      ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd iP.ne' Div))
  · intro EQ
    apply (band_host_overshoot_iff_all_room hR b.2.2).2
    intro r rb
    have D' : (ω:O)^r∣(e b).1 := by
      rw [EQ,←show (ω:O)^b.1=b.1 from E]
      exact opow_dvd_opow ω rb.le
    have V := (cycle_room_iff_position_divisibility hR T e r b rb).2 (.inr ⟨EQ.symm ▸ b1.pos,D'⟩)
    have RR : r≤kappaVal R (logend δ+r) := (le_add_self : r≤logend δ+r).trans
      (le_kappaVal hR ((shift_index_lt_base E D rb).trans bA))
    exact band_room_mono V RR

#print axioms exists_cycle_order
#print axioms cofinal_cycle_order_iff
#print axioms shift_index_lt_base
#print axioms cycle_room_iff_position_divisibility
#print axioms cycle_position_le_base
#print axioms cycle_overshoot_iff_position_eq_base
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence

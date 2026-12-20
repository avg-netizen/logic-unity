import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomSuccessor
import LogicUnity.CrossRepo.DotWilkenBridgeWeakCycleOrder

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOrder
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open AnswerCoreFirstChainThreshold
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
noncomputable section
set_option maxHeartbeats 2200000
def StrictCycle (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ a^ω<muVal R a

abbrev StrictCycleUpTo (R : Rows) (a : O) := {b : O // b≤a ∧ StrictCycle R b}

theorem strict_cycle_of_cofinal_cycles {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (P : 0<a) (B : a≤nativeChainIndex 1)
    (C : ∀ z<a,∃ b,z<b ∧ b<a ∧ StrictCycle R b) : StrictCycle R a := by
  have h : IsSuccLimit a := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with z|⟨x,X⟩|l
    · exact (P.ne' z).elim
    · obtain ⟨b,Z,H,_⟩ := C x ((Order.lt_succ x).trans_eq X)
      exact ((Order.lt_succ_iff.1 (H.trans_eq X.symm)).not_gt Z).elim
    · exact l
  have E : IsEps a := by
    change (ω:O)^a=a
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit h]
      refine Ordinal.iSup_le fun u=>?_
      obtain ⟨b,Z,H,_,Eb,_⟩ := C u.1 u.2
      exact ((isNormal_opow one_lt_omega0).monotone Z.le).trans (Eb.trans_le H.le)
    · exact right_le_opow _ one_lt_omega0
  have L := cofinal_strict_cycles_supply_strict hR B E fun z Z=>by
    obtain ⟨b,zb,ba,_,F,M⟩ := C z Z
    exact ⟨b,zb,ba,F,M⟩
  exact ⟨B,E,L⟩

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

theorem exists_strict_cycle_order (R : Rows) (a : O) :
    ∃ j : O, j≤a+1 ∧ Nonempty (StrictCycleUpTo R a ≃o Set.Iio j) := by
  let e : (· < · : StrictCycleUpTo R a → StrictCycleUpTo R a → Prop) ↪r
      (· < · : Set.Iio (a+1) → Set.Iio (a+1) → Prop) :=
    { toFun := fun b=>⟨b.1,Order.lt_add_one_iff.2 b.2.1⟩
      inj' := fun _ _ H=>Subtype.ext (congrArg (fun z : Set.Iio (a+1)=>z.1) H)
      map_rel_iff' := Iff.rfl }
  have H := e.ordinal_type_le.trans_eq (type_Iio_eq_lift (a+1))
  obtain ⟨j,J⟩ := Ordinal.mem_range_lift_of_le H
  refine ⟨j,Ordinal.lift_le.1 (J.symm ▸ H),?_⟩
  exact ⟨OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.1 (J.symm.trans (type_Iio_eq_lift j).symm)))⟩

/-- Cofinality transfers in both directions through the genuine cycle
order: a gap at a limit position would give a smaller cycle at the
supremum, contradicting that there is no missing enumeration position. -/
theorem cofinal_strict_cycle_order_iff {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} (e : StrictCycleUpTo R a ≃o Set.Iio j) (b : StrictCycleUpTo R a)
    (P : StrictCycleUpTo R a→Prop) :
    (∀ z<b.1,∃ c : StrictCycleUpTo R a,z<c.1 ∧ c<b ∧ P c) ↔
    ((0:O)<(e b).1 ∧ ∀ i<(e b).1, ∃ k : Set.Iio j,
      i<k.1 ∧ k.1<(e b).1 ∧ P (e.symm k)) := by
  constructor
  · intro C
    obtain ⟨c,_,L,_⟩ := C 0 (one_lt_of_eps b.2.2.2.1).pos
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
    let f (i : Set.Iio i₀) : StrictCycleUpTo R a := e.symm ⟨i.1,(show i.1 < i₀ from i.2).trans (e b).2⟩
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
    have vp : 0<v := (one_lt_of_eps (f ⟨0,P0⟩).2.2.2.1).pos.trans (fv ⟨0,P0⟩)
    have vb := vz.trans_lt Z
    have vC : StrictCycle R v := strict_cycle_of_cofinal_cycles hR vp (vb.le.trans b.2.2.1)
      (fun w W=>by
        obtain ⟨i,I⟩ := Ordinal.lt_iSup_iff.1 W
        exact ⟨(f i).1,I,fv i,(f i).2.2⟩)
    let c : StrictCycleUpTo R a := ⟨v,vb.le.trans b.2.1,vC⟩
    have cp : (e c).1< i₀ := e.strictMono (show c<b from vb)
    have Eq : f ⟨(e c).1,cp⟩=c := by simp [f]
    exact ((fv ⟨(e c).1,cp⟩).trans_eq (show v=c.1 from rfl)).not_ge
      (show c.1≤(f ⟨(e c).1,cp⟩).1 by rw [Eq])

#print axioms strict_cycle_of_cofinal_cycles
#print axioms exists_strict_cycle_order
#print axioms cofinal_strict_cycle_order_iff

open DotWilkenBridgeNativeResidualUsesEarlierWall
theorem strict_cycle_room_iff_position_divisibility {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} (e : StrictCycleUpTo R a ≃o Set.Iio j) :
    ∀ (η : O) (b : StrictCycleUpTo R a), η<b.1 →
      (RestartRoom R b.1 (kappaVal R η) ↔
        η=0 ∨ (0<(e b).1 ∧ (ω:O)^η∣(e b).1)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro b lb
    obtain ⟨bB,E,M⟩ := b.2.2
    have bA := bB.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bB E
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simp only [kappaVal_zero hR,true_or,iff_true]
      exact restart_room_zero hR bB E M
    · have X : Order.succ γ=γ+1 := Order.succ_eq_add_one γ
      have L : γ<b.1 := (Order.lt_succ γ).trans lb
      let P (c : StrictCycleUpTo R a) := RestartRoom R c.1 (kappaVal R γ)
      have F := restart_wall_index_successor_iff_cofinal hR bB E M L
      have D := cofinal_strict_cycle_order_iff hR e b P
      constructor
      · intro W
        have W' : RestartRoom R b.1 (kappaVal R (γ+1)) := X ▸ W
        obtain ⟨p,C⟩ := D.1 (fun z Z=>by
          obtain ⟨c,Q,Lc,Fc,Mc,Wc⟩ := F.1 W' z Z
          exact ⟨⟨c,Lc.le.trans b.2.1,Lc.le.trans bB,Fc,Mc⟩,Q,Lc,Wc⟩)
        refine .inr ⟨p,?_⟩
        rw [Order.succ_eq_add_one]
        apply opow_succ_dvd_of_cofinal
        intro i I
        obtain ⟨k,J,Kb,Q⟩ := C i I
        have aC := (e.symm k).2.2.1.trans_lt (nativeChainIndex_lt_A 1)
        have Xc := (le_kappaVal hR (L.trans bA)).trans_lt Q.1
        have H := (IH γ (Order.lt_succ γ) (e.symm k) Xc).1 Q
        refine ⟨k.1,J,Kb,?_⟩
        rcases H with H0|⟨_,H'⟩
        · rw [H0,opow_zero]; exact one_dvd _
        · simpa only [e.apply_symm_apply] using H'
      · intro W
        have H : (0:O)<(e b).1 ∧ (ω:O)^(γ+1) ∣ (e b).1 := by
          rcases W with Z|W
          · exact ((Order.lt_succ γ).trans_eq Z).not_ge zero_le |>.elim
          · simpa only [Order.succ_eq_add_one] using W
        have DV : ((ω:O)^γ*ω) ∣ (e b).1 := (opow_add_one (ω:O) γ) ▸ H.2
        obtain ⟨_,C⟩ := multiples_cofinal (opow_pos γ omega0_pos) H.1 DV
        let Q (c : StrictCycleUpTo R a) := (0:O)<(e c).1 ∧ (ω:O)^γ∣(e c).1
        have C' : ∀ z<b.1, ∃ c : StrictCycleUpTo R a, z<c.1 ∧ c<b ∧ Q c := by
          apply (cofinal_strict_cycle_order_iff hR e b Q).2
          refine ⟨H.1,fun i I=>?_⟩
          obtain ⟨w,iw,wb⟩ := C i I
          refine ⟨⟨(ω:O)^γ*w,wb.trans (e b).2⟩,iw,wb,?_⟩
          simpa only [Q,e.apply_symm_apply] using
            (show (0:O)<(ω:O)^γ*w ∧ (ω:O)^γ∣(ω:O)^γ*w from ⟨zero_le.trans_lt iw,dvd_mul_right _ _⟩)
        have V : RestartRoom R b.1 (kappaVal R (γ+1)) := F.2 (fun z Z=>by
          obtain ⟨c,zc,cb,Qc⟩ := C' (max z γ) (max_lt Z L)
          have Hc := (le_max_right z γ).trans_lt zc
          have Tc := (IH γ (Order.lt_succ γ) c Hc).2 (.inr Qc)
          exact ⟨c.1,(le_max_left z γ).trans_lt zc,cb,c.2.2.2.1,c.2.2.2.2,Tc⟩)
        simpa only [X] using V
    · have KL : kappaVal R η<b.1 := (kappaVal_strictMono hR lb bA).trans_eq K
      constructor
      · intro W
        have F (γ : O) (L : γ<η) :
            γ=0 ∨ (0<(e b).1 ∧ (ω:O)^γ∣(e b).1) := by
          have V := (kappaVal_strictMono hR L (lb.trans bA)).le
          exact (IH γ L b (L.trans lb)).1
            ⟨V.trans_lt W.1,(add_le_add_right V _).trans W.2⟩
        have P0 : 0<(e b).1 := by
          rcases F 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with N|⟨L,_⟩
          · exact (one_ne_zero N).elim
          · exact L
        refine .inr ⟨P0,opow_dvd_of_forall_lt fun γ L=>?_⟩
        rcases F (γ+1) (Lim.add_one_lt L) with N|⟨_,D⟩
        · exact ((lt_add_one γ).trans_eq N).not_ge zero_le |>.elim
        · exact D
      · intro H
        have P0 : 0<(e b).1 ∧ (ω:O)^η∣(e b).1 := by
          rcases H with Z|D
          · exact (Lim.pos.ne' Z).elim
          · exact D
        refine ⟨KL,?_⟩
        haveI : Nonempty (Set.Iio η) := ⟨⟨0,Lim.pos⟩⟩
        rw [kappaVal_limit hR Lim (lb.trans bA),
          (Ordinal.isNormal_add_right (restartCrest R b.1)).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro v
        exact ((IH v.1 v.2 b (v.2.trans lb)).2
          (.inr ⟨P0.1,(opow_dvd_opow ω v.2.le).trans P0.2⟩)).2

theorem strict_cycle_position_le_base {R : Rows}
    {a j : O} (e : StrictCycleUpTo R a ≃o Set.Iio j) :
    ∀ b : StrictCycleUpTo R a, (e b).1≤b.1 := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b IH =>
    by_contra! N
    let i : Set.Iio j := ⟨b.1,N.trans (e b).2⟩
    have B : e.symm i<b := e.symm.strictMono (show i<e b from N) |>.trans_eq (e.symm_apply_apply b)
    have J := IH (e.symm i) B
    rw [e.apply_symm_apply] at J
    exact B.not_ge J

/-- Through the first three-chain, strictness is precisely the fixed
position condition in the genuine order of weak native carriers. -/
theorem strict_cycle_overshoot_iff_position_eq_base {R : Rows}
    (hR : presents (·≤2) false R) {a j : O} (e : StrictCycleUpTo R a ≃o Set.Iio j)
    (b : StrictCycleUpTo R a) :
    restartIndex b.1<muVal R b.1 ↔ (e b).1=b.1 := by
  obtain ⟨BH,E,M⟩ := b.2.2
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have b1 := one_lt_of_eps E
  have lim := NativeMuFirstLevel.eps_limit E b1.pos
  constructor
  · intro S
    apply (strict_cycle_position_le_base e b).antisymm
    by_contra! LT
    let i := (e b).1
    have L : i<b.1 := LT
    have I : i+1<b.1 := lim.add_one_lt L
    have J : i+1<b.1 := I
    have RS : kappaVal R (i+1)<b.1 :=
      (kappaVal_strictMono hR J bA).trans_eq K
    have V := (strict_cycle_room_iff_position_divisibility hR e (i+1) b J).1
      (overshoot_has_all_restart_room hR BH E S RS)
    have Div := (V.resolve_left (lt_add_one i).bot_lt.ne').2
    have iP := (V.resolve_left (lt_add_one i).bot_lt.ne').1
    exact (lt_add_one i).not_ge
      ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd iP.ne' Div))
  · intro EQ
    apply (overshoot_iff_all_restart_room hR BH E M).2
    intro r rb
    have J : r<b.1 := rb
    have D : (ω:O)^r∣(e b).1 := by
      rw [EQ,←show (ω:O)^b.1=b.1 from E]
      exact opow_dvd_opow ω rb.le
    have V := (strict_cycle_room_iff_position_divisibility hR e r b J).2 (.inr ⟨EQ.symm ▸ b1.pos,D⟩)
    have RR : r≤kappaVal R r := le_kappaVal hR (J.trans bA)
    exact ⟨rb,(add_le_add_right RR _).trans V.2⟩

#print axioms strict_cycle_position_le_base
#print axioms strict_cycle_overshoot_iff_position_eq_base

#print axioms strict_cycle_room_iff_position_divisibility
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOrder

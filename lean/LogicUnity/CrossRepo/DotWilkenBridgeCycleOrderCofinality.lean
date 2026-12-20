import LogicUnity.CrossRepo.DotWilkenBridgeFirstOffBranchIsolated
import LogicUnity.CrossRepo.DotWilkenBridgeNativeRoomContinuity
import LogicUnity.CrossRepo.RnWilken2006Veblen

namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeRoomContinuity
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
noncomputable section
set_option maxHeartbeats 1850000

def ExactCycle (R : Rows) (a : O) : Prop :=
  a<FirstChartBeyondCycle R ∧ IsEps a ∧ muVal R a=a^ω

abbrev CycleUpTo (R : Rows) (a : O) := {b : O // b≤a ∧ ExactCycle R b}

theorem cycle_of_cofinal_cycles {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (P : 0<a) (B : a<FirstChartBeyondCycle R)
    (C : ∀ z<a,∃ b,z<b ∧ b<a ∧ ExactCycle R b) : ExactCycle R a := by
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
  have aH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have L := cofinal_exact_cycle_hosts_supply_limit hR aH.le E fun z Z=>by
    obtain ⟨b,zb,ba,_,F,M⟩ := C z Z
    exact ⟨b,zb,ba,F,M⟩
  have U : muVal R a ≤ idx a := le_of_not_gt (fun N=>
    B.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨aA,E,N⟩))
  exact ⟨B,E,(U.antisymm L).trans (idx_power E)⟩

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

theorem exists_cycle_order (R : Rows) (a : O) :
    ∃ j : O, j≤a+1 ∧ Nonempty (CycleUpTo R a ≃o Set.Iio j) := by
  let e : (· < · : CycleUpTo R a → CycleUpTo R a → Prop) ↪r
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
theorem cofinal_cycle_order_iff {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} (e : CycleUpTo R a ≃o Set.Iio j) (b : CycleUpTo R a)
    (P : CycleUpTo R a→Prop) :
    (∀ z<b.1,∃ c : CycleUpTo R a,z<c.1 ∧ c<b ∧ P c) ↔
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
    let f (i : Set.Iio i₀) : CycleUpTo R a := e.symm ⟨i.1,(show i.1 < i₀ from i.2).trans (e b).2⟩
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
    have vC : ExactCycle R v := cycle_of_cofinal_cycles hR vp (vb.trans b.2.2.1)
      (fun w W=>by
        obtain ⟨i,I⟩ := Ordinal.lt_iSup_iff.1 W
        exact ⟨(f i).1,I,fv i,(f i).2.2⟩)
    let c : CycleUpTo R a := ⟨v,vb.le.trans b.2.1,vC⟩
    have cp : (e c).1< i₀ := e.strictMono (show c<b from vb)
    have Eq : f ⟨(e c).1,cp⟩=c := by simp [f]
    exact ((fv ⟨(e c).1,cp⟩).trans_eq (show v=c.1 from rfl)).not_ge
      (show c.1≤(f ⟨(e c).1,cp⟩).1 by rw [Eq])

#print axioms cycle_of_cofinal_cycles
#print axioms exists_cycle_order
#print axioms cofinal_cycle_order_iff

open DotWilkenBridgeAnchoredRoomReverse
open DotWilkenBridgeNativeResidualUsesEarlierWall
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)

private theorem κ_one_shift_pos {η : O} : 0<1+η :=
  zero_lt_one.trans_le le_self_add

theorem cycle_room_iff_position_divisibility {R : Rows} (hR : presents (·≤2) false R)
    {a j : O} (e : CycleUpTo R a ≃o Set.Iio j) :
    ∀ (η : O) (b : CycleUpTo R a), 1+η<b.1 →
      (Room R b.1 (kappaVal R (1+η)) ↔
        η=0 ∨ (0<(e b).1 ∧ (ω:O)^η∣(e b).1)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro b lb
    obtain ⟨bB,E,M⟩ := b.2.2
    have bH := bB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
    have bA := bH.trans (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le E
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simp only [add_zero,kappaVal_one hR,true_or,iff_true]
      exact room_of_one hR bA E K ((idx_power E).trans_le M.ge)
    · have X : 1+Order.succ γ=(1+γ)+1 := by rw [Order.succ_eq_add_one,add_assoc]
      have L : 1+γ<b.1 := (lt_add_one _).trans (X.symm.trans_lt lb)
      let P (c : CycleUpTo R a) := Room R c.1 (kappaVal R (1+γ))
      have F := exact_cycle_wall_index_successor_iff_cofinal hR bB E M κ_one_shift_pos L
      have D := cofinal_cycle_order_iff hR e b P
      constructor
      · intro W
        have W' : Room R b.1 (kappaVal R ((1+γ)+1)) := X ▸ W
        obtain ⟨p,C⟩ := D.1 (fun z Z=>by
          obtain ⟨c,Q,Lc,Fc,Mc,Wc⟩ := F.1 W' z Z
          exact ⟨⟨c,Lc.le.trans b.2.1,Lc.trans bB,Fc,Mc⟩,Q,Lc,Wc⟩)
        refine .inr ⟨p,?_⟩
        rw [Order.succ_eq_add_one]
        apply opow_succ_dvd_of_cofinal
        intro i I
        obtain ⟨k,J,Kb,Q⟩ := C i I
        have aC := (e.symm k).2.2.1.trans (firstChartBeyondCycle_spec hR).1.1
        have Xc := (le_kappaVal hR ((L.trans bB).trans (firstChartBeyondCycle_spec hR).1.1)).trans_lt Q.1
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
        let Q (c : CycleUpTo R a) := (0:O)<(e c).1 ∧ (ω:O)^γ∣(e c).1
        have C' : ∀ z<b.1, ∃ c : CycleUpTo R a, z<c.1 ∧ c<b ∧ Q c := by
          apply (cofinal_cycle_order_iff hR e b Q).2
          refine ⟨H.1,fun i I=>?_⟩
          obtain ⟨w,iw,wb⟩ := C i I
          refine ⟨⟨(ω:O)^γ*w,wb.trans (e b).2⟩,iw,wb,?_⟩
          simpa only [Q,e.apply_symm_apply] using
            (show (0:O)<(ω:O)^γ*w ∧ (ω:O)^γ∣(ω:O)^γ*w from ⟨zero_le.trans_lt iw,dvd_mul_right _ _⟩)
        have V : Room R b.1 (kappaVal R ((1+γ)+1)) := F.2 (fun z Z=>by
          obtain ⟨c,zc,cb,Qc⟩ := C' (max z (1+γ)) (max_lt Z L)
          have Hc := (le_max_right z (1+γ)).trans_lt zc
          have Tc := (IH γ (Order.lt_succ γ) c Hc).2 (.inr Qc)
          exact ⟨c.1,(le_max_left z (1+γ)).trans_lt zc,cb,c.2.2.2.1,c.2.2.2.2,Tc⟩)
        simpa only [X] using V
    · have X : IsSuccLimit (1+η) := Ordinal.isSuccLimit_add _ Lim
      have KL : kappaVal R (1+η)<b.1 := (kappaVal_strictMono hR lb bA).trans_eq K
      constructor
      · intro W
        have F (γ : O) (L : γ<η) :
            γ=0 ∨ (0<(e b).1 ∧ (ω:O)^γ∣(e b).1) := by
          have L' : 1+γ<1+η := (add_lt_add_iff_left _).2 L
          have V := (kappaVal_strictMono hR L' (lb.trans bA)).le
          exact (IH γ L b (L'.trans lb)).1
            ⟨V.trans_lt W.1,(add_le_add_right (add_le_add_right V _) _).trans W.2⟩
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
        rw [offset,←add_assoc]
        have C : crest R b.1=nuVal R b.1 (idx b.1)+b.1*(b.1*ω+1) := by simp [crest,offset]
        rw [←C]
        haveI : Nonempty (Set.Iio ((1:O)+η)) := ⟨⟨0,κ_one_shift_pos⟩⟩
        rw [kappaVal_limit hR X (lb.trans bA),
          (Ordinal.isNormal_add_right (crest R b.1)).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro v
        rcases eq_zero_or_pos v.1 with Z|V
        · have H0 := room_of_one hR bA E K ((idx_power E).trans_le M.ge)
          have L0 : kappaVal R v.1≤1 := by rw [Z,kappaVal_zero hR]; exact zero_le
          exact (add_le_add_right L0 _).trans (by simpa only [crest,offset,add_zero,add_assoc] using H0.2)
        obtain ⟨γ,J⟩ := exists_add_of_le (one_le_iff_pos.2 V)
        have L : γ<η := (add_lt_add_iff_left _).1 (J.symm.trans_lt v.2)
        have Q := (IH γ L b (J.symm.trans_lt (v.2.trans lb))).2
          (.inr ⟨P0.1,(opow_dvd_opow ω L.le).trans P0.2⟩)
        simpa only [J,crest,offset,add_zero,add_assoc] using Q.2

#print axioms cycle_room_iff_position_divisibility

/-- The complete native terminal wall in terms of the actual cycle
position. This is independent of whether the native enumeration
matches Wilken's named branch. -/
theorem exact_native_cycle_wall_from_its_order_position {R : Rows}
    (hR : presents (·≤2) false R) {a j : O}
    (e : CycleUpTo R a ≃o Set.Iio j) (b : CycleUpTo R a) :
    let d := RnWilken2006Veblen.logend (e b).1
    1+d<b.1 ∧ lhVal b.1=b.1^ω+b.1*(b.1*ω+1)+(1+lhVal d) := by
  let d := RnWilken2006Veblen.logend (e b).1
  obtain ⟨B,E,M⟩ := b.2.2
  have bA := B.trans (firstChartBeyondCycle_spec hR).1.1
  obtain ⟨x,xa,xp,W,S⟩ := ordinary_cycle_wall_residual_is_earlier_wall hR B E M
  have xp' : 0<x := pos_of_ne_zero fun Z=>by rw [Z,lhVal_zero] at xp; exact (lt_irrefl _ xp)
  obtain ⟨η,eq⟩ := exists_add_of_le (one_le_iff_pos.2 xp')
  have iff (γ : O) (H : 1+γ<b.1) : Room R b.1 (kappaVal R (1+γ)) ↔ γ≤d := by
    rw [cycle_room_iff_position_divisibility hR e γ b H,RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos γ with rfl|L
    · simp
    · simp only [L.ne',false_or]
      exact ⟨fun ⟨P,D⟩=>⟨D,fun _=>P⟩,fun ⟨D,P⟩=>⟨P L,D⟩⟩
  have H : Room R b.1 (kappaVal R x) := (S _).2 (kappaVal_le_lhVal hR (xa.trans bA))
  have ed : η≤d := (iff η (eq.symm.trans_lt xa)).1 (eq ▸ H)
  have de : d≤η := le_of_not_gt fun N=>by
    have D : (1:O)+(η+1)=x+1 := by rw [←add_assoc,←eq]
    have Z : x+1<b.1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt xa
    have Q := (iff (η+1) (D.trans_lt Z)).2 (Order.add_one_le_of_lt N)
    rw [D,kappaVal_succ hR (Z.trans bA)] at Q
    exact (lt_add_one (lhVal x)).not_ge ((S _).1 Q)
  have xd : x=1+d := eq.trans (congrArg (fun z : O=>1+z) (ed.antisymm de))
  have db : d<b.1 := le_add_self.trans_lt (xd.symm.trans_lt xa)
  have L := lhVal_add ((one_lt_of_eps E).trans bA) (db.trans bA)
  rw [lhVal_one] at L
  exact ⟨xd.symm.trans_lt xa,by rwa [xd,L] at W⟩

#print axioms exact_native_cycle_wall_from_its_order_position
end
end LogicUnity.CrossRepo.DotWilkenBridgeCycleOrderCofinality

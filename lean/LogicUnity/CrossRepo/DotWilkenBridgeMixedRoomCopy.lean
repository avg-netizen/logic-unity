import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapAll
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartCore
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCore
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictNative
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMarkedGate
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom
import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope
import LogicUnity.CrossRepo.DotWilkenBridgeBarAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomCopy
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
noncomputable section
set_option maxHeartbeats 12000000

def mixedGrid (R : Rows) (a δ : O) : O := nuVal R a (mixedIndex a δ)+cutGrid a δ
def mixedOffset (a δ r : O) : O := cutGrid a δ+r
def MixedRoom (R : Rows) (a δ r : O) : Prop := r<a ∧ mixedGrid R a δ+r≤lhVal a

theorem mixed_room_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a δ r x : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (D : δ<a) (W : ω≤δ) (H : mixedIndex a δ≤muVal R a) (Room : MixedRoom R a δ r)
    (X : x≤mixedOffset a δ r) :
    nuVal R a (mixedIndex a δ)+x∈blockJBar R a (mixedIndex a δ) := by
  have S := (add_le_add_iff_left (nuVal R a (mixedIndex a δ))).2 X
  unfold blockJBar
  rcases H.lt_or_eq with NT|T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR aA E NT
    rw [mixed_nonterminal_width hR aA E W D NT,K,mul_add_one] at Q
    exact ⟨le_self_add,S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 Room.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add,S.trans (by simpa only [mixedGrid,mixedOffset,add_assoc] using Room.2)⟩

theorem mixed_room_zero {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) (W : ω≤δ)
    (H : mixedIndex a δ≤muVal R a) : MixedRoom R a δ 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H
  refine ⟨a1.pos,?_⟩
  rw [add_zero]
  rcases H.lt_or_eq with M|M
  · have L := nuWidth_endpoint hR AA E M
    rw [mixed_nonterminal_width hR AA E W D M,K,mul_add_one,←add_assoc] at L
    exact (le_self_add.trans_eq L).trans ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)
  · have L := (mixed_terminal_cap_bound hR AA E W D M.symm).1
    have G := (chart_adjunction hR AA E V.1.2).2 L
    change liftChart R a (nuVal R a (mixedIndex a δ)) (cutGrid a δ)≤lhVal a at G
    rwa [cutGrid,←add_zero (a*cutExp a δ),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at G

theorem mixed_wall_before_next_cell {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) (W : ω≤δ)
    (H : muVal R a=mixedIndex a δ) :
    lhVal a<mixedGrid R a δ+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai H.ge
  have Cap := (mixed_terminal_cap_bound hR AA E W D H).2
  have Q : liftChart R a (nuVal R a (mixedIndex a δ)) (a*(cutExp a δ+1))=mixedGrid R a δ+a := by
    rw [←add_zero (a*(cutExp a δ+1)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero,
      mul_add_one,mixedGrid,cutGrid,add_assoc]
  exact lt_of_not_ge fun P=>Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem higher_mixed_has_all_room {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) (W : ω≤δ)
    (M : mixedIndex a δ<muVal R a) (R0 : r<a) : MixedRoom R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [mixed_nonterminal_width hR AA E W D M,K,mul_add_one,←add_assoc] at L
  exact ⟨R0,(((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    ((nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2)⟩

/-- Simultaneously rebase all selected ν indices, relative offsets,
and crossing gates through any designated mixed restart cap. Donors have
the same terminal power, so a source terminal bar stays terminal. -/
theorem mixed_room_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a δ r0 : O} (D : δ<a) (W : ω≤δ) (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (H : mixedIndex a δ≤muVal R a) (Wall : MixedRoom R a δ r0)
    (Supply : ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
      mixedIndex b δ≤muVal R b ∧ MixedRoom R b δ r0)
    (Y : Finset O) (Ya : ∀ y∈Y,a≤y ∧ y≤mixedGrid R a δ+r0) :
    ∃ b<a, ∃ f : O→O, IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have cE := nextEps_isEps a
  let q := mixedIndex a δ
  let z := mixedOffset a δ r0
  have wc : (ω:O)<nextEps a := (omega0_le_of_opow_self E).trans_lt (lt_nextEps a)
  have ac := lt_nextEps a
  have muc : q<nextEps a := ((isNormal_opow one_lt_omega0).strictMono (cut_exp_lt_next E D)).trans_eq cE
  have zc : z<nextEps a := by
    have C := nextEps_isEps a
    exact (principal_of_eps C) (cut_grid_lt_next E D) (Wall.1.trans ac)
  have ExistsBar (x) (hx : x∈Y) : ∃ i≤q,x∈blockJBar R a i := by
    obtain ⟨i,I,IB⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
      ⟨K.trans_le (Ya x hx).1,(Ya x hx).2.trans Wall.2⟩
    refine ⟨i,le_of_not_gt fun J=>?_,IB⟩
    have NT : q<muVal R a := J.trans_le I
    have D := mixed_room_in_bar hR aA E K D W H Wall (le_rfl : mixedOffset a δ r0≤mixedOffset a δ r0)
    rw [blockJBar,if_pos NT] at D
    have W := add_one_le_of_lt J
    have V := (nuVal_le_nuVal_iff hR a1 aA ai (W.trans I) I).2 W
    exact D.2.not_ge (V.trans ((in_bar_lower IB).trans (by
      simpa only [z,mixedOffset,mixedGrid,add_assoc] using (Ya x hx).2)))
  let ix := fun x : O=>if hx : x∈Y then (ExistsBar x hx).choose else 0
  have Xa (x) (hx : x∈Y) : ix x≤q ∧ x∈blockJBar R a (ix x) := by
    simp only [ix,dif_pos hx]
    exact (ExistsBar x hx).choose_spec
  let s := fun x : O=>nuVal R a (ix x)
  let d := fun x : O=>x-s x
  let i := fun x : O=>d x/a
  let r := fun x : O=>d x%a
  let g := fun x : O=>a*i x
  let u := fun x : O=>g x+kIndex (r x)
  let w := fun x : O=>if ix x<q then nuWidth R a (ix x) else z
  have DX (x) (hx : x∈Y) : s x+d x=x :=
    Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa x hx).2)
  have Q (x) : g x+r x=d x := Ordinal.div_add_mod _ _
  have Cwidth (x) (hx : x∈Y) : w x<nextEps a := by
    by_cases W : ix x<q
    · simp only [w,if_pos W]
      exact nonterminal_width_lt_next hR aA E K (W.trans_le H) (W.trans muc)
    · exact (if_neg W : w x=z).trans_lt zc
  have Dx (x) (hx : x∈Y) : d x≤w x := by
    rcases (Xa x hx).1.lt_or_eq with L|L
    · have F := (Xa x hx).2
      unfold blockJBar at F
      rw [if_pos (L.trans_le H),←nuWidth_endpoint hR aA E (L.trans_le H)] at F
      exact (add_le_add_iff_left _).1 ((DX x hx).trans_le F.2.le) |>.trans_eq (if_pos L).symm
    · have V : s x=nuVal R a q := congrArg (nuVal R a) L
      have D : s x+d x≤s x+z := by rw [DX x hx,V]; simpa only [z,mixedOffset,mixedGrid,add_assoc] using (Ya x hx).2
      exact ((add_le_add_iff_left _).1 D).trans_eq (if_neg L.not_lt).symm
  have Dlt (x) (hx : x∈Y) (L : ix x<q) : d x<w x := by
    have F := (Xa x hx).2
    unfold blockJBar at F
    rw [if_pos (L.trans_le H),←nuWidth_endpoint hR aA E (L.trans_le H)] at F
    exact (add_lt_add_iff_left _).1 ((DX x hx).trans_lt F.2) |>.trans_eq (if_pos L).symm
  have rA (x) : r x<a := Ordinal.mod_lt _ a1.pos.ne'
  have dA (x) : kIndex (r x)<a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((rA x).trans_eq K.symm)
  have gC (x) (hx : x∈Y) : g x<nextEps a :=
    (le_self_add.trans_eq (Q x)).trans_lt ((Dx x hx).trans_lt (Cwidth x hx))
  have uC (x) (hx : x∈Y) : u x<nextEps a :=
    (principal_of_eps cE) (gC x hx) ((dA x).trans (lt_nextEps a))
  let F : Finset O := insert q (insert z (((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w))
  have qF : q∈F := Finset.mem_insert_self _ _
  have zF : z∈F := by simp [F]
  have fromUnion {x : O} (hx : x∈(((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)) :
      x∈F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have xF (x) (hx : x∈Y) : ix x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
  have gF (x) (hx : x∈Y) : g x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  have uF (x) (hx : x∈Y) : u x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have wF (x) (hx : x∈Y) : w x∈F := fromUnion
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have Fc (x) (hx : x∈F) : x<nextEps a := by
    simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hx
    rcases hx with rfl|rfl|(((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)
    · exact muc
    · exact zc
    · exact (Xa y hy).1.trans_lt muc
    · exact gC y hy
    · exact uC y hy
    · exact Cwidth y hy
  obtain ⟨m,ma,Chart⟩ := finite_signed_linked_chart E F Fc
  let hgt := fun y=>max (r y) (kIndex (r y))
  let j := Y.sup hgt
  have ja : j<a := (Finset.sup_lt_iff a1.pos).2 fun y _=>max_lt (rA y) (dA y)
  let bound := max m (max (j+1) (max r0 (max δ (ω:O))))
  have wa : (ω:O)<a := by
    have W := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at W
  have ba : bound<a := max_lt ma (max_lt (aL.add_one_lt ja) (max_lt Wall.1 (max_lt D wa)))
  obtain ⟨b,BB,BA,B,KB,HB,HBWall⟩ := Supply bound ba
  have bA := BA.trans aA
  obtain ⟨b1,bi⟩ := admissible_epsilon B
  let SB : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
  have mb : m≤b := (le_max_left _ _).trans BB.le
  have jb : j<b := (lt_add_one j).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans BB.le))
  have wb : (ω:O)<b := ((le_max_right δ ω).trans ((le_max_right r0 _).trans ((le_max_right (j+1) _).trans (le_max_right m _)))).trans_lt BB
  have r0b : r0<b := ((le_max_left r0 (max δ ω)).trans ((le_max_right (j+1) _).trans (le_max_right m _))).trans_lt BB
  have Db : δ<b := ((le_max_left δ ω).trans ((le_max_right r0 _).trans ((le_max_right (j+1) _).trans (le_max_right m _)))).trans_lt BB
  obtain ⟨h,CH,LF⟩ := Chart b B mb BA.le
  let q' := mixedIndex b δ
  let z' := mixedOffset b δ r0
  have Lw := linked_mul_mark SB (linked_const wb)
  have LE : Linked a b b (cutExp a δ) (cutExp b δ) :=
    linked_add SB Lw (linked_const Db)
  have LQ : Linked a b b q q' := linked_opow SB LE
  have LZ : Linked a b b z z' := linked_add SB (linked_mul_mark SB LE) (linked_const r0b)
  have qh : h q=q' := (linked_eq SB (LF _ qF) LQ).1 rfl
  have zh : h z=z' := (linked_eq SB (LF _ zF) LZ).1 rfl
  let ix' := fun x : O=>h (ix x)
  have ix'H (x) (hx : x∈Y) : ix' x≤muVal R b :=
    ((linked_le SB (LF _ (xF x hx)) LQ).1 (Xa x hx).1).trans HB
  have ix'Lt (x) (hx : x∈Y) (W : ix x<q) : ix' x<muVal R b :=
    ((linked_compare SB (LF _ (xF x hx)) LQ).1 W).trans_le HB
  have ix'_eq (x y) (J : ix x=ix y) : ix' x=ix' y := congrArg h J
  have ix'_lt (x y) (hx : x∈Y) (hy : y∈Y) (J : ix x < ix y) : ix' x < ix' y :=
    (CH.order _ (xF x hx) _ (xF y hy)).1 J
  have rb (x) (hx : x∈Y) : r x<b :=
    ((le_max_left _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have kb' (x) (hx : x∈Y) : kIndex (r x)<b :=
    ((le_max_right _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have Ucomp (x) (hx : x∈Y) : h (u x)=h (g x)+kIndex (r x) :=
    (linked_eq SB (LF _ (uF x hx))
      (linked_add SB (LF _ (gF x hx)) (linked_const (kb' x hx)))).1 rfl
  have wcomp (x) (hx : x∈Y) (M : ix x<q) : h (w x)=nuWidth R b (ix' x) := by
    have W := LF _ (wF x hx)
    rw [show w x=nuWidth R a (ix x) from if_pos M] at W
    rw [show w x=nuWidth R a (ix x) from if_pos M]
    exact (linked_eq SB W
      (linked_native_width hR aA bA SB b1 K KB (LF _ (xF x hx)) (M.trans_le H) (ix'Lt x hx M))).1 rfl
  have grdB (x) (hx : x∈Y) : b∣h (g x) :=
    (linked_dvd_mark SB (LF _ (gF x hx))).1 (dvd_mul_right _ _)
  let i' := fun x=>h (g x)/b
  have I' (x) (hx : x∈Y) : b*i' x=h (g x) := by
    have Q := Ordinal.div_add_mod (h (g x)) b
    rw [Ordinal.mod_eq_zero_of_dvd (grdB x hx),add_zero] at Q
    exact Q
  let d' := fun x=>h (g x)+r x
  let f := fun x=>nuVal R b (ix' x)+d' x
  have FX (x) (hx : x∈Y) : f x=nuVal R b (ix' x)+(b*i' x+r x) := by
    change nuVal R b (ix' x)+(h (g x)+r x)=_
    rw [I' x hx]
  have Ld (x) (hx : x∈Y) : Linked a b b (d x) (d' x) := by
    rw [←Q x]
    exact linked_add SB (LF _ (gF x hx)) (linked_const (rb x hx))
  have d'W (x) (hx : x∈Y) (M : ix x<q) : d' x<nuWidth R b (ix' x) :=
    ((linked_compare SB (Ld x hx) (LF _ (wF x hx))).1 (Dlt x hx M)).trans_eq (wcomp x hx M)
  have By (x) (hx : x∈Y) : f x∈blockJBar R b (ix' x) := by
    by_cases M : ix x<q
    · unfold blockJBar
      rw [if_pos (ix'Lt x hx M),←nuWidth_endpoint hR bA B (ix'Lt x hx M)]
      exact ⟨le_self_add,(add_lt_add_iff_left _).2 (d'W x hx M)⟩
    · have IX : ix x=q := (Xa x hx).1.eq_of_not_lt M
      have IX' : ix' x=q' := (congrArg h IX).trans qh
      have WX : h (w x)=z' := (congrArg h (if_neg M)).trans zh
      have J := ((linked_le SB (Ld x hx) (LF _ (wF x hx))).1 (Dx x hx)).trans_eq WX
      change nuVal R b (ix' x)+d' x∈_
      rw [IX']
      exact mixed_room_in_bar hR bA B KB Db W HB HBWall J
  have gate (x) (hx : x∈Y) (M : ix x<q) :
      R 1 x (nuVal R a (ix x+1)) ↔ R 1 (f x) (nuVal R b (ix' x+1)) := by
    have Cg := LF _ (gF x hx)
    rw [←I' x hx] at Cg
    have cq : rel1 a (a*i x) (nuWidth R a (ix x)) ↔
        rel1 b (b*i' x) (nuWidth R b (ix' x)) := by
      have Q := CH.first _ (gF x hx) _ (wF x hx)
      rw [←I' x hx,wcomp x hx M,show w x=nuWidth R a (ix x) from if_pos M] at Q
      exact Q
    have F := gate_respects_linked_floor hR aA bA SB K KB (M.trans_le H) (ix'Lt x hx M) (rb x hx)
      Cg ((Q x).trans_lt ((Dlt x hx M).trans_eq (if_pos M)))
      (((congrArg (·+r x) (I' x hx))).trans_lt (d'W x hx M)) cq
    change (R 1 (s x+(g x+r x)) _ ↔ R 1 (nuVal R b (ix' x)+(b*i' x+r x)) _) at F
    rw [Q x,DX x hx,←FX x hx] at F
    exact F
  have crossOrder (x y) (hx : x∈Y) (hy : y∈Y) (M : ix x < ix y) : x<y := by
    have X := (Xa x hx).2
    unfold blockJBar at X
    rw [if_pos ((M.trans_le (Xa y hy).1).trans_le H)] at X
    have B := Order.add_one_le_of_lt M
    exact X.2.trans_le (((nuVal_le_nuVal_iff hR a1 aA ai ((B.trans (Xa y hy).1).trans H) ((Xa y hy).1.trans H)).2 B).trans
      (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa y hy).2))
  have pair (x y) (hx : x∈Y) (hy : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    rcases lt_trichotomy (ix x) (ix y) with M|M|M
    · have C := distinct_bar_pair_rebase hR aA bA E B M (ix'_lt x y hx hy M) ((Xa y hy).1.trans H)
        (ix'H y hy) (Xa x hx).2 (Xa y hy).2 (By x hx) (By y hy)
        (gate x hx (M.trans_le (Xa y hy).1))
      exact C.2
    · have M' := ix'_eq x y M
      have Dxy : d x<d y := by
        have T := (DX x hx).trans_lt (xy.trans_eq (DX y hy).symm)
        change nuVal R a (ix x)+d x<nuVal R a (ix y)+d y at T
        rw [M] at T
        exact (add_lt_add_iff_left _).1 T
      have Pxy := (linked_compare SB (Ld x hx) (Ld y hy)).1 Dxy
      have ord : f x<f y := by
        change nuVal R b (ix' x)+d' x<nuVal R b (ix' y)+d' y
        rw [M']
        exact (add_lt_add_iff_left _).2 Pxy
      have Cx := LF _ (gF x hx)
      have Cy := LF _ (gF y hy)
      rw [←I' x hx] at Cx
      rw [←I' y hy] at Cy
      have S1 := CH.first _ (gF x hx) _ (uF y hy)
      rw [Ucomp y hy,←I' x hx,←I' y hy] at S1
      have Ya : nuVal R a (ix y)+(g y+r y)∈blockJBar R a (ix y) := by
        change s y+(g y+r y)∈_
        rw [Q y,DX y hy]
        exact (Xa y hy).2
      have Yb := By y hy
      rw [FX y hy] at Yb
      have cmp := native_bar_pair_linked hR aA bA SB K KB ((Xa y hy).1.trans H) (ix'H y hy)
        (rb x hx) (rb y hy) Cx Cy S1 ((Q x).trans_lt (Dxy.trans_eq (Q y).symm)) Ya Yb
      change (R 1 (nuVal R a (ix y)+(g x+r x)) (nuVal R a (ix y)+(g y+r y)) ↔
          R 1 (nuVal R b (ix' y)+(b*i' x+r x)) (nuVal R b (ix' y)+(b*i' y+r y))) ∧
        (R 2 (nuVal R a (ix y)+(g x+r x)) (nuVal R a (ix y)+(g y+r y)) ↔
          R 2 (nuVal R b (ix' y)+(b*i' x+r x)) (nuVal R b (ix' y)+(b*i' y+r y))) at cmp
      rw [←M,←M',Q x,Q y] at cmp
      -- The replacements are pointwise, so use the original labels for the second point.
      have Apx : nuVal R a (ix x)+d x=x := DX x hx
      have Apy : nuVal R a (ix x)+d y=y := by rw [M]; exact DX y hy
      have Bpx := (FX x hx).symm
      have Bpy : nuVal R b (ix' x)+(b*i' y+r y)=f y := by rw [M']; exact (FX y hy).symm
      rw [Apx,Apy,Bpx,Bpy] at cmp
      exact ⟨ord,cmp⟩
    · exact False.elim (xy.not_gt (crossOrder y x hy hx M))
  refine ⟨b,BA,f,⟨fun x hx y hy xy=>(pair x y hx hy xy).1,?_,?_⟩,?_⟩
  · intro x hx y hy
    rcases lt_trichotomy x y with L|rfl|L
    · exact (pair x y hx hy L).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun R=>L.not_ge ((laws hR).le R))
        (fun R=>(pair y x hy hx L).1.not_ge ((laws hR).le R))
  · intro x hx y hy
    rcases lt_trichotomy x y with L|rfl|L
    · exact (pair x y hx hy L).2.2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _) (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun R=>L.not_ge ((laws hR).le (rows2_rows1 hR R)))
        (fun R=>(pair y x hy hx L).1.not_ge ((laws hR).le (rows2_rows1 hR R)))
  · intro y hy
    exact (mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨ix' y,(ix'H y hy),By y hy⟩


#print axioms mixed_room_zero
#print axioms mixed_wall_before_next_cell
#print axioms higher_mixed_has_all_room
#print axioms mixed_room_diagram_copy
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomCopy

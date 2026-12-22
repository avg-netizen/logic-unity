import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeGeometry
import LogicUnity.CrossRepo.DotWilkenArbitraryBandRoom

/-!
# Uniform linked copy through a designated terminal-room cut

The rebase is abstract over the distinguished ν index and exact wall offset.
-/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer
open DotWilkenArbitraryBandRoom DotWilkenMovingCoefficientRaw
open WilkenLocation DotWilkenThirdDiagonalRoom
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
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000




open DotWilkenQuaternaryCubeGeometry
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak)

def LinkedCut (R : Rows) (a q z : O) : Prop :=
  q≤muVal R a ∧ nuVal R a q+z∈blockJBar R a q

theorem linked_room_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (qf zf : O→O) (Hcut : LinkedCut R a (qf a) (zf a))
    (muc : qf a<nextEps a) (zc : zf a<nextEps a)
    {weight : O} (Wt : weight<a)
    (Marks : ∀ b<a,weight<b→IsEps b→
      Linked a b b (qf a) (qf b) ∧ Linked a b b (zf a) (zf b))
    (Supply : ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧ LinkedCut R b (qf b) (zf b))
    (Y : Finset O) (Ya : ∀ y∈Y,a≤y ∧ y≤nuVal R a (qf a)+zf a) :
    ∃ b<a, ∃ f : O→O, IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have cE := nextEps_isEps a
  let q := qf a
  let z := zf a
  have ac := lt_nextEps a
  have H := Hcut.1
  have Top : nuVal R a q+z≤lhVal a :=
    ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨q,H,Hcut.2⟩).2
  have ExistsBar (x) (hx : x∈Y) : ∃ i≤q,x∈blockJBar R a i := by
    obtain ⟨i,I,IB⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
      ⟨K.trans_le (Ya x hx).1,(Ya x hx).2.trans Top⟩
    refine ⟨i,le_of_not_gt fun J=>?_,IB⟩
    have NT : q<muVal R a := J.trans_le I
    have D := Hcut.2
    rw [blockJBar,if_pos NT] at D
    have W := add_one_le_of_lt J
    have V := (nuVal_le_nuVal_iff hR a1 aA ai (W.trans I) I).2 W
    exact D.2.not_ge (V.trans ((in_bar_lower IB).trans ((Ya x hx).2)))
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
      have D : s x+d x≤s x+z := by rw [DX x hx,V]; exact (Ya x hx).2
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
  let bound := max m (max j weight)
  have ba : bound<a := max_lt ma (max_lt ja Wt)
  obtain ⟨b,BB,BA,B,KB,HBcut⟩ := Supply bound ba
  have bA := BA.trans aA
  obtain ⟨b1,bi⟩ := admissible_epsilon B
  let SB : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
  have mb : m≤b := (le_max_left _ _).trans BB.le
  have jb : j<b := ((le_max_left j weight).trans (le_max_right m _)).trans_lt BB
  have wb : weight<b := ((le_max_right j weight).trans (le_max_right m _)).trans_lt BB
  obtain ⟨h,CH,LF⟩ := Chart b B mb BA.le
  let q' := qf b
  let z' := zf b
  have HB : q'≤muVal R b := HBcut.1
  obtain ⟨LQ,LZ⟩ := Marks b BA wb B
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
      exact bar_bounds HBcut.2 le_self_add ((add_le_add_iff_left _).2 J)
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


def cubeOffset (a r : O) : O := a*(ackExp a+2)+r

theorem cube_offset_lt_next {a r : O} {E : IsEps a} (Ra : r<a) :
    cubeOffset a r<nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have T : (2:O)<nextEps a :=
    (natCast_lt_omega0 2).trans ((omega0_le_of_opow_self E).trans_lt L)
  exact (principal_of_eps N) ((epsMult₁₉ N).1 L
    ((principal_of_eps N) ((epsMult₁₉ N).1 L L) (by exact T))) (Ra.trans L)

theorem cube_cap_lt_next {a : O} (E : IsEps a) : ackQ a<nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have T := (one_lt_of_eps E).trans L
  exact ((isNormal_opow one_lt_omega0).strictMono
    ((principal_of_eps N) ((epsMult₁₉ N).1 L L) T)).trans_eq N

theorem cube_linked_cut {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (H : CubeHost R a) (W : CubeRoom R a r) :
    LinkedCut R a (ackQ a) (cubeOffset a r) := by
  refine ⟨H.2.2,cube_room_bar hR H W le_self_add ?_⟩
  rw [ackPeak,cubeOffset,add_assoc]

theorem cube_room_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a r0 : O} (H : CubeHost R a) (Wall : CubeRoom R a r0)
    (Supply : ∀ z<a,∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b r0)
    (Y : Finset O) (Ya : ∀ y∈Y,a≤y ∧ y≤ackPeak R a+r0) :
    ∃ b<a,∃ f : O→O,IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  obtain ⟨AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Weight : max r0 (2:O)<a :=
    max_lt Wall.1 ((natCast_lt_omega0 2).trans_le
      (omega0_le_of_opow_self E))
  refine linked_room_diagram_copy hR AA E K ackQ (fun b=>cubeOffset b r0)
    (cube_linked_cut hR ⟨AH,E,Q⟩ Wall) (cube_cap_lt_next E) (cube_offset_lt_next (E:=E) Wall.1)
    Weight ?_ ?_ Y (by intro y Y; simpa only [cubeOffset,ackPeak,add_assoc] using Ya y Y)
  · intro b BA W B
    let S : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
    have T : (2:O)<b := (le_max_right r0 _).trans_lt W
    have R : r0<b := (le_max_left _ (2:O)).trans_lt W
    have X : Linked a b b (ackExp a) (ackExp b) :=
      linked_mul_mark S linked_mark
    exact ⟨linked_opow S (linked_add S X (linked_const ((one_lt_two : (1:O)<2).trans T))),
      linked_add S (linked_mul_mark S (linked_add S X (linked_const T))) (linked_const R)⟩
  · intro z Z
    obtain ⟨b,Zb,BA,B,W⟩ := Supply z Z
    exact ⟨b,Zb,BA,B.2.1,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR B.1 B.2.1,
      cube_linked_cut hR B W⟩

#print axioms linked_room_diagram_copy
#print axioms cube_room_diagram_copy
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer

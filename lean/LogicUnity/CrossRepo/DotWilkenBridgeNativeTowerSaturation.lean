import LogicUnity.CrossRepo.DotWilkenBridgeNativeMarkedGate
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom
import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope
import LogicUnity.CrossRepo.DotWilkenBridgeBarAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation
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
noncomputable section
set_option maxHeartbeats 12000000

def TowerSupply (R : Rows) (a : O) : Prop :=
  ∀ (n : Nat) (z : O), z<a → ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧
    tower b n<muVal R b

theorem native_comp_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (D : e<nextEps a) (H : (ω:O)^e=muVal R a) (Supply : TowerSupply R a)
    (Y : Finset O) (Ya : ∀ y∈Y,a≤y ∧ y≤lhVal a) :
    ∃ b<a, ∃ f : O→O, IsIsoOn R Y f ∧ ∀ y∈Y,kappaVal R b≤f y ∧ f y≤lhVal b := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have cE := nextEps_isEps a
  have ec : e+1<nextEps a := (principal_of_eps cE) D (admissible_epsilon cE).1
  let p := (ω:O)^(e+1)
  have pc : p<nextEps a := ((isNormal_opow one_lt_omega0).strictMono ec).trans_eq cE
  have muc : muVal R a<nextEps a := H.symm.trans_lt
    (((isNormal_opow one_lt_omega0).strictMono D).trans_eq cE)
  have mp : muVal R a<p := H.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one e))
  obtain ⟨z,zc,ZW,Zlink⟩ := guard_terminal_bar hR aA E K D H
  obtain ⟨k,k0,ka,t,T,Tp⟩ := code_for_every_point E pc
  obtain ⟨n,N⟩ := code_has_uniform_tower_depth T
  have ExistsBar (x) (hx : x∈Y) : ∃ i≤muVal R a,x∈blockJBar R a i :=
    (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 ⟨K.trans_le (Ya x hx).1,(Ya x hx).2⟩
  let ix := fun x : O=>if hx : x∈Y then (ExistsBar x hx).choose else 0
  have Xa (x) (hx : x∈Y) : ix x≤muVal R a ∧ x∈blockJBar R a (ix x) := by
    simp only [ix,dif_pos hx]
    exact (ExistsBar x hx).choose_spec
  let s := fun x : O=>nuVal R a (ix x)
  let d := fun x : O=>x-s x
  let i := fun x : O=>d x/a
  let r := fun x : O=>d x%a
  let g := fun x : O=>a*i x
  let u := fun x : O=>g x+kIndex (r x)
  let w := fun x : O=>if ix x<muVal R a then nuWidth R a (ix x) else z
  have DX (x) (hx : x∈Y) : s x+d x=x :=
    Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa x hx).2)
  have Q (x) : g x+r x=d x := Ordinal.div_add_mod _ _
  have Cwidth (x) (hx : x∈Y) : w x<nextEps a := by
    by_cases W : ix x<muVal R a
    · simp only [w,if_pos W]
      exact nonterminal_width_lt_next hR aA E K W (W.trans muc)
    · exact (if_neg W : w x=z).trans_lt zc
  have Dx (x) (hx : x∈Y) : d x<w x := by
    rcases (Xa x hx).1.lt_or_eq with L|L
    · have F := (Xa x hx).2
      unfold blockJBar at F
      rw [if_pos L,←nuWidth_endpoint hR aA E L] at F
      exact (add_lt_add_iff_left _).1 ((DX x hx).trans_lt F.2) |>.trans_eq (if_pos L).symm
    · have V : s x=nuVal R a ((ω:O)^e) := congrArg (nuVal R a) (L.trans H.symm)
      have D : s x+d x<s x+z := by rw [DX x hx,V]; exact (Ya x hx).2.trans_lt ZW
      exact ((add_lt_add_iff_left _).1 D).trans_eq (if_neg L.not_lt).symm
  have rA (x) : r x<a := Ordinal.mod_lt _ a1.pos.ne'
  have dA (x) : kIndex (r x)<a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((rA x).trans_eq K.symm)
  have gC (x) (hx : x∈Y) : g x<nextEps a :=
    (le_self_add.trans_eq (Q x)).trans_lt ((Dx x hx).trans (Cwidth x hx))
  have uC (x) (hx : x∈Y) : u x<nextEps a :=
    (principal_of_eps cE) (gC x hx) ((dA x).trans (lt_nextEps a))
  let F : Finset O := insert e (insert p (insert z (((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)))
  have eF : e∈F := Finset.mem_insert_self _ _
  have pF : p∈F := by simp [F]
  have zF : z∈F := by simp [F]
  have fromUnion {x : O} (hx : x∈(((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)) :
      x∈F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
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
    rcases hx with rfl|rfl|rfl|(((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)
    · exact D
    · exact pc
    · exact zc
    · exact (Xa y hy).1.trans_lt muc
    · exact gC y hy
    · exact uC y hy
    · exact Cwidth y hy
  obtain ⟨m,ma,Chart⟩ := finite_signed_linked_chart E F Fc
  let hgt := fun y=>max (r y) (kIndex (r y))
  let j := Y.sup hgt
  have ja : j<a := (Finset.sup_lt_iff a1.pos).2 fun y _=>max_lt (rA y) (dA y)
  let bound := max m (max k (j+1))
  have ba : bound<a := max_lt ma (max_lt ka (aL.add_one_lt ja))
  obtain ⟨b,BB,BA,B,KB,HB⟩ := Supply n bound ba
  have bA := BA.trans aA
  obtain ⟨b1,bi⟩ := admissible_epsilon B
  let SB : Setup a b b := ⟨E,B,B,BA.le,le_rfl⟩
  have mb : m≤b := (le_max_left _ _).trans BB.le
  have kb : k≤b := ((le_max_left _ _).trans (le_max_right _ _)).trans BB.le
  have jb : j<b := (lt_add_one j).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans BB.le))
  obtain ⟨h,CH,LF⟩ := Chart b B mb BA.le
  let e' := h e
  let p' := (ω:O)^(e'+1)
  have Lp : Linked a b b p p' :=
    linked_opow SB (linked_add SB (LF _ eF) (linked_const b1))
  have Ph : h p=p' := (linked_eq SB (LF _ pF) Lp).1 rfl
  have A1 : atBase b t=p' := (linked_eq SB ⟨t,fits_weaken kb T,Tp,rfl⟩ Lp).1 rfl
  have ph : p'<muVal R b := by
    rw [←A1]
    exact (N b B E k0 ka.le kb).trans HB
  obtain ⟨z',ZZ,ZD⟩ := Zlink bA SB b1 (LF _ eF) ph
  have zh : h z=z' := (linked_eq SB (LF _ zF) ZZ).1 rfl
  have q'bar (x) (hx : x∈Y) : h (ix x)<p' := Ph ▸ (CH.order _ (xF x hx) _ pF).1 ((Xa x hx).1.trans_lt mp)
  let ix' := fun x : O=>if ix x<muVal R a then h (ix x) else p'
  have ix'H (x) (hx : x∈Y) : ix' x<muVal R b := by
    by_cases M : ix x<muVal R a
    · exact (if_pos M : ix' x=h (ix x)).trans_lt ((q'bar x hx).trans ph)
    · exact (if_neg M : ix' x=p').trans_lt ph
  have ix'_eq (x y) (J : ix x=ix y) : ix' x=ix' y := by simp only [ix',J]
  have ix'_lt (x y) (hx : x∈Y) (hy : y∈Y) (J : ix x < ix y) : ix' x < ix' y := by
    have p := J.trans_le (Xa y hy).1
    by_cases M : ix y<muVal R a
    · rw [show ix' x=h (ix x) from if_pos p,show ix' y=h (ix y) from if_pos M]
      exact (CH.order _ (xF x hx) _ (xF y hy)).1 J
    · rw [show ix' x=h (ix x) from if_pos p,show ix' y=p' from if_neg M]
      exact q'bar x hx
  have rb (x) (hx : x∈Y) : r x<b :=
    ((le_max_left _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have kb' (x) (hx : x∈Y) : kIndex (r x)<b :=
    ((le_max_right _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have Ucomp (x) (hx : x∈Y) : h (u x)=h (g x)+kIndex (r x) :=
    (linked_eq SB (LF _ (uF x hx))
      (linked_add SB (LF _ (gF x hx)) (linked_const (kb' x hx)))).1 rfl
  have wcomp (x) (hx : x∈Y) (M : ix x<muVal R a) : h (w x)=nuWidth R b (ix' x) := by
    have W := LF _ (wF x hx)
    rw [show w x=nuWidth R a (ix x) from if_pos M] at W
    rw [show ix' x=h (ix x) from if_pos M,show w x=nuWidth R a (ix x) from if_pos M]
    exact (linked_eq SB W
      (linked_native_width hR aA bA SB b1 K KB (LF _ (xF x hx)) M ((q'bar x hx).trans ph))).1 rfl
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
  have d'W (x) (hx : x∈Y) : d' x<nuWidth R b (ix' x) := by
    have J := (linked_compare SB (Ld x hx) (LF _ (wF x hx))).1 (Dx x hx)
    by_cases M : ix x<muVal R a
    · exact J.trans_eq (wcomp x hx M)
    · have T : h (w x)=z' := congrArg h (if_neg M) |>.trans zh
      have W := powerWidthIdx_mul hR bA B ph
      rw [KB] at W
      rw [show ix' x=p' from if_neg M,←W,←powerCap]
      exact (J.trans_eq T).trans_le ZD
  have By (x) (hx : x∈Y) : f x∈blockJBar R b (ix' x) := by
    unfold blockJBar
    rw [if_pos (ix'H x hx),←nuWidth_endpoint hR bA B (ix'H x hx)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 (d'W x hx)⟩
  have gate (x) (hx : x∈Y) (M : ix x<muVal R a) :
      R 1 x (nuVal R a (ix x+1)) ↔ R 1 (f x) (nuVal R b (ix' x+1)) := by
    have Cg := LF _ (gF x hx)
    rw [←I' x hx] at Cg
    have cq : rel1 a (a*i x) (nuWidth R a (ix x)) ↔
        rel1 b (b*i' x) (nuWidth R b (ix' x)) := by
      have Q := CH.first _ (gF x hx) _ (wF x hx)
      rw [←I' x hx,wcomp x hx M,show w x=nuWidth R a (ix x) from if_pos M] at Q
      exact Q
    have F := gate_respects_linked_floor hR aA bA SB K KB M (ix'H x hx) (rb x hx)
      Cg ((Q x).trans_lt ((Dx x hx).trans_eq (if_pos M)))
      (((congrArg (·+r x) (I' x hx))).trans_lt (d'W x hx)) cq
    change (R 1 (s x+(g x+r x)) _ ↔ R 1 (nuVal R b (ix' x)+(b*i' x+r x)) _) at F
    rw [Q x,DX x hx,←FX x hx] at F
    exact F
  have crossOrder (x y) (hx : x∈Y) (hy : y∈Y) (M : ix x < ix y) : x<y := by
    have X := (Xa x hx).2
    unfold blockJBar at X
    rw [if_pos (M.trans_le (Xa y hy).1)] at X
    have B := Order.add_one_le_of_lt M
    exact X.2.trans_le (((nuVal_le_nuVal_iff hR a1 aA ai (B.trans (Xa y hy).1) (Xa y hy).1).2 B).trans
      (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa y hy).2))
  have pair (x y) (hx : x∈Y) (hy : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    rcases lt_trichotomy (ix x) (ix y) with M|M|M
    · have C := distinct_bar_pair_rebase hR aA bA E B M (ix'_lt x y hx hy M) (Xa y hy).1
        (ix'H y hy).le (Xa x hx).2 (Xa y hy).2 (By x hx) (By y hy)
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
      have cmp := native_bar_pair_linked hR aA bA SB K KB (Xa y hy).1 (ix'H y hy).le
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
    exact (mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨ix' y,(ix'H y hy).le,By y hy⟩

theorem tower_supply_forces_next_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (Supply : TowerSupply R a) : nextEps a≤muVal R a := by
  by_contra! H
  obtain ⟨e,_,Q⟩ := muVal_exists_opow hR aA E
  have D : e<nextEps a :=
    ((Ordinal.right_le_opow e one_lt_omega0).trans_eq Q.symm).trans_lt H
  have aL := (kappaVal_spec hR aA).2.1.1
  have C : lhVal a+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
  have L : a≤lhVal a+1 := (K.symm.trans_le ((laws hR).le aL)).trans le_self_add
  have R' := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C (fun Y HY=>by
    have P (x) (hx : x∈Y) : a≤x ∧ x≤lhVal a := ⟨(HY x hx).1,Order.lt_add_one_iff.1 (HY x hx).2⟩
    obtain ⟨b,ba,f,I,F⟩ := native_comp_diagram_copy hR aA E K D Q.symm Supply Y P
    have lb := lhVal_lt_kappaVal_of_lt hR ba aA
    rw [K] at lb
    exact ⟨f,⟨I.1,fun x hx y hy=>(I.2.1 x hx y hy).1,fun x hx y hy=>(I.2.2 x hx y hy).1⟩,
      fun x hx=>(F x hx).2.trans_lt lb⟩)
  have W : R 1 (kappaVal R a) (lhVal a+1) := K.symm ▸ R'
  exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 W)

#print axioms native_comp_diagram_copy
#print axioms tower_supply_forces_next_epsilon
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation

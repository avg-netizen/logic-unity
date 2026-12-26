-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeUpExpand; 229 of 245 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeCellExpand
import LogicUnity.CrossRepo.DotRelativeCofinalPaste
import LogicUnity.CrossRepo.DotRelativeUniformNormalize

/-! # DotRelativeUpExpand

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeUpExpand:
`relative_up_expands`.
-/

namespace LogicUnity.CrossRepo.DotRelativeUpExpand

open Ordinal Classical

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 proper_rel1_dvd on_grid grid_mono Cover Cof Up)

open RnCarlson2016Part1Sec2 DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoLaws

open RelativeRowTwoSkeleton RelativeRowTwoReach RelativeOrderReductionChart RelativeOrderReductionExpand

open DotRelativeFirstProject DotRelativeProjectCover DotRelativeUpProject

open DotRelativeUniformNormalize DotRelativeCellExpand DotRelativeRigidPalette DotRelativeCofinalPaste

theorem relative_up_expands {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M) (a0 : 0 < a) (ab : a < b)
    (bM : rchart ρ α ν b≤ M) (H : RelBelowAgreement ρ α ν b)
    (r : rel1 α a b) (U : Up α (rel1 α) (rel2 α) a b) :
    Up ρ (rel1 ρ) (rel2 ρ) (rchart ρ α ν a) (rchart ρ α ν b) := by
  classical
  let k := relKappa ρ α
  let l := rchart ρ α ν
  let low := rlow ρ α ν
  let p := pin ν k
  have ap := C.ap
  have kp := kappa_pos C.hk ap
  have m : StrictMono l := rchart_strictMono C.hk ap
  have va : ν < l a := (rchart_zero' ap).symm.trans_lt (m a0)
  have aa0 : 0 < l a := zero_le.trans_lt va
  have nr := chart_first_expand C S a0 ab bM H r
  have ad := proper_rel1_dvd ap ab r
  have aCut : l a=ν+k*(a/α) := by
    change ν+k*(a/α)+relKappa ρ (a%α)=_
    rw [Ordinal.mod_eq_zero_of_dvd ad,relKappa_zero,add_zero]
  have lim : Order.IsSuccLimit (l a) := by
    refine ⟨not_isMin_iff.2 ⟨0,aa0⟩,?_⟩
    intro x hx
    obtain ⟨q,lo,hi⟩ := relative_chart_grid_cofinal C S a0 ab bM nr x hx.lt
    exact hx.2 lo hi
  intro X Y xa ya CX CY xy CofN u ub
  let D := insert ν (X.filter (fun x=>ν≤ x ∧ k∣x))
  let Dq := D.image low
  have Dv (d : O) (hd : d∈D) : ν≤ d ∧ d < l a ∧ k∣d := by
    rcases Finset.mem_insert.1 hd with rfl|h
    · exact ⟨le_rfl,va,S.dvd⟩
    · exact ⟨(Finset.mem_filter.1 h).2.1,xa _ (Finset.mem_filter.1 h).1,(Finset.mem_filter.1 h).2.2⟩
  have lcut (z : O) (vz : ν≤ z) (za : z < l a) : low z < a :=
    m.lt_iff_lt.1 ((rchart_rlow_le C.p C.hk ap vz).trans_lt za)
  have Dqa (d : O) (hd : d∈Dq) : d < a := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hd
    exact lcut z (Dv z hz).1 (Dv z hz).2.1
  have Dp (d : O) (hd : d∈D) : p d=d := by
    have j := slot_split (k:=k) (Dv d hd).1
    rw [(DotWilkenHeight.rem_eq_zero_iff kp S.dvd (Dv d hd).1).2 (Dv d hd).2.2,add_zero] at j
    exact j
  have Dqd (d : O) (hd : d∈Dq) : α∣d := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hd
    change α ∣ rlow ρ α ν z
    rw [(grid_lower_exact C S.dvd (Dv z hz).1 (Dv z hz).2.2).1]
    exact dvd_mul_right _ _
  have Dcl : IsRhoClosed α (↑Dq:Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro z hz
    rwa [(fOp_zero_eq_self_iff_dvd ap).2 (Dqd z hz)]
  obtain ⟨q,ql,qu⟩ := relative_chart_grid_cofinal C S a0 ab bM nr _
    (max_lt ((Finset.sup_lt_iff aa0).2 xa) va)
  let c := ν+k*q
  have vc : ν < c := (le_max_right _ _).trans_lt ql
  have Xc (x : O) (hx : x∈X) : x < c :=
    ((Finset.le_sup (f:=id) hx).trans (le_max_left _ _)).trans_lt ql
  have Dc (x : O) (hx : x∈D) : x < c := by
    rcases Finset.mem_insert.1 hx with rfl|hx
    · exact vc
    · exact Xc x (Finset.mem_filter.1 hx).1
  obtain ⟨W0,w00,wk0,norm⟩ := relative_uniform_envelopes C S a0 ab bM nr xa CX CY xy CofN
  let W := W0∪W0.image (fOp ρ 0)
  have w0 : 0∈W := Finset.mem_union_left _ w00
  have wk (w : O) (wm : w∈W) : w < k := by
    rcases Finset.mem_union.1 wm with wm|wm
    · exact wk0 w wm
    · obtain ⟨x,xm,rfl⟩ := Finset.mem_image.1 wm
      exact (fOp_zero_le _ _).trans_lt (wk0 x xm)
  have WC : IsRhoClosed ρ (↑W:Set O) := by
    apply (lemma_2_2_3_f0 C.p).2
    intro w wm
    apply Finset.mem_union_right
    rcases Finset.mem_union.1 wm with wm|wm
    · exact Finset.mem_image_of_mem _ wm
    · obtain ⟨x,xm,rfl⟩ := Finset.mem_image.1 wm
      have d : ρ∣fOp ρ 0 x := by rw [fOp_zero]; exact dvd_mul_right _ _
      rw [(fOp_zero_eq_self_iff_dvd C.p).2 d]
      exact Finset.mem_image_of_mem _ xm
  let T (A : Finset O) := rectangle A W
  let B : Set (Finset O) := {Q | ∃ A : Finset O, A.card≤Y.card ∧
    (∀ i∈A,c < i ∧ ν ≤ i ∧ i < l a ∧ k ∣ i) ∧ Q=(T A).image low ∧
    ∃ f : O→O, Cover ρ (rel1 ρ) (rel2 ρ) X Y f ∧ (∀ y∈Y,f y∈T A)}
  have Tb (A : Finset O) (ok : ∀ i∈A,c < i ∧ ν ≤ i ∧ i < l a ∧ k ∣ i)
      (z : O) (hz : z∈T A) : c < z ∧ z < l a := by
    obtain ⟨v,hv,t,ht,eq⟩ := mem_rectangle.1 hz
    refine ⟨((ok v hv).1.trans_le le_self_add).trans_eq eq,?_⟩
    rw [aCut]
    apply rectangle_lt_grid kp wk _ _ hz
    intro x hx
    obtain ⟨j,e⟩ := on_grid kp S.dvd (ok x hx).2.2.2 (ok x hx).2.1
    exact ⟨j,(grid_mono kp ν).lt_iff_lt.1 (e.symm.trans_lt ((ok x hx).2.2.1.trans_eq aCut)),e⟩
  have Tpin (A : Finset O) (ok : ∀ i∈A,c < i ∧ ν ≤ i ∧ i < l a ∧ k ∣ i)
      (z : O) (hz : z∈T A) : p z∈T A := by
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_rectangle.1 hz
    obtain ⟨j,rfl⟩ := on_grid kp S.dvd (ok i hi).2.2.2 (ok i hi).2.1
    have eq : p (ν+k*j+t)=ν+k*j := congrArg (fun q=>ν+k*q)
      (cell_coords (v:=ν) (q:=j) (wk t ht)).1
    rw [eq]; exact mem_rectangle.2 ⟨_,hi,0,w0,add_zero _⟩
  have cofB (w : O) (wl : w < a) : ∃ Q∈B,∀ z∈Q,w < z := by
    obtain ⟨A,ac,ah,f,F,fy0⟩ := norm (max c (l w)) (max_lt qu (m wl))
    have ok (i : O) (hi : i∈A) : c < i ∧ ν ≤ i ∧ i < l a ∧ k ∣ i :=
      ⟨(le_max_left _ _).trans_lt (ah i hi).1,(ah i hi).2⟩
    have fy (y : O) (ym : y∈Y) : f y∈T A := by
      obtain ⟨p,pm,t,tm,E⟩ := mem_rectangle.1 (fy0 y ym)
      exact mem_rectangle.2 ⟨p,pm,t,Finset.mem_union_left _ tm,E⟩
    refine ⟨(T A).image low,⟨A,ac,ok,rfl,f,F,fy⟩,?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨i,hi,r,hr,eq⟩ := mem_rectangle.1 ht
    have vi := (ah i hi).2.1
    have ei := (grid_lower_exact C S.dvd vi (ah i hi).2.2.2).2
    have lt : w < low i := m.lt_iff_lt.1 ((le_max_right _ _).trans_lt ((ah i hi).1.trans_eq ei.symm))
    exact lt.trans_le (rlow_mono C.p C.hk ap vi (le_self_add.trans_eq eq))
  let K := insert 0 (W.image (ridx ρ))
  have Qcl (A : Finset O) (ok : ∀ i∈A,c < i ∧ ν ≤ i ∧ i < l a ∧ k ∣ i) :
      IsRhoClosed α (↑((T A).image low):Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
    rw [fOp_zero]
    change α*((rlow ρ α ν x)/α)∈(T A).image low
    rw [(rlow_split C.p C.hk ap x).1,←lower_pin_code C x]
    exact Finset.mem_image_of_mem _ (Tpin A ok x hx)
  have Bok (Q : Finset O) (hQ : Q∈B) :
      (Dq∪Q).card≤Dq.card+Y.card*W.card ∧ (∀ z∈Q,z < a) ∧
        (∀ d∈Dq,∀ z∈Q,d < z) ∧ (∀ z∈Dq∪Q,RnCarlson2016Part1Sec2.rem α z∈K) ∧
        IsRhoClosed α (↑(Dq∪Q):Set O) := by
    obtain ⟨A,ac,ok,rfl,f,hf,fy⟩ := hQ
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans ((rectangle_card _ _).trans (Nat.mul_le_mul_right _ ac))) _),
      ?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
      exact lcut x (vc.le.trans (Tb A ok x hx).1.le) (Tb A ok x hx).2
    · intro d hd z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨i,hi,t,ht,eq⟩ := mem_rectangle.1 hy
      have vi := (ok i hi).2.1
      have ex := (grid_lower_exact C S.dvd (Dv x hx).1 (Dv x hx).2.2).2
      have ei := (grid_lower_exact C S.dvd vi (ok i hi).2.2.2).2
      have lt : low x < low i := m.lt_iff_lt.1 (ex.trans_lt ((Dc x hx).trans ((ok i hi).1.trans_eq ei.symm)))
      exact lt.trans_le (rlow_mono C.p C.hk ap vi (le_self_add.trans_eq eq))
    · intro z hz
      rcases Finset.mem_union.1 hz with hz|hz
      · rw [(rem_eq_zero_iff_dvd ap).2 (Dqd z hz)]; exact Finset.mem_insert_self _ _
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨i,hi,w,hw,rfl⟩ := mem_rectangle.1 hx
        obtain ⟨j,rfl⟩ := on_grid kp S.dvd (ok i hi).2.2.2 (ok i hi).2.1
        change (rlow ρ α ν (ν+k*j+w))%α∈K
        rw [rlow_cell C.p C.hk (wk w hw),(mul_add_coords j (ridx_lt C.p C.hk (wk w hw))).2]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
    · rw [Finset.coe_union]; exact lemma_2_2_4_union Dcl (Qcl _ ok)
  obtain ⟨Q,hQ,CQ⟩ := cofinal_palette_fibre ap a0 cofB Bok
  have Qb := (Bok Q hQ).2
  obtain ⟨A,ac,ok,rfl,f,F,fy⟩ := hQ
  let Z := D∪T A
  have Zc : IsRhoClosed ρ (↑Z:Set O) := by
    rw [Finset.coe_union]
    have Dρ (z : O) (zm : z∈D) : ρ∣z := C.rk.trans (Dv z zm).2.2
    have DC : IsRhoClosed ρ (↑D:Set O) :=
      (lemma_2_2_3_f0 C.p).2 fun z zm=>by rwa [(fOp_zero_eq_self_iff_dvd C.p).2 (Dρ z zm)]
    exact lemma_2_2_4_union DC (rectangle_closed C.p (fun z zm=>C.rk.trans (ok z zm).2.2.2) WC)
  have Zp (z : O) (hz : z∈Z) : p z∈Z :=
    (Finset.mem_union.1 hz).elim (fun h=>Finset.mem_union_left _ (by rwa [Dp z h]))
      (fun h=>Finset.mem_union_right _ (Tpin A ok z h))
  have Zv (z : O) (hz : z∈Z) : ν≤ z ∧ z < l a := by
    rcases Finset.mem_union.1 hz with hz|hz
    · exact ⟨(Dv z hz).1,(Dv z hz).2.1⟩
    · exact ⟨vc.le.trans (Tb A ok z hz).1.le,(Tb A ok z hz).2⟩
  let u' := max u (l a)
  have u'v : ν≤ u' := va.le.trans (le_max_right _ _)
  have u'b : u'<l b := max_lt ub (m ab)
  obtain ⟨g,G,gB⟩ := U Dq ((T A).image low) Dqa Qb.1 Dcl (Qcl _ ok) Qb.2.1 CQ
    (low u') (m.lt_iff_lt.1 ((rchart_rlow_le C.p C.hk ap u'v).trans_lt u'b))
  have lowv : low ν=0 := by
    have e := rlow_rchart C.p C.hk ap (ν:=ν) 0
    rwa [rchart_zero' ap] at e
  have g0 := G.2 0 (by rw [←lowv]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have G' : IsRhoCovering α (rel1 α) (rel2 α) (↑(Z.image low):Set O) g := by
    simpa [Z,Finset.image_union,Dq] using G.1
  have gu (z : O) (hz : z∈Z) : g (low z) < b := by
    rcases Finset.mem_union.1 hz with hz|hz
    · rw [G.2 _ (Finset.mem_image_of_mem _ hz)]
      exact (Dqa _ (Finset.mem_image_of_mem _ hz)).trans ab
    · exact (gB _ (Finset.mem_image_of_mem _ hz)).2
  let j := cellExpand ρ α ν g
  obtain ⟨J,jb,jfix0,jgrid,jlow⟩ := cell_expand_cover C S Zc
    (fun z hz=>⟨(Zv z hz).1,(Zv z hz).2.trans (m ab)⟩) Zp H g0 G' gu bM
  have jfix (d : O) (hd : d∈D) : j d=d :=
    jfix0 d (Finset.mem_union_left _ hd) (by
      change g (low (p d))=low (p d)
      rw [Dp d hd]; exact G.2 _ (Finset.mem_image_of_mem _ hd))
  have ju (z : O) (hz : z∈T A) : u'<j z := by
    have lv : ν≤ j z := le_self_add.trans le_self_add
    have lt := (gB _ (Finset.mem_image_of_mem _ hz)).1
    apply lt_of_not_ge
    intro q
    apply lt.not_ge
    have e := rlow_mono C.p C.hk C.ap lv q
    rwa [jlow z (Finset.mem_union_right _ hz)] at e
  have XD (x : O) (xm : x∈X) (y : O) (ym : y∈Y) (r : rel2 ρ x y) : x∈D := by
    have R := (F.1.2.2 _ (Finset.mem_union_left _ xm) _ (Finset.mem_union_right _ ym)).2 r
    rw [F.2 _ xm] at R
    have fY := Tb A ok _ (fy y ym)
    have vv : ν≤ x := le_of_not_gt (fun lt=>no_rel2_into_reach_of_min2 C.p S.min2 lt
      (S.reach _ (vc.le.trans fY.1.le) ((fY.2.trans (m ab)).le.trans (bM.trans S.top))) R)
    have dd := C.dvd1 (dvd_add S.dvd (dvd_mul_right _ _ : k∣k*q))
      (relative_first_between (Xc _ xm).le fY.1.le (rel2_le_rel1 R))
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨xm,vv,dd⟩)
  let h := j ∘ f
  have C' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) h := by
    have F' := restrict_cover F.1 (fun _ z=>Finset.mem_union_right _ z) CY
    apply lemma_2_9_1 F' _ J
    rintro _ ⟨y,ym,rfl⟩
    exact Finset.mem_union_right _ (fy y ym)
  have range (y : O) (ym : y∈Y) : u'<h y ∧ h y < l b :=
    ⟨ju _ (fy y ym),jb _ (Finset.mem_union_right _ (fy y ym))⟩
  obtain ⟨g,G,gEq⟩ := paste_cofinal_cover C.p lim nr CX CY xa xy CofN C'
    (fun y ym=>⟨(le_max_right _ _).trans (range y ym).1.le,(range y ym).2.le⟩) (by
      intro x xm y ym r
      have d := XD x xm y ym r
      have rr := (F.1.2.2 _ (Finset.mem_union_left _ xm) _ (Finset.mem_union_right _ ym)).2 r
      rw [F.2 _ xm] at rr
      have e := (J.2.2 x (Finset.mem_union_left _ d) (f y) (Finset.mem_union_right _ (fy y ym))).2 rr
      change rel2 ρ (j x) (j (f y)) at e
      rwa [jfix _ d] at e)
  exact ⟨g,G,fun y ym=>⟨(le_max_left _ _).trans_lt ((range y ym).1.trans_eq (gEq y ym).symm),
    (gEq y ym).trans_lt (range y ym).2⟩⟩

end LogicUnity.CrossRepo.DotRelativeUpExpand

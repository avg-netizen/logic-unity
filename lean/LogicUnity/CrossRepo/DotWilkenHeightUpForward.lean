import LogicUnity.CrossRepo.DotWilkenHeightNativeNormalize
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon Up Cof Cover rel1 rel2 native_kappa_gt_one on_grid grid_mono proper_rel1_dvd)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlson2016Part1Sec2
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)

theorem relative_up_expands {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<Alexander313.Carlson.coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    (r1 : rel1 α a b) (UpA : Up α (rel1 α) (rel2 α) a b) :
    Up 1 (rows 1) (rows 2) (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let low := lowerChart rows α v
  let p := pin v k
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : lift 0=v := chart_zero rows hR
  have va : v<lift a := ve ▸ m pa
  have aa0 : 0<lift a := zero_le.trans_lt va
  have nr := (chart_first_column hR aa ep ξμ pa ab bJ bc H).1 r1
  have ad := proper_rel1_dvd ap ab r1
  have aCut : lift a=v+k*(a/α) := by
    change (v+k*(a/α))+kappaVal rows (a%α)=_
    have z := (rem_eq_zero_iff_dvd ap).2 ad
    change a%α=0 at z
    rw [z,kappaVal_zero hR,add_zero]
  intro X Y xa ya _ _ xy CofN u ub
  have coN : RnCarlson2016BasicLemmas.CofinalCovers rows X Y (lift a) := by
    intro x xa
    obtain ⟨g,G,gb⟩ := CofN x xa
    obtain ⟨gm,gr,gx⟩ := DotWilkenHeightPure.cover_one.1 G
    refine ⟨Y.image g,?_,g,⟨⟨gm,fun i hi j hj=>(gr i hi j hj).1,
      fun i hi j hj=>(gr i hi j hj).2⟩,gx⟩,rfl⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact gb y hy
  let D := insert v (X.filter (fun x=>v≤x ∧ k∣x))
  let Dq := D.image low
  have Dv (d : O) (hd : d∈D) : v≤d ∧ d<lift a ∧ k∣d := by
    rcases Finset.mem_insert.mp hd with rfl|h
    · exact ⟨le_rfl,va,vd⟩
    · exact ⟨(Finset.mem_filter.mp h).2.1,xa _ (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.2⟩
  have Dqa (d : O) (hd : d∈Dq) : d<a := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    exact (lower_lift_cut hR aa ep (Dv z hz).1).2 (Dv z hz).2.1
  have Dp (d : O) (hd : d∈D) : p d=d := by
    have j := slot_split (k:=k) (Dv d hd).1
    rw [(DotWilkenHeight.rem_eq_zero_iff kp vd (Dv d hd).1).2 (Dv d hd).2.2,add_zero] at j
    exact j
  have Dqd (d : O) (hd : d∈Dq) : α∣d := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    rw [←show low (p z)=low z from congrArg low (Dp z hz)]
    change α ∣ lowerChart rows α v (pin v k z)
    rw [lower_pin hR kp] 
    exact dvd_mul_right _ _
  have Dcl : IsRhoClosed α (↑Dq : Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro z hz
    rwa [show fOp α 0 z=z from (fOp_zero_eq_self_iff_dvd ap).2 (Dqd z hz)]
  obtain ⟨q,ql,qu⟩ := native_grid_cofinal hR aa ep ξμ pa ab bJ nr _
    (max_lt ((Finset.sup_lt_iff aa0).2 xa) va)
  let c := v+k*q
  have vc : v<c := (le_max_right _ _).trans_lt ql
  have Xc (x : O) (hx : x∈X) : x<c :=
    ((Finset.le_sup (f:=id) hx).trans (le_max_left _ _)).trans_lt ql
  have Dc (x : O) (hx : x∈D) : x<c := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact vc
    · exact Xc x (Finset.mem_filter.mp hx).1
  obtain ⟨W,w0,wk,norm⟩ := native_uniform_envelopes hR aa ep ξμ pa ab bJ nr xa coN
  let Tail (M : Finset O) := rectangle M W
  let B : Set (Finset O) := {Q | ∃ M : Finset O, M.card≤Y.card ∧
    (∀ i ∈ M, c < i ∧ i < lift a ∧ k ∣ i) ∧ Q=(Tail M).image low ∧
    ∃ f : O→O, IsCovering rows (X∪Y) f ∧ (∀ x∈X,f x=x) ∧ (∀ y∈Y,f y∈Tail M)}
  have Tb (M : Finset O) (Mok : ∀ i ∈ M, c < i ∧ i < lift a ∧ k ∣ i)
      (z : O) (hz : z∈Tail M) : c<z ∧ z<lift a := by
    obtain ⟨p,hp,t,ht,eq⟩ := mem_rectangle.mp hz
    refine ⟨((Mok p hp).1.trans_le le_self_add).trans_eq eq,?_⟩
    rw [aCut]
    apply rectangle_lt_grid kp wk _ _ hz
    intro x hx
    obtain ⟨j,e⟩ := on_grid kp vd (Mok x hx).2.2 (vc.le.trans (Mok x hx).1.le)
    exact ⟨j,(grid_mono kp v).lt_iff_lt.mp (e.symm.trans_lt ((Mok x hx).2.1.trans_eq aCut)),e⟩
  have Tpin (M : Finset O) (Mok : ∀ i ∈ M, c < i ∧ i < lift a ∧ k ∣ i)
      (z : O) (hz : z∈Tail M) : p z∈Tail M := by
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_rectangle.mp hz
    obtain ⟨j,rfl⟩ := on_grid kp vd (Mok i hi).2.2 (vc.le.trans (Mok i hi).1.le)
    have pEq : p (v+k*j+t)=v+k*j := by
      change v+k*slot v k (v+k*j+t)=_
      rw [(chart_coords (wk t ht)).1]
    rw [pEq]
    exact mem_rectangle.mpr ⟨_,hi,0,w0,add_zero _⟩
  have cofB (w : O) (wl : w<a) : ∃ Q∈B,∀ z∈Q,w<z := by
    obtain ⟨M,mc,mh,f,fc,fx,fy⟩ := norm (max c (lift w)) (max_lt qu (m wl))
    have MOk (i : O) (hi : i∈M) : c < i ∧ i < lift a ∧ k ∣ i := ⟨(le_max_left _ _).trans_lt (mh i hi).1,
      (mh i hi).2.2.1,(mh i hi).2.2.2⟩
    refine ⟨(Tail M).image low,⟨M,mc,MOk,rfl,f,fc,fx,fy⟩,?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi,r,hr,eq⟩ := mem_rectangle.mp ht
    have vi := (mh i hi).2.1
    have ei := (expand_root hR aa ep vd vi (mh i hi).2.2.2 id).1
    have lt : w<low i := m.lt_iff_lt.mp ((le_max_right _ _).trans_lt ((mh i hi).1.trans_eq ei.symm))
    exact lt.trans_le (lower_mono hR aa ep vi (le_self_add.trans_eq eq))
  let K := insert 0 (W.image kIndex)
  have Qcl (M : Finset O) (Mok : ∀ i ∈ M, c < i ∧ i < lift a ∧ k ∣ i) :
      IsRhoClosed α (↑((Tail M).image low):Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [fOp_zero]
    change rhoPin α (low x)∈(Tail M).image low
    rw [lower_rhoPin hR aa ep]
    exact Finset.mem_image_of_mem _ (Tpin M Mok x hx)
  have Bok (Q : Finset O) (hQ : Q∈B) :
      (Dq∪Q).card≤Dq.card+Y.card*W.card ∧ (∀ z∈Q,z<a) ∧
        (∀ d∈Dq,∀ z∈Q,d<z) ∧ (∀ z∈Dq∪Q,RnCarlson2016Part1Sec2.rem α z∈K) ∧
        IsRhoClosed α (↑(Dq∪Q):Set O) := by
    obtain ⟨M,mc,md,rfl,f,hf,fx,fy⟩ := hQ
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans ((rectangle_card _ _).trans (Nat.mul_le_mul_right _ mc))) _),
      ?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (lower_lift_cut hR aa ep (vc.le.trans (Tb M md x hx).1.le)).2 (Tb M md x hx).2
    · intro d hd z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,hi,w,hw,eq⟩ := mem_rectangle.mp hy
      have vi := vc.le.trans (md i hi).1.le
      have ex := (expand_root hR aa ep vd (Dv x hx).1 (Dv x hx).2.2 id).1
      have ei := (expand_root hR aa ep vd vi (md i hi).2.2 id).1
      have lt : low x<low i := m.lt_iff_lt.mp (ex.trans_lt ((Dc x hx).trans
        ((md i hi).1.trans_eq ei.symm)))
      exact lt.trans_le (lower_mono hR aa ep vi (le_self_add.trans_eq eq))
    · intro z hz
      rcases Finset.mem_union.mp hz with hz|hz
      · rw [(rem_eq_zero_iff_dvd ap).2 (Dqd z hz)]
        exact Finset.mem_insert_self _ _
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨i,hi,w,hw,rfl⟩ := mem_rectangle.mp hx
        obtain ⟨j,rfl⟩ := on_grid kp vd (md i hi).2.2 (vc.le.trans (md i hi).1.le)
        have C := chart_coords (v:=v) (q:=j) (wk w hw)
        have kw := (lt_kappaVal_iff_kIndex_lt hR aa).1 (wk w hw)
        change (α*slot v k (v+k*j+w)+kIndex (rem v k (v+k*j+w)))%α∈K
        rw [C.1,C.2,(rhoPin_coords kw).2]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
    · rw [Finset.coe_union]
      exact lemma_2_2_4_union Dcl (Qcl _ md)
  obtain ⟨Q,hQ,CQ⟩ := cofinal_palette_fibre ap pa cofB Bok
  have Qb := (Bok Q hQ).2
  obtain ⟨M,mc,md,rfl,f,F,fx,fy⟩ := hQ
  let Z := D∪Tail M
  have Z0 : v∈Z := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have Zp (z : O) (hz : z∈Z) : p z∈Z :=
    (Finset.mem_union.mp hz).elim (fun h=>Finset.mem_union_left _ (by rwa [Dp z h]))
      (fun h=>Finset.mem_union_right _ (Tpin M md z h))
  have Zv (z : O) (hz : z∈Z) : v≤z ∧ z<lift a := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ⟨(Dv z hz).1,(Dv z hz).2.1⟩
    · exact ⟨vc.le.trans (Tb M md z hz).1.le,(Tb M md z hz).2⟩
  let u' := max u (lift a)
  have u'v : v≤u' := va.le.trans (le_max_right _ _)
  have u'b : u'<lift b := max_lt ub (m ab)
  obtain ⟨g,G,gB⟩ := UpA Dq ((Tail M).image low) Dqa Qb.1 Dcl (Qcl _ md) Qb.2.1 CQ
    (low u') ((lower_lift_cut hR aa ep u'v).2 u'b)
  have g0 := G.2 0 (by rw [←show low v=0 from ve ▸ chart_inverse hR aa ep];
                          exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  have G' : IsRhoCovering α (rel1 α) (rel2 α) (↑(Z.image low):Set O) g := by
    simpa [Z,Finset.image_union,Dq] using G.1
  have zbelow (z : O) (hz : z∈Z) := (lower_lift_cut hR aa ep (Zv z hz).1).2
    ((Zv z hz).2.trans (m ab))
  have gu (z : O) (hz : z∈Z) : g (low z)<b := by
    rcases Finset.mem_union.mp hz with hz|hz
    · rw [G.2 _ (Finset.mem_image_of_mem _ hz)]
      exact (Dqa _ (Finset.mem_image_of_mem _ hz)).trans ab
    · exact (gB _ (Finset.mem_image_of_mem _ hz)).2
  let j := expandCover rows α v g
  have E := expand_geometry (L:=b) hR aa ep (fun z hz=>(Zv z hz).1) Zp G'
  have jv (z : O) : v≤j z := expand_ge_base rows α v g z
  have jb (z : O) (hz : z∈Z) : j z<lift b := (lower_lift_cut hR aa ep (jv z)).1
    ((expand_code hR aa ep E hz).trans_lt (gu z hz))
  have J := expand_relative_cover hR aa ep ξμ Z0
    (fun z hz=>⟨(Zv z hz).1,((Zv z hz).2.trans (m ab)).le.trans bJ.2⟩) Zp zbelow
    H g0 G' gu (fun z hz=>⟨jv z,(jb z hz).le.trans bJ.2⟩)
  have jfix (d : O) (hd : d∈D) : j d=d := by
    apply expand_fixed hR aa ep (Dv d hd).1
    change g (low (p d))=low (p d)
    rw [Dp d hd]
    exact G.2 _ (Finset.mem_image_of_mem _ hd)
  have ju (z : O) (hz : z∈Tail M) : u'<j z := by
    have lt := (gB _ (Finset.mem_image_of_mem _ hz)).1
    exact lt_of_not_ge (fun q=>lt.not_ge (by
      rw [←expand_code hR aa ep E (Finset.mem_union_right _ hz)]
      exact lower_mono hR aa ep (jv z) q))
  let X' := X.filter fun x => ∃ y∈Y,rows 2 x y
  have XD (x : O) (hx : x∈X') : x∈D := by
    obtain ⟨xx,y,hy,rr⟩ := Finset.mem_filter.mp hx
    have R := F.2.2 _ (Finset.mem_union_left _ xx) _ (Finset.mem_union_right _ hy) rr
    rw [fx _ xx] at R
    have vv : v≤x := le_of_not_gt (fun h => native_no_external_second hR aa ep ξμ h
      ⟨vc.le.trans (Tb M md _ (fy _ hy)).1.le,((Tb M md _ (fy _ hy)).2.trans (m ab)).le.trans bJ.2⟩ R)
    have dd := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
      ((laws hR).between (rows2_rows1 hR R) (Xc x xx).le (Tb M md _ (fy _ hy)).1.le)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨xx,vv,dd⟩)
  let f1 := j ∘ f
  have f1C : IsCovering rows (X'∪Y) f1 := by
    apply (F.mono_set (fun z hz=>Finset.mem_union.mpr ((Finset.mem_union.mp hz).imp
      (fun hx=>(Finset.mem_filter.mp hx).1) id))).comp
    apply J.mono_set
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp ht with hx|hy
    · rw [fx _ (Finset.mem_filter.mp hx).1]
      exact Finset.mem_union_left _ (XD t hx)
    · exact Finset.mem_union_right _ (fy t hy)
  let Yt := Y.image f1
  have tf (z : O) (hz : z∈Yt) : u'<z ∧ z<lift b := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨ju _ (fy _ hy),jb _ (Finset.mem_union_right _ (fy _ hy))⟩
  obtain ⟨h,⟨hc,hx⟩,im⟩ := RnCarlson2016BasicLemmas.lemma_3_10 hR xy ya nr
    (fun x hx z hz=>(xa x hx).trans ((le_max_right _ _).trans_lt (tf z hz).1))
    (fun z hz=>(tf z hz).2) coN ⟨f1,⟨f1C,fun x hx=>by
      show j (f x)=x
      rw [fx x (Finset.mem_filter.mp hx).1,jfix x (XD x hx)]⟩,rfl⟩
  refine ⟨h,DotWilkenHeightPure.cover_one.2
    ⟨hc.1,fun x hx y hy=>⟨hc.2.1 x hx y hy,hc.2.2 x hx y hy⟩,hx⟩,?_⟩
  intro y hy
  have zt : h y∈Yt := im ▸ Finset.mem_image_of_mem _ hy
  exact ⟨(le_max_left _ _).trans_lt (tf _ zt).1,(tf _ zt).2⟩

set_option pp.fullNames true in
#print axioms relative_up_expands
end LogicUnity.CrossRepo.DotWilkenHeight

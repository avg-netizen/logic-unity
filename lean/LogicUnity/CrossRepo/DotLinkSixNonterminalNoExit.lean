import LogicUnity.CrossRepo.DotLinkSixRelativeBoundary
import LogicUnity.CrossRepo.DotLinkSixRelativeAtCut

namespace LogicUnity.CrossRepo.DotLinkSixNonterminalNoExit
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 Pull rel2_spec rel1_refl rel1_le rel2_le)
open RnCarlson2016Part1Sec2
open DotWilkenHeight RelativeMuFirstLevel RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws
open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeLocalCompletion
open DotRelativeProjectCover DotLinkSixRelativeBoundary DotLinkSixRelativeAtCut

/-- A positive nonterminal relative chart cannot cut a row-one
component in the new base. Carlson Part II, §3, for arbitrary ρ. -/
theorem relative_nonterminal_no_exit {ρ α L ξ a c : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ep : (ω:O)^α=α) (ξ0 : 0<ξ) (ξμ : ξ<relMuVal ρ (relKappa ρ α) L)
    (pa : 0<a) (ac : a≤c)
    (endp : rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) c=
      relNuVal ρ (relKappa ρ α) L (ξ+1)) :
    ¬ rel1 α a (c+1) := by
  let k := relKappa ρ α
  let v := relNuVal ρ k L ξ
  let V := relNuVal ρ k L (ξ+1)
  let M := relLh2 ρ v
  let l := rchart ρ α v
  have p := C.p
  have ap := C.ap
  have kp := kappa_pos C.hk ap
  have sm : StrictMono l := rchart_strictMono C.hk ap
  have va : v<l a := (rchart_zero' ap).symm.trans_lt (sm pa)
  have vD := (nuVal_mem_nuSet p B ξμ.le).2.1
  have Vdata := nuVal_mem_nuSet p B (Order.add_one_le_of_lt ξμ)
  have data := nuVal_le_lh2_le_L p B ξμ.le
  have step : V=M+k := relNuVal_succ_eq_lh2_add_kappa p B ξμ
  obtain ⟨q,Q⟩ := DotAnswerCoreWall.on_grid kp vD data.2.2 data.1
  change M=v+k*q at Q
  have eV : l c=V := endp
  have ce : c=α*(q+1) := sm.injective (by
    rw [eV,step,Q,add_assoc,←mul_add_one]
    change v+k*(q+1)=rchart ρ α v (α*(q+1))
    rw [←add_zero (α*(q+1)),rchart_mul_add _ ap,relKappa_zero,add_zero])
  intro r
  have acl : a<c := by
    rcases ac.lt_or_eq with lt|e
    · exact lt
    · have ll : α*q<a := ((mul_lt_mul_iff_right₀ ap).2 (lt_add_one q)).trans_eq (e.trans ce).symm
      obtain ⟨_,lo,hi,j,rfl⟩ := rel_strict_mult_cofinal ap (ac.trans_lt (lt_add_one c)) r _ ll
      exact (((mul_lt_mul_iff_right₀ ap).1 lo).not_ge
        (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ ap).1 (hi.trans_eq (e.trans ce))))).elim
  have aV : l a<V := (sm acl).trans_eq endp
  have vV : v<V := va.trans aV
  have bar (z : O) (lo : v≤z) (hi : z<V) : z∈relBlockJBar ρ k L ξ := by
    unfold relBlockJBar
    rw [if_pos ξμ]
    exact ⟨lo,hi⟩
  have S : BlockStart ρ k L v (l a) := bar_block_start p B ξμ.le
    (bar _ (rchart_base_le _) aV)
  have H : RelBelowAgreement ρ α v (c+1) := by
    have agree (x y : O) (px : 0<x) (xc : x<c+1) (yc : y<c+1) :
        (rel1 α x y ↔ rel1 ρ (l x) (l y)) ∧ (rel2 α x y ↔ rel2 ρ (l x) (l y)) := by
      rcases (Order.le_of_lt_succ yc).lt_or_eq with yt|ey
      · exact chart_order_reduction_bar C W B ξμ.le px
          (bar _ (rchart_base_le _) ((sm yt).trans_eq endp))
      · subst y
        rcases (Order.le_of_lt_succ xc).lt_or_eq with xt|ex
        · obtain ⟨c',Ec,F,G⟩ := relative_nonterminal_closed_boundary C W B ep ξμ px
            ((sm xt).trans_eq endp)
          have eq := sm.injective (Ec.trans endp.symm)
          subst c'
          rw [show l c=V from endp]
          exact ⟨F,G⟩
        · subst x
          exact ⟨iff_of_true (rel1_refl _ _) (rel1_refl _ _),
            iff_of_true (rel2_refl _ _) (rel2_refl _ _)⟩
    exact agree
  have outside (x y : O) (xv : x<v) (vy : v≤y) : ¬rel2 ρ x y := by
    rcases lt_or_ge y V with lt|ge
    · exact rel_no_external_second_bar p B ξμ.le xv (bar _ vy lt)
    · exact noRel2Across_lh2 p B ξμ.le x (xv.le.trans data.1) y
        ((lt_add_of_pos_right M kp).trans_le (step ▸ ge))
  have P := relative_pull_at_cut C S pa (acl.trans (lt_add_one c)) le_rfl H outside r
  have Vupper : V<l (c+1) := endp.symm.trans_lt (sm (lt_add_one c))
  have down : Pull ρ (rel1 ρ) (rel2 ρ) v V (fun y z=>rel1 ρ y V → rel1 ρ z v) := by
    intro X Y Xv YV closed
    let D := insert V (insert v (X∪Y))
    let I := D.filter (· < l a)
    let J := D.filter (l a ≤ ·)
    have IJ : I∪J=D := splitFin D (l a)
    have vdρ : ρ∣v := C.rk.trans vD
    have VDρ : ρ∣V := C.rk.trans Vdata.2.1
    have clos : IsRhoClosed ρ (↑(I∪J):Set O) := by
      rw [IJ]
      apply (lemma_2_2_3_f0 p).2
      intro z hz
      change z∈D at hz
      rcases Finset.mem_insert.1 hz with rfl|hz
      · rw [(fOp_zero_eq_self_iff_dvd p).2 VDρ]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.1 hz with rfl|zXY
        · rw [(fOp_zero_eq_self_iff_dvd p).2 vdρ]; simp [D]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((lemma_2_2_3_f0 p).1 closed z zXY))
    have small (z : O) (hz : z∈I) : z<l a := (Finset.mem_filter.1 hz).2
    have large (z : O) (hz : z∈J) : l a≤z ∧ z<l (c+1) := by
      obtain ⟨u,h⟩ := Finset.mem_filter.1 hz
      refine ⟨h,?_⟩
      rcases Finset.mem_insert.1 u with rfl|u
      · exact Vupper
      · rcases Finset.mem_insert.1 u with rfl|u
        · exact vV.trans Vupper
        · rcases Finset.mem_union.1 u with x|y
          · exact (Xv z x).trans (vV.trans Vupper)
          · exact (YV z y).2.trans Vupper
    obtain ⟨f,F,sep,bf,div⟩ := P I J small large clos
    have vi : v∈I := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),va⟩
    have vj : V∈J := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _,aV.le⟩
    have fV : f V<l a := bf _ vj
    have vfv : v<f V := sep v vi V vj
    have dv : k∣f V := div V vj Vdata.2.1
    have cap : f V≤M := by
      have h : f V<M+k := (fV.trans aV).trans_eq step
      obtain ⟨q',qE⟩ := data.2.2
      change M=k*q' at qE
      rw [qE] at h ⊢
      exact le_mul_of_dvd_lt_add dv h
    have fv2 : rel2 ρ v (f V) := (rel2_nuVal_iff_mem_blockJ_dvd p B ξμ.le).2
      ⟨⟨vfv.le,cap⟩,dv⟩
    have sub (z : O) (hz : z∈X∪Y) : z∈I∪J :=
      IJ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    have fix (x : O) (hx : x∈X) : f x=x :=
      F.2 _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hx)),(Xv x hx).trans va⟩)
    have fc : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(X∪Y):Set O) f :=
      ⟨closed,⟨F.1.2.1.1.mono sub,fun x hx y hy i hi=>F.1.2.1.2 _ (sub x hx) _ (sub y hy) i hi⟩,
        fun x hx y hy=>F.1.2.2 _ (sub x hx) _ (sub y hy)⟩
    have fY (y : O) (hy : y∈Y) : v≤f y ∧ f y<f V := by
      have yij := sub y (Finset.mem_union_right _ hy)
      refine ⟨?_,F.1.2.1.1 yij (Finset.mem_union_right _ vj) (YV y hy).2⟩
      exact F.2 v vi ▸ F.1.2.1.1.monotoneOn (Finset.mem_union_left _ vi) yij (YV y hy).1
    let Y' := Y.image f
    have image : (↑(X∪Y):Set O).image f=↑(X∪Y') := by
      ext z
      simp only [Finset.coe_union,Finset.coe_image,Y']
      constructor
      · rintro ⟨w,wx|wy,rfl⟩
        · exact Or.inl (by simpa only [fix w wx] using wx)
        · exact Or.inr ⟨w,wy,rfl⟩
      · rintro (zx|⟨w,wy,rfl⟩)
        · exact ⟨z,Or.inl zx,fix z zx⟩
        · exact ⟨w,Or.inr wy,rfl⟩
    have cl' : IsRhoClosed ρ (↑(X∪Y'):Set O) := image ▸ lemma_2_9_3 p fc
    obtain ⟨g,G,se,gb,sg⟩ := (rel2_spec.1 fv2).2.2 X Y' Xv
      (fun y hy=> by obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hy; exact fY w hw) cl'
    refine ⟨g ∘ f,⟨lemma_2_9_1 fc image.le G.1,?_⟩,?_,?_,?_⟩
    · intro x hx
      change g (f x)=x
      rw [fix x hx,G.2 x hx]
    · exact fun x hx y hy=>se x hx _ (Finset.mem_image_of_mem f hy)
    · exact fun y hy=>gb _ (Finset.mem_image_of_mem f hy)
    · intro y hy r
      exact sg _ (Finset.mem_image_of_mem f hy)
        ((F.1.2.2 _ (sub y (Finset.mem_union_right _ hy)) _ (Finset.mem_union_right _ vj)).1 r)
  have impossible : rel2 ρ v V := rel2_spec.2 ⟨vV.le,rel_nu_up p B C.T ξ0 ξμ,down⟩
  exact Vdata.2.2 v vV impossible

theorem relative_nonterminal_bounds_component {ρ α L ξ a c t : O}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ep : (ω:O)^α=α) (ξ0 : 0<ξ) (ξμ : ξ<relMuVal ρ (relKappa ρ α) L)
    (pa : 0<a) (ac : a≤c)
    (endp : rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) c=
      relNuVal ρ (relKappa ρ α) L (ξ+1)) (r : rel1 α a t) :
    t≤c := by
  by_contra! ct
  exact relative_nonterminal_no_exit C W B ep ξ0 ξμ pa ac endp
    (relative_first_between (ac.trans (lt_add_one _).le) (Order.add_one_le_of_lt ct) r)

#print axioms relative_nonterminal_no_exit
#print axioms relative_nonterminal_bounds_component
end LogicUnity.CrossRepo.DotLinkSixNonterminalNoExit

-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeUniformNormalize; 243 of 256 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFiniteEnvelope
import LogicUnity.CrossRepo.DotRelativeUpProject

/-! # DotRelativeUniformNormalize

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeUniformNormalize:
`relative_uniform_envelopes`.
-/

namespace LogicUnity.CrossRepo.DotRelativeUniformNormalize

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel1_refl Cover Cof on_grid)

open RnCarlson2016Part1Sec2 DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoLaws

open RelativeRowTwoSkeleton RelativeOrderReductionChart RelativeOrderReductionExpand

open DotRelativeUpProject DotRelativeFirstProject DotRelativeFiniteEnvelope

/-- Uniformly shrink only the contents of cells, not their anchors.
The choice of one finite residual palette uses well-quasi-ordering of
finite tuples; it does not posit least relative incompressible copies. -/
theorem relative_uniform_envelopes {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M)
    (a0 : 0<a) (ab : a<b) (bM : rchart ρ α ν b≤M)
    (r : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b))
    {X Y : Finset O} (xa : ∀ x∈X,x<rchart ρ α ν a)
    (CX : IsRhoClosed ρ (↑X:Set O)) (CY : IsRhoClosed ρ (↑Y:Set O))
    (xy : ∀ x∈X, ∀ y∈Y,x<y) (co : Cof ρ (rel1 ρ) (rel2 ρ) X Y (rchart ρ α ν a)) :
    ∃ W : Finset O, 0∈W ∧ (∀ s∈W,s<relKappa ρ α) ∧
      ∀ u<rchart ρ α ν a, ∃ A : Finset O, A.card≤Y.card ∧
        (∀ f∈A,u<f ∧ ν≤f ∧ f<rchart ρ α ν a ∧ relKappa ρ α∣f) ∧
        ∃ f : O→O, Cover ρ (rel1 ρ) (rel2 ρ) X Y f ∧
        ∀ y∈Y,f y∈rectangle A W := by
  classical
  let k := relKappa ρ α
  let l := rchart ρ α ν
  have v0 : ν<l a := (DotRelativeProjectCover.rchart_zero' C.ap).symm.trans_lt
      ((rchart_strictMono C.hk C.ap (ν:=ν)) a0)
  have kp := kappa_pos C.hk C.ap
  have ad := strict_relative_chart_source C S.dvd ab r
  have aCut : l a=ν+k*(a/α) := by
    change ν+k*(a/α)+relKappa ρ (a%α)=_
    rw [Ordinal.mod_eq_zero_of_dvd ad,relKappa_zero,add_zero]
  have aa0 : 0<l a := zero_le.trans_lt v0
  let I := {y : O // y∈Y}
  let J := (I→I→Bool) × (I→Bool)
  let floor (i : I) : I := ⟨fOp ρ 0 i.val,(lemma_2_2_3_f0 C.p).1 CY i.val i.property⟩
  let good (σ : J) (v : I→O) : Prop :=
    (∀ i,v i<k) ∧
    (∀ i,(v i=0 ↔ σ.2 i=true)) ∧
    (∀ i j,σ.1 i j=true → i.val<j.val → v i<v j) ∧
    (∀ i j,σ.1 i j=true → σ.2 i=false →
      (rel1 ρ i.val j.val → rel1 ρ (v i) (v j)) ∧
      (rel2 ρ i.val j.val → rel2 ρ (v i) (v j))) ∧
    (∀ i, v i=v (floor i)+i.val%ρ ∧ ρ∣v (floor i))
  obtain ⟨W,w0,wK,choose⟩ := finite_vector_palette good kp (fun _ _ h=>h.1)
  refine ⟨W,w0,wK,?_⟩
  intro u ua
  have Xsup := (Finset.sup_lt_iff aa0).2 xa
  obtain ⟨j,jlo,jhi⟩ := relative_chart_grid_cofinal C S a0 ab bM r (max (max u (X.sup id)) ν)
    (max_lt (max_lt ua Xsup) v0)
  let w := ν+k*j
  obtain ⟨g,G,gB⟩ := co w jhi
  let F (i : I) := pin ν k (g i.val)
  let V (i : I) := DotWilkenHeight.rem ν k (g i.val)
  have eq (i : I) : F i+V i=g i.val := slot_split ((le_max_right _ _).trans
    (jlo.le.trans (gB i.val i.property).1.le))
  have Vk (i : I) : V i<k := rem_lt kp
  have FD (i : I) : k∣F i := pin_dvd S.dvd
  have wF (i : I) : w≤F i := by
    have z : g i.val<ν+k*(a/α) := (gB i.val i.property).2.trans_eq aCut
    by_contra! under
    have Gd : k∣w := dvd_add S.dvd (dvd_mul_right _ _)
    obtain ⟨n,Fn⟩ := FD i
    have lt : k*n<w := Fn ▸ under
    have ww : F i+k≤w := Fn.symm ▸ RelativeRowTwoReach.next_multiple_le Gd lt
    exact (gB i.val i.property).1.not_ge
      (((eq i).symm.trans_lt ((add_lt_add_iff_left _).2 (Vk i))).le.trans ww)
  have FF (i : I) : F i<l a := (le_self_add.trans_eq (eq i)).trans_lt (gB i.val i.property).2
  let σ : J := (fun i j=>decide (F i=F j),fun i=>decide (V i=0))
  have Gm (i j : I) (lt : i.val<j.val) : g i.val<g j.val :=
    G.1.2.1.1 (Finset.mem_union_right _ i.property) (Finset.mem_union_right _ j.property) lt
  have Grel (i j : I) := G.1.2.2 i.val (Finset.mem_union_right _ i.property)
      j.val (Finset.mem_union_right _ j.property)
  have floorGeo (i : I) : F (floor i)=F i ∧ V (floor i)+i.val%ρ=V i ∧ ρ∣V (floor i) := by
    have c := cover_pin_rem C.p G (Finset.mem_union_right _ i.property)
    have e : g (floor i).val=fOp ρ 0 (g i.val) := by
      simpa [floor,fOp_zero,rhoPin] using c.1.symm
    have fio : fOp ρ 0 (V i)<k := relative_fOp_below_grid C.p C.rk C.p (Vk i)
    have e' : g (floor i).val=F i+fOp ρ 0 (V i) := by
      rw [e]
      conv_lhs => rw [←eq i]
      exact relative_fOp_shift_grid C.p (C.rk.trans (FD i)) _ _
    have E : pin ν k (F i+fOp ρ 0 (V i))=F i ∧
        DotWilkenHeight.rem ν k (F i+fOp ρ 0 (V i))=fOp ρ 0 (V i) := by
      have q : F i=ν+k*slot ν k (g i.val) := rfl
      rw [q]
      have z := cell_coords (v:=ν) (q:=slot ν k (g i.val)) fio
      exact ⟨congrArg (fun j=>ν+k*j) z.1,z.2⟩
    have f1 : F (floor i)=F i := by simpa only [F,e'] using E.1
    have f2 : V (floor i)=fOp ρ 0 (V i) := by simpa only [V,e'] using E.2
    have md : V i%ρ=i.val%ρ := by
      have m := grid_rem_shift C.p (C.rk.trans (FD i)) (y:=V i)
      change (F i+V i)%ρ=V i%ρ at m
      rw [eq i] at m
      exact m.symm.trans c.2
    refine ⟨f1,?_,?_⟩
    · rw [f2,←md,fOp_zero]; exact Ordinal.div_add_mod _ _
    · rw [f2,fOp_zero]; exact dvd_mul_right _ _
  have Vin : good σ V := by
    refine ⟨Vk,?_,?_,?_,?_⟩
    · intro i; simp [σ]
    · intro i j same ij
      have eqF : F i=F j := of_decide_eq_true same
      apply (add_lt_add_iff_left (F i)).1
      rw [eq i,eqF,eq j]
      exact Gm i j ij
    · intro i j same nz
      have eqF : F i=F j := of_decide_eq_true same
      have vi : 0<V i := pos_iff_ne_zero.2 (by simpa [σ] using nz)
      have K {s : O→O→Prop} (sl : ∀ {x y},s x y → x≤y)
          (Q : ∀ x y,0<x → x≤y → y≤k → (s (F i+x) (F i+y) ↔ s x y))
          (R : s (g i.val) (g j.val)) : s (V i) (V j) := by
        have le := sl R
        rw [←eq i,←eq j,←eqF] at le R
        exact (Q _ _ vi ((add_le_add_iff_left _).1 le) (Vk j).le).1 R
      exact ⟨fun r=>K (fun h=>rel1_le h) (fun x y xp xy yh=>(C.T.shift (F i) (FD i) x y xp xy yh).1)
        ((Grel i j).1 r),
        fun r=>K (fun h=>rel2_le h) (fun x y xp xy yh=>(C.T.shift (F i) (FD i) x y xp xy yh).2)
        ((Grel i j).2 r)⟩
    · intro i; exact ⟨(floorGeo i).2.1.symm,(floorGeo i).2.2⟩
  obtain ⟨Z,Zin,Zle,Zmem⟩ := choose σ V Vin
  let f (y : O) : O := if ym : y∈Y then F ⟨y,ym⟩+Z ⟨y,ym⟩ else y
  have fy (i : I) : f i.val=F i+Z i := dif_pos i.property
  have fx (x : O) (xm : x∈X) : f x=x :=
    dif_neg (fun ym=>(lt_irrefl x) (xy x xm x ym))
  have lower (i : I) : f i.val≤g i.val := (fy i).trans_le
    (((add_le_add_iff_left _).2 (Zle i)).trans_eq (eq i))
  have z0 (i : I) (h : V i=0) : f i.val=g i.val := by
    have Z0 : Z i=0 := (Zin.2.1 i).2 (by simp [σ,h])
    rw [fy i,Z0,←eq i,h]
  have sep (x : O) (xm : x∈X) (i : I) : x<f i.val := by
    rw [fy i]
    exact ((Finset.le_sup (f:=id) xm).trans (le_max_right _ _)).trans
      (le_max_left _ _) |>.trans_lt (jlo.trans_le ((wF i).trans le_self_add))
  have cells {i j : I} (ij : i.val<j.val) : F i=F j ∨ F i+k≤F j := by
    have lp : F i≤F j := by
      by_contra! bad
      obtain ⟨q,Q⟩ := FD j
      have strict : k*q<F i := Q ▸ bad
      have up : F j+k≤F i := Q.symm ▸ RelativeRowTwoReach.next_multiple_le (FD i) strict
      exact (Gm i j ij).not_ge ((eq j).symm.trans_lt
        ((add_lt_add_iff_left _).2 (Vk j)) |>.le.trans
          (up.trans (le_self_add.trans_eq (eq i))))
    rcases lp.lt_or_eq with lt|e
    · obtain ⟨q,eq⟩ := FD i
      exact .inr (eq.symm ▸ RelativeRowTwoReach.next_multiple_le (FD j) (eq ▸ lt))
    · exact .inl e
  have idxMol {i j : I} (ij : i.val<j.val) : f i.val<f j.val := by
    rcases cells ij with e|e
    · rw [fy i,fy j,e]
      exact (add_lt_add_iff_left _).2 (Zin.2.2.1 i j (by simp [σ,e]) ij)
    · rw [fy i,fy j]
      exact ((add_lt_add_iff_left _).2 (Zin.1 i)).trans_le (e.trans le_self_add)
  have mono : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x xm y ym lt
    rcases Finset.mem_union.1 xm with xm|xm <;> rcases Finset.mem_union.1 ym with ym|ym
    · rwa [fx _ xm,fx _ ym]
    · rw [fx _ xm]; exact sep x xm ⟨y,ym⟩
    · exact (lt.not_gt (xy y ym x xm)).elim
    · exact idxMol (i:=⟨x,xm⟩) (j:=⟨y,ym⟩) lt
  have Cxy : IsRhoClosed ρ (↑(X∪Y):Set O) := by rw [Finset.coe_union]; exact lemma_2_2_4_union CX CY
  have geometry : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    apply lemma_2_4_3_imp_1 C.p Cxy mono
    apply lemma_2_4_2_imp_3 C.p Cxy
    intro z t zd tl zm
    rcases Finset.mem_union.1 zm with zm|zm
    · have p := (lemma_2_2_3 C.p).1 CX _ _ zd tl zm
      rw [fx _ zm,fx _ p]
      exact ⟨rfl,zd⟩
    · let i : I := ⟨z+t,zm⟩
      have eqz : (floor i).val=z := by
        change fOp ρ 0 (z+t)=z
        obtain ⟨q,zq⟩ := zd
        rw [fOp_zero,zq,(div_rem_unique tl (rfl : ρ*q+t=ρ*q+t)).1.symm]
      have modz : i.val%ρ=t := by
        change (z+t)%ρ=t
        obtain ⟨q,zq⟩ := zd
        rw [zq]; exact (div_rem_unique tl (rfl : ρ*q+t=ρ*q+t)).2.symm
      have L := Zin.2.2.2.2 i
      have fz : f z=F (floor i)+Z (floor i) := eqz ▸ fy (floor i)
      change f i.val=f z+t ∧ ρ∣f z
      rw [fy i,fz,(floorGeo i).1,L.1,modz,add_assoc]
      exact ⟨rfl,dvd_add (C.rk.trans (FD i)) L.2⟩
  have rowY (i j : I) (ij : i.val<j.val) :
      (rel1 ρ i.val j.val → rel1 ρ (f i.val) (f j.val)) ∧
      (rel2 ρ i.val j.val → rel2 ρ (f i.val) (f j.val)) := by
    rcases eq_zero_or_pos (V i) with i0|i0
    · have D : k∣g i.val := by rw [←eq i,i0,add_zero]; exact FD i
      refine ⟨fun r=>?_,fun r=>?_⟩
      · rw [z0 i i0]
        exact relative_first_between (((z0 i i0).symm.trans_le (idxMol ij).le)) (lower j) ((Grel i j).1 r)
      · have e := (Grel i j).2 r
        have d := dvd2_of_noAcross kp C.T D e
        have j0 : V j=0 := (DotWilkenHeight.rem_eq_zero_iff kp S.dvd
          ((le_max_right _ _).trans (jlo.le.trans (gB j.val j.property).1.le))).2 d
        rwa [z0 i i0,z0 j j0]
    · rcases cells ij with same|later
      · have ns : σ.2 i=false := by simp [σ,i0.ne']
        have rows := Zin.2.2.2.1 i j (by simp [σ,same]) ns
        have xy := Zin.2.2.1 i j (by simp [σ,same]) ij
        have zi : 0<Z i := pos_iff_ne_zero.2 (fun h=>
          Bool.false_ne_true (ns ▸ (Zin.2.1 i).1 h))
        rw [fy i,fy j,same]
        have shift := C.T.shift (F j) (FD j) _ _ zi xy.le (Zin.1 j).le
        exact ⟨fun r=>shift.1.2 (rows.1 r),fun r=>shift.2.2 (rows.2 r)⟩
      · have nd : ¬k∣g i.val := by
          rw [←eq i]
          exact no_dvd_in_cell kp (FD i) (lt_add_of_pos_right _ i0) ((add_lt_add_iff_left _).2 (Vk i))
        have iF : g i.val≤F j := ((eq i).symm.trans_lt ((add_lt_add_iff_left _).2 (Vk i))).le.trans later
        have jF : F j≤g j.val := le_self_add.trans_eq (eq j)
        exact ⟨fun r=>(nd (C.dvd1 (FD j) (relative_first_between iF jF ((Grel i j).1 r)))).elim,
          fun r=>(nd (C.dvd1 (FD j) (relative_first_between iF jF (rel2_le_rel1 ((Grel i j).2 r))))).elim⟩
  have rows : ∀ x∈(↑(X∪Y):Set O),∀ y∈(↑(X∪Y):Set O),
      (rel1 ρ x y → rel1 ρ (f x) (f y)) ∧ (rel2 ρ x y → rel2 ρ (f x) (f y)) := by
    intro x xm y ym
    rcases Finset.mem_union.1 xm with xm|xm <;> rcases Finset.mem_union.1 ym with ym|ym
    · rw [fx _ xm,fx _ ym]; exact ⟨id,id⟩
    · let i : I := ⟨y,ym⟩
      rw [fx _ xm]
      have r := G.1.2.2 x (Finset.mem_union_left _ xm) y (Finset.mem_union_right _ ym)
      rw [G.2 x xm] at r
      refine ⟨fun rr=>relative_first_between (sep _ xm i).le (lower i) (r.1 rr),fun rr=>?_⟩
      have B := (Finset.le_sup (f:=id) xm).trans (le_max_right u _)
      have xF : x≤F i := (B.trans (le_max_left _ _)).trans (jlo.le.trans (wF i))
      rcases eq_zero_or_pos (V i) with z|z
      · change rel2 ρ x (f i.val)
        rw [z0 i z]; exact r.2 rr
      · have p1 := (lt_add_of_pos_right (F i) z).trans_eq (eq i)
        have p2 := (eq i).symm.trans_lt ((add_lt_add_iff_left _).2 (Vk i))
        exact (C.T.noAcross _ (FD i) _ xF _ p1 p2 (r.2 rr)).elim
    · exact ⟨fun r=>((xy y ym x xm).not_ge (rel1_le r)).elim,
        fun r=>((xy y ym x xm).not_ge (rel2_le r)).elim⟩
    · have P : ∀ {s : O→O→Prop}, (∀ {a b},s a b→a≤b) →
          (∀ a,s a a) → (x<y→s x y→s (f x) (f y)) → s x y→s (f x) (f y) := by
        intro s le refl strict r
        rcases (le r).lt_or_eq with lt|eq
        · exact strict lt r
        · rw [eq]; exact refl _
      exact ⟨P (fun r=>rel1_le r) (rel1_refl _) (fun lt=>(rowY ⟨x,xm⟩ ⟨y,ym⟩ lt).1),
        P (fun r=>rel2_le r) (rel2_refl _) (fun lt=>(rowY ⟨x,xm⟩ ⟨y,ym⟩ lt).2)⟩
  let A := Y.image (pin ν k ∘ g)
  refine ⟨A,Finset.card_image_le,?_,f,⟨⟨Cxy,geometry,rows⟩,fx⟩,?_⟩
  · intro x xm
    obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 xm
    let i : I := ⟨y,ym⟩
    exact ⟨(le_max_left u _).trans (le_max_left _ _) |>.trans_lt (jlo.trans_le (wF i)),
      le_self_add,FF i,FD i⟩
  · intro y ym
    let i : I := ⟨y,ym⟩
    exact mem_rectangle.2 ⟨F i,Finset.mem_image_of_mem _ ym,Z i,Zmem i,(fy i).symm⟩

end LogicUnity.CrossRepo.DotRelativeUniformNormalize

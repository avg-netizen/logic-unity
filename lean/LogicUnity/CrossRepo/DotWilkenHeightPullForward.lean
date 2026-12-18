import LogicUnity.CrossRepo.DotWilkenHeightNativeGeometry
namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one Pull rel1 rel2 grid_mono)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le)
open RnCarlsonRecurrence (smallInterval_recurrence)
open RnCarlson2016BasicLemmasDeferred (CoversFixed)
open RnCarlson2016Part1Sec2 (IsRhoClosed lemma_2_2_3_f0 fOp_zero)

theorem native_source_dvd_of_reach_lift {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x b : O} (aa : α<A) (ep : (ω:O)^α=α) (vd : kappaVal rows α∣v)
    (vx : v≤x) (xb : x<liftChart rows α v b) (r : rows 1 x (liftChart rows α v b)) :
    kappaVal rows α∣x := by
  let k := kappaVal rows α
  let q := slot v k x
  let t := rem v k x
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have ga := Ordinal.mod_lt b ap.ne'
  have xd : v+k*q+t=x := slot_split vx
  have opl : q ≤ b/α := by
    by_contra! nq
    have z := cell_order (v:=v) (s:=t) kp (kappaVal_strictMono hR ga aa) nq
    exact xb.not_gt (z.trans_eq xd)
  rcases opl.lt_or_eq with l|e
  · have hxb : x<v+k*(q+1) := by
      rw [←xd,mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).mpr (rem_lt kp)
    have mb : v+k*(q+1)≤liftChart rows α v b :=
      ((grid_mono kp v).monotone (Order.add_one_le_of_lt l)).trans le_self_add
    exact dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
      ((laws hR).between r hxb.le mb)
  · rw [e] at xd
    have d : k∣v+k*(b/α) := dvd_add vd (dvd_mul_right _ _)
    by_contra no
    obtain ⟨i,h⟩ := d
    have pt : 0<t := pos_iff_ne_zero.mpr fun hz => no
      (by rw [←xd,hz,add_zero,h]; exact dvd_mul_right _ _)
    have lt : t<kappaVal rows (b%α) := (add_lt_add_iff_left _).mp (xd.trans_lt xb)
    change rows 1 x (v+k*(b/α)+kappaVal rows (b%α)) at r
    rw [←xd,h] at r
    exact (kappaVal_spec hR (ga.trans aa)).1 _ lt
      ((smallInterval_recurrence hR a1 aa ai i _ _ pt lt.le
        (kappaVal_strictMono hR ga aa).le).1.mp r)

theorem lower_rhoPin {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) :
    rhoPin α (lowerChart rows α v x)=lowerChart rows α v (pin v (kappaVal rows α) x) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have lt := (lt_kappaVal_iff_kIndex_lt hR aa).1 (rem_lt (v:=v) (x:=x) kp)
  rw [lower_split hR kp,lower_pin hR kp,(rhoPin_coords lt).1]

theorem expand_root {rows : Rows} (hR : presents (·≤2) false rows)
    {α v z : O} (aa : α<A) (ep : (ω:O)^α=α) (vd : kappaVal rows α∣v)
    (vz : v≤z) (zd : kappaVal rows α∣z) (g : O→O) :
    liftChart rows α v (lowerChart rows α v z)=z ∧
      expandCover rows α v g z=liftChart rows α v (g (lowerChart rows α v z)) := by
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have rz := (rem_eq_zero_iff kp vd vz).mpr zd
  have p := slot_split (k:=kappaVal rows α) vz
  rw [rz,add_zero] at p
  refine ⟨?_,?_⟩
  · have H := chart_anchors (v:=v) (x:=z) hR aa ep
    rwa [p] at H
  · rw [expandCover,p,rz,add_zero]

theorem relative_pull_expands {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    {side nativeSide : O→O→Prop} (P : Pull α (rel1 α) (rel2 α) a b side)
    (transfer : ∀ y z t u, liftChart rows α (nuVal rows α ξ) a≤y →
      y<liftChart rows α (nuVal rows α ξ) b → 0<t → t<a →
      (kappaVal rows α∣y → liftChart rows α (nuVal rows α ξ) z=y ∧
        liftChart rows α (nuVal rows α ξ) t=u) →
      side z t → nativeSide y u)
    (X Y : Finset O)
    (xa : ∀ x∈X,x<liftChart rows α (nuVal rows α ξ) a)
    (yb : ∀ y∈Y,liftChart rows α (nuVal rows α ξ) a≤y ∧ y<liftChart rows α (nuVal rows α ξ) b) :
    ∃ f : O→O, CoversFixed rows X Y f ∧
      (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<liftChart rows α (nuVal rows α ξ) a) ∧ ∀ y∈Y,nativeSide y (f y) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let low := lowerChart rows α v
  let pin' := pin v k
  have m := chart_strictMono (v:=v) hR aa ep
  have vz : lift 0=v := chart_zero rows hR
  have va : v<lift a := vz ▸ m pa
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  let Z0 := insert v ((X.filter (v≤·))∪Y)
  let Z := Z0 ∪ Z0.image pin'
  have Z0bound (z : O) (hz : z∈Z0) : v≤z ∧ z<lift b := by
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨le_rfl,va.trans (m ab)⟩
    rcases Finset.mem_union.mp hz with hx|hy
    · exact ⟨(Finset.mem_filter.mp hx).2,(xa z (Finset.mem_filter.mp hx).1).trans (m ab)⟩
    · exact ⟨va.le.trans (yb z hy).1,(yb z hy).2⟩
  have Zbound (z : O) (hz : z∈Z) : v≤z ∧ z<lift b := by
    rcases Finset.mem_union.mp hz with hz|hp
    · exact Z0bound z hz
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨le_self_add,(pin_le (Z0bound x hx).1).trans_lt (Z0bound x hx).2⟩
  have Zpin (z : O) (hz : z∈Z) : pin' z∈Z := by
    rcases Finset.mem_union.mp hz with hz|hp
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      have p : pin' (pin' x)=pin' x := by
        change v+k*slot v k (pin v k x)=v+k*slot v k x
        rw [(pin_coords kp).1]
      rw [p]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  let T := Z.image low
  let U := T.filter (· < a)
  let V := T.filter (a ≤ ·)
  have uv : U∪V=T := by
    ext z
    simp only [U,V,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (lt_or_ge z a).imp (And.intro h) (And.intro h)⟩
  have src (z : O) (hz : z∈T) : z<b := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact (lower_lift_cut hR aa ep (Zbound w hw).1).2 (Zbound w hw).2
  have cl : IsRhoClosed α (↑(U∪V):Set O) := by
    rw [uv]
    apply (lemma_2_2_3_f0 ap).2
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    rw [fOp_zero]
    change rhoPin α (low w)∈T
    rw [show rhoPin α (low w)=low (pin' w) from lower_rhoPin hR aa ep]
    exact Finset.mem_image_of_mem _ (Zpin w hw)
  obtain ⟨g,G,gt,gb,gs⟩ := P U V (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=>⟨(Finset.mem_filter.mp hz).2,src z (Finset.mem_filter.mp hz).1⟩) cl
  have Zbase : v∈Z := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have vlo : low v=0 := vz ▸ chart_inverse hR aa ep
  have g0 := G.2 0 (Finset.mem_filter.mpr ⟨vlo ▸ Finset.mem_image_of_mem low Zbase,pa⟩)
  have G' : RnCarlson2016Part1Sec2.IsRhoCovering α (rel1 α) (rel2 α) (↑T : Set O) g :=
    uv ▸ G.1
  have E := expand_geometry (L:=b) hR aa ep (fun z hz=>(Zbound z hz).1) Zpin G'
  let f := expandCover rows α v g
  have cut (z : O) (hz : z∈Z) : f z<lift a := by
    apply (lower_lift_cut hR aa ep (expand_ge_base rows α v g z)).1
    change low (f z)<a
    rw [show low (f z)=g (low z) from expand_code hR aa ep E hz]
    rcases lt_or_ge (low z) a with l|l
    · rw [G.2 _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,l⟩)]
      exact l
    · exact gb _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,l⟩)
  have under (z : O) (hz : z∈Z) : g (low z)<b := by
    rw [←expand_code hR aa ep E hz]
    exact (lower_lift_cut hR aa ep (expand_ge_base rows α v g z)).2 ((cut z hz).trans (m ab))
  have fc := expand_relative_cover hR aa ep ξμ Zbase
    (fun z hz=>⟨(Zbound z hz).1,(Zbound z hz).2.le.trans bJ.2⟩) Zpin
    (fun z hz=>src _ (Finset.mem_image_of_mem _ hz)) H g0 G'
    under
    (fun z hz=>⟨expand_ge_base rows α v g z,((cut z hz).trans (m ab)).le.trans bJ.2⟩)
  have ZX (x : O) (hx : x∈X) (vx : v≤x) : x∈Z := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,vx⟩)))
  have ZY (y : O) (hy : y∈Y) : y∈Z := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
  have fij (x : O) (hx : x∈X) (vx : v≤x) : f x=x := by
    apply expand_fixed hR aa ep vx
    apply G.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Zpin _ (ZX x hx vx)),
      (lower_lift_cut hR aa ep le_self_add).2 ((pin_le vx).trans_lt (xa x hx))⟩
  have sep (x : O) (hx : x∈X) (y : O) (hy : y∈Y) : x<f y := by
    rcases lt_or_ge x v with hv|hv
    · exact hv.trans_le (expand_ge_base ..)
    have xU : low x∈U := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (ZX x hx hv),
      (lower_lift_cut hR aa ep hv).2 (xa x hx)⟩
    have yV : low y∈V := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (ZY y hy),
      (chart_adjunction hR aa ep (va.le.trans (yb y hy).1)).1 (yb y hy).1⟩
    have ggt := gt _ xU _ yV
    rw [←expand_code hR aa ep E (ZY y hy)] at ggt
    exact ((lower_lift_cut hR aa ep hv).1 ggt).trans_le
      (chart_lower_bound hR aa ep (expand_ge_base ..))
  let F := fun z => if z∈X then z else f z
  have Fx (x : O) (hx : x∈X) : F x=x := if_pos hx
  have Fy (y : O) (hy : y∈Y) : F y=f y := if_neg
    (fun hx => (xa y hx).not_ge (yb y hy).1)
  have Fz (z : O) (hz : z∈X∪Y) (vz : v≤z) : F z=f z := by
    by_cases zx : z∈X
    · exact (Fx z zx).trans (fij z zx vz).symm
    · exact if_neg zx
  have Zz (z : O) (hz : z∈X∪Y) (vz : v≤z) : z∈Z :=
    (Finset.mem_union.mp hz).elim (fun hx=>ZX z hx vz) (ZY z)
  have early (w : O) (hw : w∈X∪Y) (e : w<v) : w∈X :=
    (Finset.mem_union.mp hw).resolve_right (fun hy=>e.not_ge (va.le.trans (yb w hy).1))
  refine ⟨F,⟨⟨?_,?_,?_⟩,Fx⟩,fun x hx y hy=>(sep x hx y hy).trans_eq (Fy y hy).symm,
    (fun y hy=>(Fy y hy).trans_lt (cut y (ZY y hy))),?_⟩
  · intro x hx y hy xy
    rcases lt_or_ge x v with v1|v1
    · rw [Fx x (early x hx v1)]
      rcases Finset.mem_union.mp hy with hy|hy
      · rwa [Fx y hy]
      · exact (v1.trans_le (expand_ge_base rows α v g y)).trans_eq (Fy y hy).symm
    · have v2 := v1.trans xy.le
      rw [Fz x hx v1,Fz y hy v2]
      exact fc.1 x (Zz x hx v1) y (Zz y hy v2) xy
  · intro x hx y hy r
    have xy := rows_le hR (by decide) r
    rcases lt_or_ge x v with v1|v1
    · rw [Fx x (early x hx v1)]
      rcases Finset.mem_union.mp hy with hy|hy
      · rwa [Fx y hy]
      · rw [Fy y hy]
        exact (laws hR).between r (v1.le.trans (expand_ge_base ..)) ((cut y (ZY y hy)).le.trans (yb y hy).1)
    · have v2 := v1.trans xy
      rw [Fz x hx v1,Fz y hy v2]
      exact fc.2.1 x (Zz x hx v1) y (Zz y hy v2) r
  · intro x hx y hy r
    have xy := rows_le hR (by decide) r
    rcases lt_or_ge x v with v1|v1
    · rw [Fx x (early x hx v1)]
      rcases Finset.mem_union.mp hy with hy|hy
      · rwa [Fx y hy]
      · exact False.elim (native_no_external_second hR aa ep ξμ v1
          ⟨va.le.trans (yb y hy).1,(yb y hy).2.le.trans bJ.2⟩ r)
    · have v2 := v1.trans xy
      rw [Fz x hx v1,Fz y hy v2]
      exact fc.2.2 x (Zz x hx v1) y (Zz y hy v2) r
  · intro y hy
    have vy := va.le.trans (yb y hy).1
    have yV : low y∈V := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (ZY y hy),
      (chart_adjunction hR aa ep vy).1 (yb y hy).1⟩
    rw [Fy y hy]
    have inU : 0∈U := Finset.mem_filter.mpr ⟨vlo ▸ Finset.mem_image_of_mem low Zbase,pa⟩
    apply transfer y (low y) (g (low y)) (f y) (yb y hy).1 (yb y hy).2 (gt 0 inU _ yV) (gb _ yV)
    · intro d
      have e := expand_root hR aa ep vd vy d g
      exact ⟨e.1,e.2.symm⟩
    · exact gs _ yV

#print axioms native_source_dvd_of_reach_lift
#print axioms relative_pull_expands
end LogicUnity.CrossRepo.DotWilkenHeight

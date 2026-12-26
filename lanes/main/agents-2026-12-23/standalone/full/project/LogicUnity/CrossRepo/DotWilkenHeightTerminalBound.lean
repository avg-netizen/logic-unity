-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightTerminalBound; 433 of 459 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightOrderReductionBar
import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws
import LogicUnity.CrossRepo.RnAnswerCoreReduction

/-! # DotWilkenHeightTerminalBound

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_pull_expands_at_cut`, `terminal_chart_bounds_relative_component`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_spec rel1_le Pull rel1_refl rel2_le_rel1 proper_rel1_dvd admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering lemma_2_2_3_f0 fOp_zero)

open RnCarlson2016BasicLemmasDeferred (CoversFixed)

open Alexander313.Carlson (coreBound)

theorem expand_relative_cover_target_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ L : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    {Z : Finset O} (Zbase : nuVal rows α ξ∈Z)
    (ZJ : ∀ z∈Z,nuVal rows α ξ≤z)
    (Zpin : ∀ z∈Z,pin (nuVal rows α ξ) (kappaVal rows α) z∈Z)
    (Zbelow : ∀ z∈Z,lowerChart rows α (nuVal rows α ξ) z<L)
    (H : BelowAgreement rows α (nuVal rows α ξ) L)
    {g : O→O} (g0 : g 0=0)
    (G : IsRhoCovering α (rel1 α) (rel2 α)
      (↑(Z.image (lowerChart rows α (nuVal rows α ξ))) : Set O) g)
    (under : ∀ z∈Z,g (lowerChart rows α (nuVal rows α ξ) z)<L)
    (targetJ : ∀ z∈Z,expandCover rows α (nuVal rows α ξ) g z∈blockJBar rows α ξ) :
    IsCovering rows Z (expandCover rows α (nuVal rows α ξ) g) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let low := lowerChart rows α v
  let p := pin v k
  let r := rem v k
  let f := expandCover rows α v g
  let p' : O→O := fun z=>lift (g (low (p z)))
  have E := expand_geometry (L:=L) hR aa ep (fun z hz=>(ZJ z hz)) Zpin G
  have m := chart_strictMono (v:=v) hR aa ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have pick (z : O) (hz : z∈Z) : low z∈(↑(Z.image low) : Set O) :=
    Finset.mem_image_of_mem _ hz
  have decomp (z : O) (hz : z∈Z) : p z+r z=z := slot_split (ZJ z hz)
  have p'd (z : O) (hz : z∈Z) : k∣p' z := chart_dvd hR ap vd (E.constants z hz)
  have fdef (z : O) : f z=p' z+r z := rfl
  have clip (z : O) (hz : z∈Z) :
      lift (g (low z)) = p' z + kappaVal rows (kIndex (r z)) := by
    obtain ⟨q,e⟩ := E.constants z hz
    have ra := (lt_kappaVal_iff_kIndex_lt hR aa).mp (rem_lt (v:=v) (x:=z) kp)
    change liftChart rows α v (g (low z)) =
      liftChart rows α v (g (low (p z)))+kappaVal rows (kIndex (r z))
    rw [E.clip z hz,e,lift_mul_add ra,←add_zero (α*q),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have zv : lift 0=v := chart_zero rows hR
  have lowv : low v=0 := by
    have h := chart_inverse (v:=v) (x:=0) hR aa ep
    exact zv ▸ h
  have pv : p v=v := by simp [p,pin,slot]
  have rv : r v=0 := by simp [r,rem]
  have fv : f v=v := by
    change lift (g (low (p v)))+r v=v
    rw [pv,lowv,g0,zv,rv,add_zero]
  have early (z : O) (hz : z∈Z) : lift (low z)≤z :=
    chart_lower_bound hR aa ep (ZJ _ hz)
  have row_to_rem (z : O) (hz : z∈Z) : rows 1 (lift (g (low z))) (f z) := by
    rw [clip _ hz,fdef]
    exact residual_from_root hR aa ep (p'd _ hz) (rem_lt kp)
  have fAnchor (z : O) (hz : z∈Z) (d : k∣z) :
      lift (low z)=z ∧ lift (g (low z))=f z ∧ k∣f z := by
    have rz : r z=0 := (rem_eq_zero_iff kp vd (ZJ _ hz)).mpr d
    have e := decomp _ hz
    rw [rz,add_zero] at e
    refine ⟨e ▸ chart_anchors hR aa ep,?_,?_⟩
    · rw [clip _ hz,fdef,rz,kIndex_zero hR,kappaVal_zero hR]
    · rw [fdef,rz,add_zero]; exact p'd _ hz
  have posCode (z : O) (hz : z∈Z) (zv' : v<z) (d : k∣z) :
      0<low z ∧ 0<g (low z) := by
    have rz : lift (low z)=z := (fAnchor z hz d).1
    have a := m.lt_iff_lt.mp (zv.trans_lt (zv'.trans_eq rz.symm))
    exact ⟨a,g0 ▸ G.2.1.1 (lowv ▸ pick v Zbase) (pick z hz) a⟩
  have same_cell (x y : O) (hx : x∈Z) (hy : y∈Z) (xy : x<y)
      (h : rows 1 x y) (px : 0<r x) : p x=p y := by
    let sx := slot v k x
    let sy := slot v k y
    have e : sx≤sy := by
      by_contra! gt
      have bad := cell_order (v:=v) (s:=r x) kp (rem_lt (v:=v) (x:=y) kp) gt
      change p y+r y<p x+r x at bad
      rw [decomp _ hy,decomp _ hx] at bad
      exact xy.not_gt bad
    rcases e.lt_or_eq with e|e
    · have up : p x+k≤p y := by
        change (v+k*sx)+k≤v+k*sy
        rw [add_assoc,←mul_add_one]
        exact (grid_mono kp v).monotone (Order.add_one_le_of_lt e)
      have left : x<p x+k :=
        (decomp x hx).symm.trans_lt ((add_lt_add_iff_left (p x)).mpr (rem_lt kp))
      have right : p x+k≤y := up.trans (pin_le (ZJ _ hy))
      have xr := (laws hR).between h left.le right
      have xd := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add (pin_dvd vd) (dvd_refl _)) xr
      exact (px.ne' ((rem_eq_zero_iff kp vd (ZJ _ hx)).mpr xd)).elim
    · exact congrArg (fun n=>v+k*n) e
  have inner (x y : O) (hx : x∈Z) (hy : y∈Z) (xy : x<y)
      (h : rows 1 x y) (px : 0<r x) :
      (rows 1 x y → rows 1 (f x) (f y)) ∧ (rows 2 x y → rows 2 (f x) (f y)) := by
    have eq := same_cell x y hx hy xy h px
    have rr : r x<r y := by
      apply (add_lt_add_iff_left (p y)).mp
      rw [←eq,decomp _ hx,eq,decomp _ hy]
      exact xy
    have e' : p' x=p' y := congrArg (lift ∘ g ∘ low) eq
    obtain ⟨n,nx⟩ := pin_dvd (x:=x) vd
    obtain ⟨n',nx'⟩ := p'd x hx
    have X : x=k*n+r x := by rw [←nx]; exact (decomp _ hx).symm
    have Y : y=k*n+r y := (decomp _ hy).symm.trans
      (congrArg (·+r y) (eq.symm.trans nx))
    have X' : f x=k*n'+r x := by rw [fdef,nx']
    have Y' : f y=k*n'+r y := by rw [fdef,←e',nx']
    have b := smallInterval_recurrence hR a1 aa ai n _ _ px rr.le (rem_lt kp).le
    have c := smallInterval_recurrence hR a1 aa ai n' _ _ px rr.le (rem_lt kp).le
    constructor
    · intro h
      have e : rows 1 (k*n+r x) (k*n+r y) := by rwa [←X,←Y]
      rw [X',Y']; exact c.1.mpr (b.1.mp e)
    · intro h
      have e : rows 2 (k*n+r x) (k*n+r y) := by rwa [←X,←Y]
      rw [X',Y']; exact c.2.mpr (b.2.mp e)
  have first (x y : O) (hx : x∈Z) (hy : y∈Z) (xy : x<y) (h : rows 1 x y) :
      rows 1 (f x) (f y) := by
    rcases (ZJ x hx).lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (ZJ _ hx)).mp z
        obtain ⟨xl,gl,_⟩ := fAnchor x hx xd
        obtain ⟨xp,gp⟩ := posCode x hx vx xd
        have ly : low (p y)≤low y :=
          (show low (p y)≤low (p y)+kIndex (r y) from le_self_add).trans_eq (lower_split hR kp).symm
        have xly : x≤lift (low y) :=
          (dvd_le_pin kp vd xd vx.le xy.le).trans
            (by rw [←chart_anchors hR aa ep]
                exact m.monotone ly)
        have r := (laws hR).between h xly (early _ hy)
        have rl : rows 1 (lift (low x)) (lift (low y)) := by rwa [xl]
        have q := (H.first _ _ xp (Zbelow _ hx) (Zbelow _ hy)).mpr rl
        have qm := G.2.2 (low x) (pick _ hx) (low y) (pick _ hy)
        have gf := (H.first _ _ gp (under _ hx) (under _ hy)).mp (qm.1 q)
        change rows 1 (lift (g (low x))) (lift (g (low y))) at gf
        rw [gl] at gf
        exact (laws hR).trans gf (row_to_rem y hy)
      · exact (inner x y hx hy xy h px).1 h
    · rw [←e,fv]
      exact bar_rowone hR a1 aa ai ξμ (targetJ _ hy)
  have second (x y : O) (hx : x∈Z) (hy : y∈Z) (xy : x<y) (h : rows 2 x y) :
      rows 2 (f x) (f y) := by
    rcases (ZJ x hx).lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (ZJ _ hx)).mp z
        have yd := dvd_of_rowTwo_dvd hR a1 aa ai xd h
        obtain ⟨xl,gl,_⟩ := fAnchor x hx xd
        obtain ⟨yl,hl,_⟩ := fAnchor y hy yd
        obtain ⟨xp,gp⟩ := posCode x hx vx xd
        have rl : rows 2 (lift (low x)) (lift (low y)) := by rwa [xl,yl]
        have q := (H.second _ _ xp (Zbelow _ hx) (Zbelow _ hy)).mpr rl
        have qm := G.2.2 (low x) (pick _ hx) (low y) (pick _ hy)
        have gf := (H.second _ _ gp (under _ hx) (under _ hy)).mp (qm.2 q)
        change rows 2 (lift (g (low x))) (lift (g (low y))) at gf
        rwa [gl,hl] at gf
      · exact (inner x y hx hy xy (rows2_rows1 hR h) px).2 h
    · have hh : rows 2 v y := by change v=x at e; rwa [e]
      have d := dvd_of_rowTwo_dvd hR a1 aa ai vd hh
      rw [←e,fv]
      exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).mpr
        ⟨targetJ _ hy,(fAnchor y hy d).2.2⟩
  refine ⟨E.monotone,?_,?_⟩
  · intro x hx y hy h
    rcases (rows_le hR (by decide) h).lt_or_eq with lt|rfl
    · exact first _ _ hx hy lt h
    · exact rows_refl hR (by decide) (by decide) _
  · intro x hx y hy h
    rcases (rows_le hR (by decide) h).lt_or_eq with lt|rfl
    · exact second _ _ hx hy lt h
    · exact rows_refl hR (by decide) (by decide) _

theorem relative_pull_expands_at_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b)
    (below : ∀ z,nuVal rows α ξ≤z → z<liftChart rows α (nuVal rows α ξ) a →
      z∈blockJBar rows α ξ)
    (outside : ∀ x y, x<nuVal rows α ξ → liftChart rows α (nuVal rows α ξ) a≤y →
      y<liftChart rows α (nuVal rows α ξ) b → ¬ rows 2 x y)
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    {side nativeSide : O→O→Prop} (P : Pull α (rel1 α) (rel2 α) a b side)
    (transfer : ∀ y z t u, liftChart rows α (nuVal rows α ξ) a≤y →
      y<liftChart rows α (nuVal rows α ξ) b → 0<t → t<a →
      (kappaVal rows α∣y → liftChart rows α (nuVal rows α ξ) z=y ∧
        liftChart rows α (nuVal rows α ξ) t=u ∧ kappaVal rows α∣u) →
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
  have fc := expand_relative_cover_target_bar hR aa ep ξμ Zbase
    (fun z hz=>(Zbound z hz).1) Zpin
    (fun z hz=>src _ (Finset.mem_image_of_mem _ hz)) H g0 G'
    under
    (fun z hz=>below (f z) (expand_ge_base rows α v g z) (cut z hz))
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
      · exact False.elim (outside x y v1 (yb y hy).1 (yb y hy).2 r)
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
      have pinEq := slot_split (k:=k) vy
      rw [(rem_eq_zero_iff kp vd vy).2 d,add_zero] at pinEq
      have gd := E.constants _ (ZY y hy)
      change α∣g (low (pin v k y)) at gd
      rw [pinEq] at gd
      refine ⟨e.1,e.2.symm,?_⟩
      change k ∣ expandCover rows α v g y
      rw [e.2]
      exact chart_dvd hR ap vd gd
    · exact gs _ yV

theorem terminal_chart_no_row_one_exit {rows : Rows} (hR : presents (·≤2) false rows)
    {α a : O} (aa : α<A) (ep : (ω:O)^α=α) (pa : 0<a)
    (ha : a≤lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α)) :
    ¬ rel1 α a (lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α)+1) := by
  classical
  let ξ := muVal rows α
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  let L := lhVal α
  let c := lowerChart rows α v L
  have mm : ξ≤muVal rows α := le_rfl
  have m := chart_strictMono (v:=v) hR aa ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have V := (nuVal_mem_nuSet hR a1 aa ai mm).1
  have vL : v≤L := V.2
  have vl (z : O) : v≤l z := chart_base_le rows α v z
  have aL : l a≤L := (chart_adjunction hR aa ep vL).2 ha
  have zbc : L<l (c+1) := (lower_lift_cut hR aa ep vL).1 (lt_add_one c)
  have cp : l (c+1)≤L+k := by
    let q := slot v k L
    let χ := rem v k L
    have r := (lt_kappaVal_iff_kIndex_lt hR aa).1 (rem_lt (v:=v) (x:=L) kp)
    have B : c+1≤α*(q+1) := by
      change (α*q+kIndex χ)+1≤α*(q+1)
      rw [add_assoc,mul_add_one]
      exact (add_le_add_iff_left _).2 (Order.add_one_le_of_lt r)
    have el : l (α*(q+1)) = v+k*(q+1) := by
      change liftChart rows α v (α*(q+1))=_
      rw [←add_zero (α*(q+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
    exact (m.monotone B).trans (el.trans_le (by
      rw [mul_add_one,←add_assoc]
      have pinLe : v+k*q ≤ L := pin_le (k:=k) vL
      gcongr))
  have kC : L+k<coreBound := by
    have hOne : (1:O)<A := a1.trans aa
    have z := RnAnswerCoreReduction.answer_add_lt (RnAnswerCoreReduction.answer_add_lt aa hOne) aa
    have e := kappaVal_lt_coreBound (rows:=rows) hR z
    rw [lhVal_add_one_add_kappaVal hR aa aa] at e
    have h : L+k ≤ lhVal α+1+k := by
      change lhVal α+k ≤ lhVal α+1+k
      gcongr
      exact le_self_add
    exact h.trans_lt e
  have cbC := cp.trans_lt kC
  have terminal {z : O} (hz : v≤z) (zz : z≤L) : z∈blockJBar rows α ξ := by
    unfold blockJBar
    rw [if_neg (not_lt_of_ge mm)]
    exact ⟨hz,zz⟩
  have hB : BelowAgreement rows α v (c+1) := by
    have portion (z : O) (hz : z<c+1) : l z≤L :=
      (chart_adjunction hR aa ep vL).2 (Order.le_of_lt_succ hz)
    exact ⟨fun x y x0 _ yl=>(chart_order_reduction_bar hR aa ep mm x0
      (terminal (vl _) (portion y yl)) ((portion y yl).trans_lt (lhVal_lt_coreBound aa))).1,
      fun x y x0 _ yl=>(chart_order_reduction_bar hR aa ep mm x0
      (terminal (vl _) (portion y yl)) ((portion y yl).trans_lt (lhVal_lt_coreBound aa))).2⟩
  have hOut (x y : O) (xlt : x<v) (yl : l a≤y) (yh : y<l (c+1)) : ¬ rows 2 x y := by
    rcases le_or_gt y L with le|gt
    · exact native_no_external_second_bar hR aa ep mm xlt (terminal ((vl a).trans yl) le)
    · have lim := nuVal_le_lh2_le_lhVal hR a1 aa ai mm
      exact noRow2Across_lh2_global hR a1 aa ai mm x (xlt.le.trans lim.1) y (lim.2.1.trans_lt gt)
  have ab := ha.trans_lt (lt_add_one c)
  intro r
  have P : nativePull rows (l a) (l (c+1)) (fun _ _=>True) :=
    relative_pull_expands_at_cut hR aa ep mm pa ab
      (fun z hz lt=>terminal hz (lt.le.trans aL)) hOut hB (rel1_spec.1 r).2
      (fun _ _ _ _ _ _ _ _ _ _=>trivial)
  have native := ((RnCoreConverse313.clauses hR cbC _).1).2
    ⟨(m ab).le,(DotWilkenHeightPure.pull_one_first (m ab).le).1 (nativePull_iff.1 P)⟩
  have W := (kappaVal_spec hR aa).2.1
  have rκ := (laws hR).between W.1 (V.1.trans (vl a)) aL
  exact zbc.not_ge (W.2 ((laws hR).trans rκ native))

theorem terminal_chart_bounds_relative_component {rows : Rows}
    (hR : presents (·≤2) false rows) {α a b : O} (aa : α<A)
    (ep : (ω:O)^α=α) (pa : 0<a)
    (ha : a≤lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α))
    (r : rel1 α a b) :
    b≤lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α) := by
  by_contra! big
  exact terminal_chart_no_row_one_exit hR aa ep pa ha
    (relative_first_between (ha.trans (le_self_add (b:=1))) (Order.add_one_le_of_lt big) r)

end LogicUnity.CrossRepo.DotWilkenHeight

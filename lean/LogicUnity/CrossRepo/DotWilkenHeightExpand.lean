import LogicUnity.CrossRepo.DotWilkenHeightExpandGeometry

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_refl admissible_epsilon native_kappa_gt_one on_grid grid_mono)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnSerialCalibration (rows_le rows_refl rows2_rows1)
open RnCarlsonRecurrence (smallInterval_recurrence)
open RnCarlson2016Part1Sec2 (IsRhoCovering)

theorem expand_relative_cover {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ L : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    {Z : Finset O} (Zbase : nuVal rows α ξ∈Z)
    (ZJ : ∀ z∈Z,z∈blockJ rows α ξ)
    (Zpin : ∀ z∈Z,pin (nuVal rows α ξ) (kappaVal rows α) z∈Z)
    (Zbelow : ∀ z∈Z,lowerChart rows α (nuVal rows α ξ) z<L)
    (H : BelowAgreement rows α (nuVal rows α ξ) L)
    {g : O→O} (g0 : g 0=0)
    (G : IsRhoCovering α (rel1 α) (rel2 α)
      (↑(Z.image (lowerChart rows α (nuVal rows α ξ))) : Set O) g)
    (under : ∀ z∈Z,g (lowerChart rows α (nuVal rows α ξ) z)<L)
    (targetJ : ∀ z∈Z,expandCover rows α (nuVal rows α ξ) g z∈blockJ rows α ξ) :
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
  have E := expand_geometry (L:=L) hR aa ep (fun z hz=>(ZJ z hz).1) Zpin G
  have m := chart_strictMono (v:=v) hR aa ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have pick (z : O) (hz : z∈Z) : low z∈(↑(Z.image low) : Set O) :=
    Finset.mem_image_of_mem _ hz
  have decomp (z : O) (hz : z∈Z) : p z+r z=z := slot_split (ZJ z hz).1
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
    chart_lower_bound hR aa ep (ZJ _ hz).1
  have row_to_rem (z : O) (hz : z∈Z) : rows 1 (lift (g (low z))) (f z) := by
    rw [clip _ hz,fdef]
    exact residual_from_root hR aa ep (p'd _ hz) (rem_lt kp)
  have fAnchor (z : O) (hz : z∈Z) (d : k∣z) :
      lift (low z)=z ∧ lift (g (low z))=f z ∧ k∣f z := by
    have rz : r z=0 := (rem_eq_zero_iff kp vd (ZJ _ hz).1).mpr d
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
      have right : p x+k≤y := up.trans (pin_le (ZJ _ hy).1)
      have xr := (laws hR).between h left.le right
      have xd := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add (pin_dvd vd) (dvd_refl _)) xr
      exact (px.ne' ((rem_eq_zero_iff kp vd (ZJ _ hx).1).mpr xd)).elim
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
    rcases (ZJ x hx).1.lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (ZJ _ hx).1).mp z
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
    · have b := (nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ).1
      have rt := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).mpr
        ⟨⟨b,le_rfl⟩,(nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ).2.2⟩
      rw [←e,fv]
      exact (laws hR).between (rows2_rows1 hR rt) (targetJ _ hy).1 (targetJ _ hy).2
  have second (x y : O) (hx : x∈Z) (hy : y∈Z) (xy : x<y) (h : rows 2 x y) :
      rows 2 (f x) (f y) := by
    rcases (ZJ x hx).1.lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (ZJ _ hx).1).mp z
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
      exact (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).mpr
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

#print axioms expand_relative_cover
end LogicUnity.CrossRepo.DotWilkenHeight

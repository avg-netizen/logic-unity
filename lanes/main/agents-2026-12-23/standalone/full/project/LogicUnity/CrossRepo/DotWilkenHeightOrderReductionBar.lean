-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightOrderReductionBar; 1244 of 1368 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightBarGeometry
import LogicUnity.CrossRepo.DotWilkenHeightChartRows
import LogicUnity.CrossRepo.DotWilkenHeightEnvelopeUniform
import LogicUnity.CrossRepo.DotWilkenHeightNativeGeometry
import LogicUnity.CrossRepo.DotWilkenHeightNativeNormalize
import LogicUnity.CrossRepo.DotWilkenHeightPalette
import LogicUnity.CrossRepo.DotWilkenHeightPullForward
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement
import LogicUnity.CrossRepo.DotWilkenHeightUpPrep
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmas

/-! # DotWilkenHeightOrderReductionBar

13 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`project_native_cover_bar`, `expand_relative_cover_bar`, `chart_order_reduction_bar`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_le rel1_refl rel2_le_rel1 proper_rel1_dvd admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnSerialCalibration (rows2_rows1)

open RnCarlsonIncompressible

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering IsRhoEmb lemma_2_2_3 lemma_2_4_2_imp_3 lemma_2_4_3_imp_1)

theorem project_native_cover_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ L : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    {X Z : Finset O} (cl : IsRhoClosed α (↑X : Set O))
    (XA : ∀ x∈X,x<L) (H : BelowAgreement rows α (nuVal rows α ξ) L)
    (F : LocallyRigid rows (nuVal rows α ξ) (kappaVal rows α) Z
       (X.image (liftChart rows α (nuVal rows α ξ))))
    (ZJ : ∀ z∈Z,z∈blockJBar rows α ξ)
    {f : O→O} (C : IsCovering rows Z f) (fv : f (nuVal rows α ξ)=nuVal rows α ξ)
    (under : ∀ z∈Z,f z<liftChart rows α (nuVal rows α ξ) L) :
    IsRhoCovering α (rel1 α) (rel2 α) (↑X : Set O)
      (pullRelative rows α (nuVal rows α ξ) f) ∧
    ∀ x∈X,liftChart rows α (nuVal rows α ξ)
      (pullRelative rows α (nuVal rows α ξ) f x)≤f (liftChart rows α (nuVal rows α ξ) x) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let g := pullRelative rows α v f
  let s : O→O := fun x => slot v k (f (lift (rhoPin α x)))
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have m := chart_strictMono (v:=v) hR aa ep
  have put (x : O) (hx : x∈X) : lift x∈Z := F.contain (Finset.mem_image_of_mem _ hx)
  have pp (x : O) (hx : x∈X) : lift (rhoPin α x)∈Z := put _ (rhoPin_mem ap cl hx)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have dv (x : O) (hx : x∈X) : k∣f (lift (rhoPin α x)) := by
    have pins := lift_rhoPin hR (v:=v) (x:=x) aa ep
    have p := pp x hx
    have d : k ∣ lift (rhoPin α x) := by
      change kappaVal rows α ∣ liftChart rows α v (rhoPin α x)
      rw [pins]
      exact pin_dvd vd
    have src := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).mpr ⟨ZJ _ p,d⟩
    have out := C.2.2 _ F.base _ p src
    rw [fv] at out
    exact dvd_of_rowTwo_dvd hR a1 aa ai vd out
  have lv (z : O) (hz : z∈Z) : v≤f z := by
    rcases (bar_left (ZJ z hz)).lt_or_eq with e|e
    · exact (fv ▸ C.1 _ F.base _ hz e).le
    · exact (congrArg f e.symm).trans fv |>.symm.le
  have recov (x : O) (hx : x∈X) : v+k*s x = f (lift (rhoPin α x)) := by
    obtain ⟨n,e⟩ := on_grid kp vd (dv x hx) (lv _ (pp x hx))
    have c := chart_coords (v:=v) (q:=n) (r:=0) kp
    have eq : s x=n := by simpa [s,e,add_zero] using c.1
    rw [eq,←e]
  have ge (x : O) : g x=α*s x+x%α := rfl
  have geLift (x : O) (hx : x∈X) :
      lift (g x) = f (lift (rhoPin α x))+kappaVal rows (x%α) := by
    change liftChart rows α v (g x) = _
    rw [ge,lift_mul_add (Ordinal.mod_lt x ap.ne'),recov _ hx]
  have bound (x : O) (hx : x∈X) : lift (g x)≤f (lift x) := by
    have dv' : ∀ z∈X.image lift, k∣f (pin v k z) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact (lift_rhoPin hR aa ep (v:=v) (x:=t)) ▸ dv t ht
    have R := F.fixedIndex f C dv' _ (Finset.mem_image_of_mem _ hx)
    have rr := (chart_coordinates hR (v:=v) (x:=x) aa ep).2
    have ha := (Ordinal.mod_lt x ap.ne').trans aa
    rw [rr,kIndex_kappaVal hR ha,←lift_rhoPin hR aa ep] at R
    rwa [geLift _ hx]
  have b (x : O) (hx : x∈X) : g x<L :=
    m.lt_iff_lt.mp ((bound _ hx).trans_lt (under _ (put _ hx)))
  have gm : StrictMonoOn g (↑X : Set O) := by
    intro x hx y hy h
    change x∈X at hx
    change y∈X at hy
    have r : x/α≤y/α := by
      by_contra! gt
      have bad := cell_order (v:=0) (s:=x%α) ap (Ordinal.mod_lt y ap.ne') gt
      simp only [zero_add,Ordinal.div_add_mod] at bad
      exact h.not_gt bad
    rcases r.lt_or_eq with r|r
    · have ab : rhoPin α x<rhoPin α y := (mul_lt_mul_iff_right₀ ap).mpr r
      have r' : s x<s y := (grid_mono kp v).lt_iff_lt.mp
        ((recov _ hx).trans_lt ((C.1 _ (pp _ hx) _ (pp _ hy) (m ab)).trans_le (recov _ hy).symm.le))
      rw [ge,ge]
      simpa only [zero_add] using cell_order (v:=0) (s:=y%α) ap (Ordinal.mod_lt x ap.ne') r'
    · have eq : s x=s y := by simp only [s,rhoPin,r]
      have r' : x%α<y%α := by
        apply (add_lt_add_iff_left (α*(y/α))).mp
        rw [←r,Ordinal.div_add_mod,r,Ordinal.div_add_mod]
        exact h
      rw [ge,ge,eq]
      exact (add_lt_add_iff_left _).mpr r'
  have Hg : IsRhoEmb α (↑X : Set O) g := by
    apply lemma_2_4_3_imp_1 ap cl gm
    apply lemma_2_4_2_imp_3 ap cl
    intro x r d ra hr
    obtain ⟨q,rfl⟩ := d
    have c := rhoPin_coords (q:=q) ra
    have c0 := rhoPin_coords (q:=q) ap
    simp only [add_zero,Ordinal.mod_zero] at c0
    have z : (α*q)%α=0 := c0.2
    have p : rhoPin α (α*q)=α*q := c0.1
    dsimp only [g,pullRelative]
    simp only [c.1,c.2,z,p,add_zero,dvd_mul_right, and_self]
  have rootAct (x : O) (hx : x∈X) (d : α∣x) : lift (g x)=f (lift x) := by
    rw [geLift x hx,rhoPin_eq_of_dvd ap d]
    have r : x%α=0 :=
      (RnCarlson2016Part1Sec2.rem_eq_zero_iff_dvd ap).mpr d
    rw [r,kappaVal_zero hR,add_zero]
  have gp (x : O) (hx : x∈X) (px : 0<x) (d : α∣x) : 0<g x := by
    have m0 : v<lift x := (chart_zero rows hR).symm.trans_lt (m px)
    have bnd := C.1 _ F.base _ (put x hx) m0
    rw [fv,←rootAct x hx d] at bnd
    have ve : lift 0=v := chart_zero rows hR
    exact m.lt_iff_lt.mp (ve.trans_lt bnd)
  refine ⟨⟨cl,Hg,?_⟩,bound⟩
  intro x hx y hy
  change x∈X at hx
  change y∈X at hy
  constructor
  · intro r
    rcases (rel1_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy r
      have xp := strict_rel1_pos ap xy r
      have p := C.2.1 _ (put _ hx) _ (put _ hy) ((H.first _ _ xp (XA _ hx) (XA _ hy)).mp r)
      rw [←rootAct x hx xd] at p
      exact (H.first _ _ (gp _ hx xp xd) (b _ hx) (b _ hy)).mpr
        ((laws hR).between p (m.monotone (gm hx hy xy).le) (bound _ hy))
    · subst y
      exact rel1_refl _ _
  · intro r
    rcases (rel2_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy (rel2_le_rel1 r)
      have yd := strict_rel2_target_dvd ap xy r
      have xp := strict_rel1_pos ap xy (rel2_le_rel1 r)
      have p := C.2.2 _ (put _ hx) _ (put _ hy) ((H.second _ _ xp (XA _ hx) (XA _ hy)).mp r)
      rw [←rootAct x hx xd,←rootAct y hy yd] at p
      exact (H.second _ _ (gp _ hx xp xd) (b _ hx) (b _ hy)).mpr p
    · subst y
      exact rel2_refl _ _

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_refl admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016Part1Sec2 (IsRhoCovering)

theorem expand_relative_cover_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ L : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    {Z : Finset O} (Zbase : nuVal rows α ξ∈Z)
    (ZJ : ∀ z∈Z,z∈blockJBar rows α ξ)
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
  have E := expand_geometry (L:=L) hR aa ep (fun z hz=>(bar_left (ZJ z hz))) Zpin G
  have m := chart_strictMono (v:=v) hR aa ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have pick (z : O) (hz : z∈Z) : low z∈(↑(Z.image low) : Set O) :=
    Finset.mem_image_of_mem _ hz
  have decomp (z : O) (hz : z∈Z) : p z+r z=z := slot_split (bar_left (ZJ z hz))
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
    chart_lower_bound hR aa ep (bar_left (ZJ _ hz))
  have row_to_rem (z : O) (hz : z∈Z) : rows 1 (lift (g (low z))) (f z) := by
    rw [clip _ hz,fdef]
    exact residual_from_root hR aa ep (p'd _ hz) (rem_lt kp)
  have fAnchor (z : O) (hz : z∈Z) (d : k∣z) :
      lift (low z)=z ∧ lift (g (low z))=f z ∧ k∣f z := by
    have rz : r z=0 := (rem_eq_zero_iff kp vd (bar_left (ZJ _ hz))).mpr d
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
      have right : p x+k≤y := up.trans (pin_le (bar_left (ZJ _ hy)))
      have xr := (laws hR).between h left.le right
      have xd := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add (pin_dvd vd) (dvd_refl _)) xr
      exact (px.ne' ((rem_eq_zero_iff kp vd (bar_left (ZJ _ hx))).mpr xd)).elim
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
    rcases (bar_left (ZJ x hx)).lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (bar_left (ZJ _ hx))).mp z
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
    rcases (bar_left (ZJ x hx)).lt_or_eq with vx|e
    · rcases eq_zero_or_pos (r x) with z|px
      · have xd := (rem_eq_zero_iff kp vd (bar_left (ZJ _ hx))).mp z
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

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016BasicLemmasDeferred (rows1_imp_rel1)

open RnSerialCalibration (rows2_rows1 rows_le)

open RnRowKComponents (rootK_le rootK_eq_of_rowK rootK_eq_self_iff)

theorem native_grid_cofinal_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    ∀ x<liftChart rows α (nuVal rows α ξ) a, ∃ q,
      x<nuVal rows α ξ+kappaVal rows α*q ∧
      nuVal rows α ξ+kappaVal rows α*q<liftChart rows α (nuVal rows α ξ) a := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let lift := liftChart rows α v
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have lt := (chart_strictMono (v:=v) hR aa ep) ab
  have vl : v<lift a := (chart_zero rows hR).symm.trans_lt
    ((chart_strictMono (v:=v) hR aa ep) pa)
  have ad := native_strict_chart_source hR aa ep ab r vd
  have xj : lift a∈blockJBar rows α ξ := bar_down bJ vl.le lt.le
  have vg := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).mpr
    ⟨xj,chart_dvd hR (zero_lt_one.trans a1) vd ad⟩
  intro x xa
  let X : Finset O := {v,x}
  let Y : Finset O := {lift a}
  have xb : ∀ z∈X,z<lift a := by
    intro z hz
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact vl
    · exact xa
  obtain ⟨f,F,gt,bl⟩ := (rows1_imp_rel1 hR r).2 X Y xb (by simpa [Y] using And.intro le_rfl lt)
  have fv := F.2 v (by simp [X])
  have row := F.1.2.2 v (Finset.mem_union_left _ (by simp [X])) (lift a)
    (Finset.mem_union_right _ (by simp [Y])) vg
  rw [fv] at row
  have dd := dvd_of_rowTwo_dvd hR a1 aa ai vd row
  have lo := gt v (by simp [X]) (lift a) (by simp [Y])
  obtain ⟨q,e⟩ := on_grid kp vd dd lo.le
  exact ⟨q,(gt x (by simp [X]) (lift a) (by simp [Y])).trans_eq e,
    e.symm.trans_lt (bl (lift a) (by simp [Y]))⟩

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid Pull rel1 rel2)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnCarlson2016BasicLemmasDeferred

open RnCarlson2016Part1Sec2 (IsRhoClosed)

theorem native_pull_projects_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b))
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    {side : O → O → Prop} {nativeSide : O → O → Prop}
    (P : ∀ X Y : Finset O, (∀ x∈X,x<liftChart rows α (nuVal rows α ξ) a) →
        (∀ y∈Y,liftChart rows α (nuVal rows α ξ) a≤y ∧ y<liftChart rows α (nuVal rows α ξ) b) →
        ∃ f : O→O, CoversFixed rows X Y f ∧
          (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<liftChart rows α (nuVal rows α ξ) a) ∧
          ∀ y∈Y,nativeSide y (f y))
    (transfer : ∀ y z t, a≤y → y<b → 0<z → z<a →
      (α∣y → liftChart rows α (nuVal rows α ξ) z=t) →
      nativeSide (liftChart rows α (nuVal rows α ξ) y) t → side y z) :
    Pull α (rel1 α) (rel2 α) a b side := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have vz : lift 0=v := chart_zero rows hR
  have va : v<lift a := vz ▸ m pa
  have vl : v<lift b := va.trans (m ab)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have ad : α∣a := native_strict_chart_source hR aa ep ab r vd
  intro X Y xa yb cl
  let T := X∪Y
  have Tb (x : O) (hx : x∈T) : x<b := by
    rcases Finset.mem_union.mp hx with hx|hy
    · exact (xa x hx).trans ab
    · exact (yb x hy).2
  have xaSup : lift (X.sup id)<lift a := m ((Finset.sup_lt_iff pa).mpr xa)
  obtain ⟨q,hq₁,hq₂⟩ := native_grid_cofinal_bar hR aa ep ξμ pa ab bJ r _ xaSup
  let w := v+k*q
  have vc : v≤w := le_self_add
  have wlt : w<lift a := hq₂
  have bcut : lift b=v+k*(b/α)+kappaVal rows (b%α) := rfl
  obtain ⟨Z,F,Zok⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt b ap.ne') vd
    (X:=T.image lift) (by
      intro x hx; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨chart_base_le rows α v z,(m (Tb z hz)).trans_eq bcut⟩) (vl.trans_eq bcut)
  have ZZ (z : O) (hz : z∈Z) : v≤z ∧ z<lift b :=
    ⟨(Zok z hz).1,(Zok z hz).2.trans_eq bcut.symm⟩
  let lo := insert w (Z.filter (· < lift a))
  let hi := Z.filter (lift a ≤ ·)
  have zz : Z ⊆ lo∪hi := by
    intro z hz
    rcases lt_or_ge z (lift a) with zl|zu
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,zu⟩)
  have zw : ∀ z∈lo, z<lift a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ wlt
    · exact (Finset.mem_filter.mp hz).2
  obtain ⟨f,FC,sep,fb,fs⟩ := P lo hi zw
    (fun y hy => ⟨(Finset.mem_filter.mp hy).2,(ZZ y (Finset.mem_filter.mp hy).1).2⟩)
  have ZJ (x : O) (hx : x∈Z) : x∈blockJBar rows α ξ := bar_down bJ (ZZ x hx).1 (ZZ x hx).2.le
  have fc : IsCovering rows Z f := by
    exact ⟨fun x hx y hy => FC.1.1 x (zz hx) y (zz hy),
      fun x hx y hy => FC.1.2.1 x (zz hx) y (zz hy),
      fun x hx y hy => FC.1.2.2 x (zz hx) y (zz hy)⟩
  have fv : f v=v := FC.2 _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨F.base,va⟩))
  have under (z : O) (hz : z∈Z) : f z<lift a := by
    rcases Finset.mem_union.mp (zz hz) with l|u
    · rw [FC.2 z l]; exact zw z l
    · exact fb z u
  obtain ⟨G,gBound⟩ := project_native_cover_bar hR aa ep ξμ cl Tb H F ZJ fc fv
    (fun z hz => (under z hz).trans (m ab))
  let g := pullRelative rows α v f
  have put (z : O) (hz : z∈T) : lift z∈Z := F.contain (Finset.mem_image_of_mem _ hz)
  have lowFix (z : O) (hz : z∈X) : g z=z := by
    have pos : rhoPin α z≤z := le_self_add.trans_eq (rhoPin_split α z)
    have pin_in := put _ (rhoPin_mem ap cl (Finset.mem_union_left _ hz))
    have fix := FC.2 _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨pin_in,m (pos.trans_lt (xa z hz))⟩))
    exact relative_project_fixed hR aa ep fix
  have pinY (y : O) (hy : y∈Y) : a≤rhoPin α y := by
    obtain ⟨q,e⟩ := ad
    exact e ▸ (mul_le_mul_iff_right₀ ap).2 ((Ordinal.mul_le_iff_le_div ap.ne').1
      (e ▸ (yb y hy).1))
  have hiY (y : O) (hy : y∈Y) : lift y∈hi :=
    Finset.mem_filter.mpr ⟨put _ (Finset.mem_union_right _ hy),m.monotone (yb y hy).1⟩
  have gy (y : O) (hy : y∈Y) : g y<a :=
    m.lt_iff_lt.mp ((gBound y (Finset.mem_union_right _ hy)).trans_lt (fb _ (hiY y hy)))
  have boundHi (y : O) (hy : y∈Y) : w<lift (g y) := by
    have py := put _ (rhoPin_mem ap cl (Finset.mem_union_right _ hy))
    have pyH : lift (rhoPin α y) ∈ hi := Finset.mem_filter.mpr ⟨py,m.monotone (pinY y hy)⟩
    have force := sep w (Finset.mem_insert_self _ _) _ pyH
    have exactRoot (z : O) (hz : z∈hi) (d : k∣z) :
        k∣f z := by
      have src := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).2
        ⟨ZJ z (Finset.mem_filter.mp hz).1,d⟩
      have out := fc.2.2 _ F.base _ (Finset.mem_filter.mp hz).1 src
      rw [fv] at out
      exact dvd_of_rowTwo_dvd hR a1 aa ai vd out
    have er := relative_project_root hR aa ep (f:=f) (x:=rhoPin α y)
      (dvd_mul_right _ _) (vc.trans force.le)
      (exactRoot _ pyH (chart_dvd hR ap vd (dvd_mul_right _ _))) vd
    have le : rhoPin α y ≤ y := le_self_add.trans_eq (rhoPin_split α y)
    have gle := G.2.1.1.monotoneOn (rhoPin_mem ap cl (Finset.mem_union_right _ hy))
      (Finset.mem_union_right _ hy) le
    exact force.trans_le (er.symm ▸ m.monotone gle)
  refine ⟨g,⟨G,lowFix⟩,?_,gy,?_⟩
  · intro x hx y hy
    exact m.lt_iff_lt.mp (((m.monotone (Finset.le_sup (f:=id) hx)).trans_lt hq₁).trans (boundHi y hy))
  · intro y hy
    exact transfer y (g y) (f (lift y)) (yb y hy).1 (yb y hy).2
      (m.lt_iff_lt.mp (((m.monotone zero_le).trans_lt hq₁).trans (boundHi y hy))) (gy y hy)
      (fun d => by
        have hj := hiY y hy
        have py := put _ (Finset.mem_union_right _ hy)
        have R := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).2
          ⟨ZJ _ py,chart_dvd hR ap vd d⟩
        have R' := fc.2.2 _ F.base _ py R
        rw [fv] at R'
        exact relative_project_root hR aa ep d
          (vc.trans (sep w (Finset.mem_insert_self _ _) _ hj).le)
          (dvd_of_rowTwo_dvd hR a1 aa ai vd R') vd) (fs _ (hiY y hy))

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one Pull rel1 rel2 grid_mono)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016BasicLemmasDeferred (CoversFixed)

open RnCarlson2016Part1Sec2 (IsRhoClosed lemma_2_2_3_f0 fOp_zero)

theorem relative_pull_expands_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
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
  have fc := expand_relative_cover_bar hR aa ep ξμ Zbase
    (fun z hz=>bar_down bJ (Zbound z hz).1 (Zbound z hz).2.le) Zpin
    (fun z hz=>src _ (Finset.mem_image_of_mem _ hz)) H g0 G'
    under
    (fun z hz=>bar_down bJ (expand_ge_base rows α v g z) ((cut z hz).trans (m ab)).le)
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
      · exact False.elim (native_no_external_second_bar hR aa ep ξμ v1
          (bar_down bJ (va.le.trans (yb y hy).1) (yb y hy).2.le) r)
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

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2 Pull proper_rel1_dvd)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnCarlson2016BasicLemmasDeferred (CoversFixed rows1_imp_rel1)

open RnSerialCalibration (rows_le)

open Alexander313.Carlson (coreBound FirstCondition LinkedCondition)

theorem chart_first_column_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    rel1 α a b ↔ rows 1 (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b) := by
  have L := (chart_strictMono (v:=nuVal rows α ξ) hR aa ep) ab
  constructor
  · intro r
    have P := (DotAnswerCoreWall.rel1_spec.1 r).2
    have P' : nativePull rows (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b) (fun _ _=>True) :=
      relative_pull_expands_bar hR aa ep ξμ pa ab bJ H P (fun _ _ _ _ _ _ _ _ _ _=>trivial)
    exact ((RnCoreConverse313.clauses hR bc _).1).2
      ⟨L.le,(DotWilkenHeightPure.pull_one_first L.le).1 (nativePull_iff.1 P')⟩
  · intro r
    have P := (rows1_imp_rel1 hR r).2
    exact DotAnswerCoreWall.rel1_spec.2 ⟨ab.le,native_pull_projects_bar hR aa ep ξμ pa ab bJ r H
      (fun X Y x y=>by
        obtain ⟨f,h,gt,bd⟩ := P X Y x y
        exact ⟨f,h,gt,bd,fun _ _=>trivial⟩)
      (nativeSide:=fun _ _=>True) (fun _ _ _ _ _ _ _ _ _=>trivial)⟩

theorem chart_linked_column_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    Pull α (rel1 α) (rel2 α) a b (fun y z => rel1 α y b → rel1 α z a) ↔
    nativePull rows (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b)
      (fun y z => rows 1 y (liftChart rows α (nuVal rows α ξ) b) →
        rows 1 z (liftChart rows α (nuVal rows α ξ) a)) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  let low := lowerChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have vl : v<l a := (chart_zero rows hR).symm.trans_lt (m pa)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have dv := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  constructor
  · intro P
    apply relative_pull_expands_bar hR aa ep ξμ pa ab bJ H P (nativeSide:=fun y z=>rows 1 y (l b) → rows 1 z (l a))
    intro y z t u ay yb tp ta exactMap h zrow
    have yd := native_source_dvd_of_reach_lift hR aa ep dv (vl.le.trans ay) yb zrow
    obtain ⟨ez,et⟩ := exactMap yd
    have zz : a≤z := m.le_iff_le.mp (ez ▸ ay)
    have zb : z<b := m.lt_iff_lt.mp (ez ▸ yb)
    have zp := pa.trans_le zz
    have rr := (chart_first_column_bar hR aa ep ξμ zp zb bJ bc H).2 (ez ▸ zrow)
    have rt := (H.first t a tp (ta.trans ab) ab).1 (h rr)
    exact et ▸ rt
  · intro P
    have P0 : nativePull rows (l a) (l b) (fun _ _=>True) := by
      intro X Y x y
      obtain ⟨f,h,sep,bd,_⟩ := P X Y x y
      exact ⟨f,h,sep,bd,fun _ _=>trivial⟩
    have r : rows 1 (l a) (l b) := ((RnCoreConverse313.clauses hR bc _).1).2
      ⟨(m ab).le, (DotWilkenHeightPure.pull_one_first (m ab).le).1 (nativePull_iff.1 P0)⟩
    apply native_pull_projects_bar hR aa ep ξμ pa ab bJ r H (nativeSide:=fun y z=>rows 1 y (l b) → rows 1 z (l a)) P
    intro y z t ay yb zp za exactMap h rr
    have yp := pa.trans_le ay
    have rn := (chart_first_column_bar hR aa ep ξμ yp yb bJ bc H).1 rr
    have yd := proper_rel1_dvd (zero_lt_one.trans a1) yb rr
    rw [←exactMap yd] at h
    exact (H.first z a zp (za.trans ab) ab).2 (h rn)

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound SecondCondition)

open DotAnswerCoreWall (O A admissible_epsilon Up Cof Cover rel1 rel2 native_kappa_gt_one grid_mono)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnCarlson2016Part1Sec2

open RnSerialCalibration (rows2_rows1)

theorem native_up_projects_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    (r : rows 2 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    Up α (rel1 α) (rel2 α) a b := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let p := pin v k
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : lift 0=v := chart_zero rows hR
  have va : v<lift a := ve ▸ m pa
  have aa0 : 0<lift a := (zero_le (a:=v)).trans_lt va
  have r1 := rows2_rows1 hR r
  have rel := (chart_first_column_bar hR aa ep ξμ pa ab bJ bc H).2 r1
  have ad := native_strict_chart_source hR aa ep ab r1 vd
  have aCut : lift a=v+k*(a/α) := by
    change (v+k*(a/α))+kappaVal rows (a%α)=_
    have z := (rem_eq_zero_iff_dvd ap).2 ad
    change a%α=0 at z
    rw [z,kappaVal_zero hR,add_zero]
  have NUp : Up 1 (rows 1) (rows 2) (lift a) (lift b) :=
    (DotWilkenHeightPure.second_pure_iff.1 ((RnCoreConverse313.clauses hR bc _).2.1 r)).2.1
  intro X Y xa ya cx cy xy co u ub
  obtain ⟨D,DX,Db⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt a ap.ne') vd
    (X:=X.image lift) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨chart_base_le rows α v x,m (xa x hx)⟩) va
  let R := Y.image fun y=>kappaVal rows (y%α)
  obtain ⟨W,P⟩ := exists_rigid_palette hR aa (R:=R) (by
    intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    exact kappaVal_strictMono hR (Ordinal.mod_lt y ap.ne') aa) kp
  let tail (g : O→O) := rectangle ((Y.image (lift ∘ g)).image p) W
  have Db' (d : O) (hd : d∈D) : v≤d ∧ d<lift a := Db d hd
  let B : Set (Finset O) := {T | ∃ g : O→O, Cover α (rel1 α) (rel2 α) X Y g ∧
    (∀ y∈Y,g y<a) ∧ T=tail g ∧ (∀ x∈D,∀ t∈T,x<t)}
  have tailsSmall (g : O→O) (ga : ∀ y∈Y,g y<a) :
      ∀ t∈tail g,t<lift a := by
    rw [aCut]
    apply rectangle_lt_grid kp P.small
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have ze := (chart_coordinates hR (v:=v) (x:=g y) aa ep).1
    refine ⟨g y/α,?_,?_⟩
    · apply (Ordinal.lt_mul_iff_div_lt ap.ne').1
      exact (ga y hy).trans_eq ((rhoPin_eq_of_dvd ap ad).symm)
    · change v+k*slot v k (lift (g y))=v+k*(g y/α)
      rw [ze]
  have tailBase (g : O→O) (z : O) (hz : z∈tail g) : v≤z := by
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_rectangle.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact le_self_add.trans le_self_add
  have cofB (w : O) (wlt : w<lift a) : ∃ T∈B,∀ t∈T,w<t := by
    have dSup := (Finset.sup_lt_iff aa0).2 (fun d md=>(Db' d md).2)
    obtain ⟨s,sa,sd,sb⟩ := exists_divisible_chart_separator hR aa ep ab rel (max_lt wlt dSup)
    obtain ⟨g,G,gC⟩ := co s sa
    have htail (t : O) (ht : t∈tail g) : max w (D.sup id)<t := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_rectangle.mp ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      have ps : s≤rhoPin α (g y) := by
        obtain ⟨q,eq⟩ := sd
        exact eq ▸ (mul_le_mul_iff_right₀ ap).2 ((Ordinal.mul_le_iff_le_div ap.ne').1
          (eq ▸ (gC y hy).1.le))
      exact sb.trans_le ((m.monotone ps).trans
        ((lift_rhoPin hR aa ep (v:=v) (x:=g y)).le.trans le_self_add))
    exact ⟨tail g,⟨g,G,fun y hy=>(gC y hy).2,rfl,fun d hd t ht=>
      ((Finset.le_sup (f:=id) hd).trans (le_max_right _ _)).trans_lt (htail t ht)⟩,
      fun t ht=>(le_max_left _ _).trans_lt (htail t ht)⟩
  have nativePalette (T : Finset O) (hT : T∈B) :
      (D∪T).card≤D.card+Y.card*W.card ∧ (∀ t∈T,t<lift a) ∧
        (∀ d∈D,∀ t∈T,d<t) ∧ (∀ z∈D∪T, RnCarlson2016Part1Sec2.rem 1 z∈({0}:Finset O)) ∧
        IsRhoClosed 1 (↑(D∪T):Set O) := by
    obtain ⟨g,G,ga,rfl,sep⟩ := hT
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((rectangle_card _ _).trans (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans Finset.card_image_le))) _),tailsSmall g ga,sep,?_,
      DotWilkenHeightPure.closed_one _⟩
    intro z hz
    simp [RnCarlson2016Part1Sec2.rem]
  obtain ⟨T,hTB,ct⟩ := cofinal_palette_fibre one_pos aa0 cofB nativePalette
  obtain ⟨g,G,ga,eqT,Dsep⟩ := hTB
  have tb := eqT ▸ tailsSmall g ga
  have sep : ∀ d∈D,∀ t∈T,d<t := Dsep
  obtain ⟨f,F,fb⟩ := NUp D T (fun d hd=>(Db' _ hd).2) tb
    (DotWilkenHeightPure.closed_one _) (DotWilkenHeightPure.closed_one _) sep ct (lift u) (m ub)
  let Y' := Y.image g
  let h := pullRelative rows α v f
  have GG : IsRhoClosed α (↑(X∪Y'):Set O) :=
    (cover_image_fix G).symm ▸ lemma_2_9_3 ap G.1
  have Yra (z : O) (hz : z∈Y') : z<a := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact ga y hy
  have tEq : T=rectangle (((Y').image lift).image p) W := by
    rw [eqT]
    change rectangle ((Y.image (lift ∘ g)).image p) W = rectangle (((Y.image g).image lift).image p) W
    simp only [Finset.image_image]
  have Ylv (z : O) (hz : z∈Y'.image lift) : v≤z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact chart_base_le rows α v x
  have Yr (z : O) (hz : z∈Y'.image lift) : rem v k z ∈ R := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have re := (cover_pin_rem ap G (Finset.mem_union_right _ hy)).2
    rw [show rem v k (lift (g y))=kappaVal rows ((g y)%α) from (chart_coordinates hR aa ep).2,re]
    exact Finset.mem_image_of_mem _ hy
  have DC0 := rigid_union_rectangle hR aa ep vd P DX Ylv Yr
  have DC : LocallyRigid rows v k (D∪T) ((X∪Y').image lift) := by
    rw [tEq,Finset.image_union]
    exact DC0
  have zj (z : O) (hz : z∈D∪T) : z∈blockJBar rows α ξ := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact bar_down bJ (Db' z hz).1 ((Db' z hz).2.trans (m ab)).le
    · exact bar_down bJ (tailBase _ _ (eqT ▸ hz)) ((tb z hz).trans (m ab)).le
  obtain ⟨fm,fp,fx⟩ := DotWilkenHeightPure.cover_one.1 F
  have fc : IsCovering rows (D∪T) f :=
    ⟨fm,fun x hx y hy=>(fp x hx y hy).1,fun x hx y hy=>(fp x hx y hy).2⟩
  have under (z : O) (hz : z∈D∪T) : f z<lift b := by
    rcases Finset.mem_union.mp hz with hz|hz
    · rw [fx z hz]
      exact (Db' z hz).2.trans (m ab)
    · exact (fb z hz).2
  have fv := fx v DX.base
  obtain ⟨hcov,hbnd⟩ := project_native_cover_bar hR aa ep ξμ GG
    (fun z hz=> ((Finset.mem_union.mp hz).elim (xa z) (Yra z)).trans ab) H DC zj fc fv under
  have hfix (x : O) (hx : x∈X) : h x=x := by
    apply relative_project_fixed hR aa ep
    have inD := DX.contain (Finset.mem_image_of_mem lift (rhoPin_mem ap cx hx))
    exact fx _ inD
  refine ⟨h ∘ g,rel_cover_trans_fixed G ⟨hcov,hfix⟩,?_⟩
  intro y hy
  have yp : lift (rhoPin α (g y))∈T := by
    rw [tEq,show lift (rhoPin α (g y))=p (lift (g y)) from lift_rhoPin hR aa ep]
    exact mem_rectangle.mpr ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)),0,P.zero_mem,add_zero _⟩
  have divP : k∣lift (rhoPin α (g y)) := chart_dvd hR ap vd (dvd_mul_right _ _)
  have fromBase := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).2
    ⟨zj _ (Finset.mem_union_right _ yp), divP⟩
  have fromBase' := fc.2.2 _ DC.base _ (Finset.mem_union_right _ yp) fromBase
  rw [fv] at fromBase'
  have outDvd := dvd_of_rowTwo_dvd hR a1 aa ai vd fromBase'
  have outV : v≤f (lift (rhoPin α (g y))) :=
    (chart_base_le rows α v u).trans (fb _ yp).1.le
  have rpeq := relative_project_root hR aa ep (f:=f) (x:=rhoPin α (g y))
    (dvd_mul_right _ _) outV outDvd vd
  have py' : rhoPin α (g y) ∈ X∪Y' := rhoPin_mem ap GG
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have y' : g y∈X∪Y' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  have monotone := hcov.2.1.1.monotoneOn py' y'
    (le_self_add.trans_eq (rhoPin_split α (g y)))
  exact ⟨m.lt_iff_lt.mp ((fb _ yp).1.trans_le (rpeq.symm ▸ m.monotone monotone)),
    m.lt_iff_lt.mp ((hbnd _ y').trans_lt (under _ (DC.contain (Finset.mem_image_of_mem _ y'))))⟩

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnCarlson2016BasicLemmas (CofinalCovers SetCoversFixed)

theorem native_grid_limit_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    Order.IsSuccLimit (liftChart rows α (nuVal rows α ξ) a) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have va : v<l a := (chart_zero rows hR).symm.trans_lt ((chart_strictMono hR aa ep) pa)
  refine Order.isSuccLimit_iff_of_orderBot.2 ⟨(zero_le.trans_lt va).ne',?_⟩
  intro x hx
  obtain ⟨q,lo,hi⟩ := native_grid_cofinal_bar hR aa ep ξμ pa ab bJ r x hx.1
  exact (hx.2 lo hi).elim

/-- Carlson's normalization on a cofinal family of covers of one fixed
native template, already expressed in relative-chart grid coordinates.
The small residual palette is uniform, including for arbitrarily many
different cofinal placements of the moving finite block. -/
theorem native_uniform_envelopes_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b))
    {X Y : Finset O} (xa : ∀ x∈X,x<liftChart rows α (nuVal rows α ξ) a)
    (cof : CofinalCovers rows X Y (liftChart rows α (nuVal rows α ξ) a)) :
    ∃ W : Finset O, 0∈W ∧ (∀ w∈W,w<kappaVal rows α) ∧
      ∀ u<liftChart rows α (nuVal rows α ξ) a, ∃ M : Finset O,
        M.card≤Y.card ∧
        (∀ p∈M, u<p ∧ nuVal rows α ξ≤p ∧ p<liftChart rows α (nuVal rows α ξ) a ∧
          kappaVal rows α∣p) ∧
        ∃ f : O→O, IsCovering rows (X∪Y) f ∧ (∀ x∈X,f x=x) ∧
          ∀ y∈Y,f y∈rectangle M W := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have va : v<l a := (chart_zero rows hR).symm.trans_lt (m pa)
  have al := native_grid_limit_bar hR aa ep ξμ pa ab bJ r
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have sap : 0<l a := zero_le.trans_lt va
  have xs : X.sup id<l a := (Finset.sup_lt_iff sap).2 xa
  let B : Set (Finset O) := {Z | (∀ z∈Z, v≤z ∧ z<l a) ∧ SetCoversFixed rows X Y Z}
  have coB (u : O) (ul : u<l a) : ∃ Z∈B,∀ z∈Z,u≤z := by
    obtain ⟨Z,bd,h⟩ := cof (max u v) (max_lt ul va)
    exact ⟨Z,⟨fun z hz=>⟨(le_max_right _ _).trans (bd z hz).1.le,(bd z hz).2⟩,h⟩,
      fun z hz=>(le_max_left _ _).trans (bd z hz).1.le⟩
  have bcard (Z : Finset O) (hZ : Z∈B) : Z.card=Y.card := by
    obtain ⟨f,hf,rfl⟩ := hZ.2
    exact Alexander313.Carlson.card_image_of_mono _ _
      (fun x hx y hy q=>hf.1.1 _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy) q)
  obtain ⟨q,ql,qu⟩ := native_grid_cofinal_bar hR aa ep ξμ pa ab bJ r _ xs
  have qd : k∣v+k*q := dvd_add vd (dvd_mul_right _ _)
  obtain ⟨W,B',_,w0,wk,sub,coB',replace⟩ := lemma_2_3 hR a1 aa ai al qu qd
    (X:=X) (fun x hx=>(Finset.le_sup (f:=id) hx).trans_lt ql) coB bcard
  refine ⟨W,w0,wk,?_⟩
  intro u ul
  obtain ⟨j,jl,ju⟩ := native_grid_cofinal_bar hR aa ep ξμ pa ab bJ r _ (max_lt ul qu)
  let c := v+k*j
  obtain ⟨Z,zB,zlo⟩ := coB' c ju
  let M := baseSet k Z
  have ZB := sub zB
  have pLo (p : O) (hp : p∈M) : c≤p := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    rw [←pin_eq_baseOf kp vd ((ZB.1 z hz).1)]
    exact dvd_le_pin kp vd (dvd_add vd (dvd_mul_right _ _)) le_self_add (zlo z hz)
  have pUpper (p : O) (hp : p∈M) : p<l a := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (baseOf_le k z).trans_lt (ZB.1 z hz).2
  have dV : ∀ p∈M, k∣p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact dvd_mul_right _ _
  refine ⟨M,Finset.card_image_le.trans (bcard Z ZB).le,
    fun p hp=>⟨((le_max_left _ _).trans_lt jl).trans_le (pLo p hp),
      le_self_add.trans (pLo p hp),pUpper p hp,dV p hp⟩,?_⟩
  obtain ⟨f,F,fX,fZ⟩ := replace Z zB
  obtain ⟨g,G,gZ⟩ := ZB.2
  have img : (X∪Y).image g⊆X∪Z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp hx with hx|hy
    · rw [G.2 x hx]
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (gZ ▸ Finset.mem_image_of_mem _ hy)
  refine ⟨f ∘ g,G.1.comp (F.mono_set img),fun x hx=>by simp [G.2 x hx,fX x hx],?_⟩
  intro y hy
  have gz : g y∈Z := gZ ▸ Finset.mem_image_of_mem _ hy
  have qout := fZ _ (Finset.mem_union_right _ gz)
  rcases Finset.mem_union.mp qout with hx|ht
  · have cxy : f (g y)<g y := ((Finset.le_sup (f:=id) hx).trans_lt ql).trans_le
      ((le_max_right _ _).trans (jl.le.trans (zlo _ gz)))
    have bad := F.1 (f (g y)) (Finset.mem_union_left _ hx) (g y) (Finset.mem_union_right _ gz) cxy
    rw [fX _ hx] at bad
    exact False.elim bad.false
  · obtain ⟨p,hp⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hp.2
    exact mem_rectangle.mpr ⟨p,hp.1,w,hw,e⟩

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon Up Cof Cover rel1 rel2 native_kappa_gt_one on_grid grid_mono proper_rel1_dvd)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnCarlson2016Part1Sec2

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1)

theorem relative_up_expands_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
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
  have nr := (chart_first_column_bar hR aa ep ξμ pa ab bJ bc H).1 r1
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
  obtain ⟨q,ql,qu⟩ := native_grid_cofinal_bar hR aa ep ξμ pa ab bJ nr _
    (max_lt ((Finset.sup_lt_iff aa0).2 xa) va)
  let c := v+k*q
  have vc : v<c := (le_max_right _ _).trans_lt ql
  have Xc (x : O) (hx : x∈X) : x<c :=
    ((Finset.le_sup (f:=id) hx).trans (le_max_left _ _)).trans_lt ql
  have Dc (x : O) (hx : x∈D) : x<c := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact vc
    · exact Xc x (Finset.mem_filter.mp hx).1
  obtain ⟨W,w0,wk,norm⟩ := native_uniform_envelopes_bar hR aa ep ξμ pa ab bJ nr xa coN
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
  have J := expand_relative_cover_bar hR aa ep ξμ Z0
    (fun z hz=>bar_down bJ (Zv z hz).1 ((Zv z hz).2.trans (m ab)).le) Zp zbelow
    H g0 G' gu (fun z hz=>bar_down bJ (jv z) (jb z hz).le)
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
    have vv : v≤x := le_of_not_gt (fun h => native_no_external_second_bar hR aa ep ξμ h
      (bar_down bJ (vc.le.trans (Tb M md _ (fy _ hy)).1.le) ((Tb M md _ (fy _ hy)).2.trans (m ab)).le) R)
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

end

section

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_spec rel2_spec rel1_refl rel1_le rel2_le)

open RnCarlsonRow2Recurrence

open RnSerialCalibration (rows_refl rows_le)

open Alexander313.Carlson (coreBound)

theorem chart_second_column_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    rel2 α a b ↔ rows 2 (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  constructor
  · intro r
    obtain ⟨_,up,down⟩ := rel2_spec.1 r
    have dN := (chart_linked_column_bar hR aa ep ξμ pa ab bJ bc H).1 down
    exact (RnCoreConverse313.clauses hR bc _).2.2 (DotWilkenHeightPure.second_pure_iff.2
      ⟨(m ab).le,relative_up_expands_bar hR aa ep ξμ pa ab bJ bc H (DotAnswerCoreWall.rel2_le_rel1 r) up,
        nativePull_iff.1 dN⟩)
  · intro r
    have dN := (DotWilkenHeightPure.second_pure_iff.1 ((RnCoreConverse313.clauses hR bc _).2.1 r)).2.2
    exact rel2_spec.2 ⟨ab.le,native_up_projects_bar hR aa ep ξμ pa ab bJ bc H r,
      (chart_linked_column_bar hR aa ep ξμ pa ab bJ bc H).2 (nativePull_iff.2 dN)⟩

theorem chart_order_reduction_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α) :
    ∀ {a b : O}, 0<a → liftChart rows α (nuVal rows α ξ) b∈blockJBar rows α ξ →
      liftChart rows α (nuVal rows α ξ) b<coreBound →
      (rel1 α a b ↔ rows 1 (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b)) ∧
      (rel2 α a b ↔ rows 2 (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b)) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  suffices T : ∀ b a : O, 0<a → l b∈blockJBar rows α ξ → l b<coreBound →
      (rel1 α a b ↔ rows 1 (l a) (l b)) ∧ (rel2 α a b ↔ rows 2 (l a) (l b)) from
    fun {a b} => T b a
  intro b
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro a pa bJ bc
    rcases lt_trichotomy a b with lt|eq|gt
    · have H : BelowAgreement rows α v b := by
        have step (x y : O) (p : 0<x) (hy : y<b) :=
          ih y hy x p (bar_down bJ (chart_base_le rows α v y) (m hy).le) ((m hy).trans bc)
        exact ⟨fun x y p _ hy=>(step x y p hy).1,fun x y p _ hy=>(step x y p hy).2⟩
      exact ⟨chart_first_column_bar hR aa ep ξμ pa lt bJ bc H,
        chart_second_column_bar hR aa ep ξμ pa lt bJ bc H⟩
    · subst b
      exact ⟨iff_of_true (rel1_refl _ _) (rows_refl hR (by decide) (by decide) _),
        iff_of_true (rel2_refl _ _) (rows_refl hR (by decide) (by decide) _)⟩
    · exact ⟨iff_of_false (fun h=>gt.not_ge (rel1_le h))
        (fun h=>(m gt).not_ge (rows_le hR (by decide) h)),
        iff_of_false (fun h=>gt.not_ge (rel2_le h))
        (fun h=>(m gt).not_ge (rows_le hR (by decide) h))⟩

end

end LogicUnity.CrossRepo.DotWilkenHeight

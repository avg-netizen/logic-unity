-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightGridExclusion; 198 of 215 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightClosedBoundary
import LogicUnity.CrossRepo.DotWilkenHeightPowerLinked
import LogicUnity.CrossRepo.DotWilkenHeightRelativeWitness

/-! # DotWilkenHeightGridExclusion

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`power_wall_no_interior_successor_grid`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le rows_refl)

open RnCarlson2016Part1Sec2 (IsRhoCovering)

theorem power_wall_no_interior_successor_grid {rows : Rows} (hR : presents (·≤2) false rows)
    {α η j : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^η≤muVal rows α)
    (wall : ∀ a, 0<a → a≤α*(j+1) → ¬rel1 α a (α*(j+1)+1))
    (older : ∀ γ : O, (ω:O)^γ < (ω:O)^η → nuWidth rows α ((ω:O)^γ)<kappaVal rows α*(j+1)) :
    ¬rows 2 (nuVal rows α ((ω:O)^η)) (nuVal rows α ((ω:O)^η)+kappaVal rows α*(j+1)) := by
  classical
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let c := α*(j+1)
  let l := liftChart rows α v
  let t := v+k*(j+1)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  have vd := (nuVal_mem_nuSet hR a1 aa ai top).2.1
  have cp : 0<c := mul_pos ap (zero_le.trans_lt (lt_add_one j))
  have ce : l c=t := by
    change liftChart rows α v (α*(j+1))=_
    rw [←add_zero (α*(j+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have sn : l (c+1)=t+1 := by
    change liftChart rows α v (α*(j+1)+1)=_
    rw [lift_mul_add a1,kappaVal_one hR]
  have vt : v<t := (ve.symm.trans_lt (m cp)).trans_eq ce
  intro r
  have tj := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai top).1 r
  have tb := blockJ_subset_blockJBar hR a1 aa ai top tj.1
  have below (x : O) (hx : v≤x) (xt : x≤t) : x∈blockJBar rows α q := bar_down tb hx xt
  have witness : ∃ T : Finset O, 0∈T ∧ c∈T ∧ (∀ z∈T,z≤c) ∧
      RnCarlson2016Part1Sec2.IsRhoClosed α (↑T:Set O) ∧
      ∀ g : O→O, IsRhoCovering α (rel1 α) (rel2 α) (↑T:Set O) g → g 0=0 → c≤g c := by
    by_cases h : l (c+1) ∈ blockJBar rows α q
    · exact relative_wall_has_anchored_witness_general hR aa ep top cp h wall
    · have eqt : t=lhVal α := by
        have nt : ¬q<muVal rows α := by
          intro x
          have ee := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai x
          have tt : t+1<nuVal rows α (q+1) :=
            ((add_lt_add_iff_left t).2 (native_kappa_gt_one hR aa ep)).trans_le
              ((by
                rw [ee]
                gcongr
                exact tj.1.2) : t+k≤nuVal rows α (q+1))
          apply h
          rw [sn]
          unfold blockJBar
          rw [if_pos x]
          exact ⟨vt.le.trans (lt_add_one t).le,tt⟩
        have tbound := (mem_compI_iff_exists_blockJBar hR a1 aa ai).2 ⟨q,top,tb⟩
        by_contra! neq
        have et := tbound.2.lt_of_ne neq
        apply h
        rw [sn]
        unfold blockJBar
        rw [if_neg nt]
        exact ⟨vt.le.trans (lt_add_one t).le,Order.add_one_le_of_lt et⟩
      have noEdge (x y : O) (vx : v<x) (xb : x≤t) (byy : t<y) : ¬rows 1 x y := by
        intro rr
        have bSpec := (kappaVal_spec hR aa).2.1
        have vx' := (nuVal_mem_nuSet hR a1 aa ai top).1.1.trans vx.le
        have hit := (laws hR).between bSpec.1 vx' (xb.trans_eq eqt)
        exact (byy.trans_le (bSpec.2 ((laws hR).trans hit rr))).not_ge eqt.ge
      exact relative_anchored_witness_of_native_cut hR aa ep top cp ce.le tb
        (ce ▸ chart_inverse hR aa ep) noEdge
  obtain ⟨S,S0,Sc,Sbound,Sclosed,hard⟩ := witness
  have vL : v<l (c+1) := vt.trans (ce.symm.trans_lt (m (lt_add_one c)))
  obtain ⟨Z,Zrig,Zz⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt (c+1) ap.ne') vd
    (X:=S.image l) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨chart_base_le ..,m ((Sbound z hz).trans_lt (lt_add_one c))⟩) vL
  have Zle (z : O) (hz : z∈Z) : z≤t := Order.le_of_lt_succ ((Zz z hz).2.trans_eq sn)
  have tZ : t∈Z := ce ▸ Zrig.contain (Finset.mem_image_of_mem _ Sc)
  let Y := Z.erase t
  have Yin (y : O) (hy : y∈Y) := (Finset.mem_erase.mp hy).2
  have Ylt (y : O) (hy : y∈Y) := (Zle y (Yin y hy)).lt_of_ne (Finset.mem_erase.mp hy).1
  obtain ⟨γ,γq,g,G,gv,gIn,gLink⟩ := nu_reflects_to_earlier_power_linked hR aa ep top vt r Y
    (Finset.mem_erase.mpr ⟨vt.ne,Zrig.base⟩) (fun y hy=>⟨(Zz y (Yin y hy)).1,Ylt y hy⟩)
  let p := (ω:O)^γ
  let w := nuVal rows α p
  let d := nuWidth rows α p
  have pμ := γq.trans_le top
  have wd := nuWidth_endpoint hR aa ep pμ
  have dB : v+d<t := (add_lt_add_iff_left v).2 (older γ γq)
  have dd : k∣d := by
    obtain ⟨i,e⟩ := nuWidth_grid hR aa ep pμ
    change kappaVal rows α ∣ nuWidth rows α ((ω:O)^γ)
    rw [e]
    exact dvd_mul_right _ _
  have B (x : O) (hx : x<d) :
      w+x∈blockJBar rows α p ∧ v+x∈blockJBar rows α q := by
    have l : w+x<w+d := (add_lt_add_iff_left _).2 hx
    refine ⟨?_,below _ le_self_add (((add_lt_add_iff_left _).2 hx).trans dB).le⟩
    unfold blockJBar
    rw [if_pos pμ]
    exact ⟨le_self_add,l.trans_eq wd⟩
  let s : O→O := fun z=>v+(z-w)
  have recover (y : O) (hy : y∈Y) : w+(g y-w)=g y ∧ g y-w<d := by
    have Q := gIn y hy
    unfold blockJBar at Q
    rw [if_pos pμ] at Q
    have eq := Ordinal.add_sub_cancel_of_le Q.1
    exact ⟨eq,(add_lt_add_iff_left w).1 (eq.trans_lt (Q.2.trans_eq wd.symm))⟩
  let f : O→O := fun z=> if z=t then v+d else s (g z)
  have ft : f t=v+d := if_pos rfl
  have fy (y : O) (hy : y∈Y) : f y=s (g y) := if_neg (Ylt y hy).ne
  have fv : f v=v := by
    rw [fy _ (Finset.mem_erase.mpr ⟨vt.ne,Zrig.base⟩),gv]
    change v+(w-w)=v
    simp
  have vft : v≤f t := ft.symm ▸ le_self_add
  have belowCap (y : O) (hy : y∈Y) : f y<v+d := by
    rw [fy y hy]
    exact (add_lt_add_iff_left v).2 (recover y hy).2
  have fBound (z : O) (hz : z∈Z) : f z<l c := by
    rw [ce]
    by_cases eq:z=t
    · rwa [eq,ft]
    · exact (belowCap z (Finset.mem_erase.mpr ⟨eq,hz⟩)).trans dB
  have occurs (x y : O) (hx : x∈Y) (hy : y∈Y) (xy : x<y) : g x-w<g y-w :=
    (add_lt_add_iff_left w).1 ((recover x hx).1.trans_lt ((G.1 x hx y hy xy).trans_eq (recover y hy).1.symm))
  have tcov : IsCovering rows Z f := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy xy
      have nx : x≠t := (xy.trans_le (Zle _ hy)).ne
      have xs := Finset.mem_erase.mpr ⟨nx,hx⟩
      by_cases e:y=t
      · rw [e,ft]
        exact belowCap _ xs
      · have ys := Finset.mem_erase.mpr ⟨e,hy⟩
        rw [fy _ xs,fy _ ys]
        exact (add_lt_add_iff_left v).2 (occurs _ _ xs ys xy)
    · intro x hx y hy R
      rcases (rows_le hR (by decide) R).lt_or_eq with xy|rfl
      · have nx : x≠t := (xy.trans_le (Zle _ hy)).ne
        have xs := Finset.mem_erase.mpr ⟨nx,hx⟩
        by_cases e:y=t
        · rw [e] at R ⊢
          have R' := gLink x xs R
          rw [←wd,←(recover x xs).1] at R'
          rw [fy _ xs,ft]
          exact shifted_rowone_to_cap_linked hR aa ep pμ.le top (recover x xs).2
            (nuWidth_limit hR aa ep pμ) B R'
        · have ys := Finset.mem_erase.mpr ⟨e,hy⟩
          rw [fy _ xs,fy _ ys]
          have cmp := (common_offset_rows hR aa ep pμ.le top (occurs _ _ xs ys xy)
            (B _ (recover y ys).2).1 (B _ (recover y ys).2).2).1
          rw [(recover x xs).1,(recover y ys).1] at cmp
          exact cmp.1 (G.2.1 x xs y ys R)
      · exact rows_refl hR (by decide) (by decide) _
    · intro x hx y hy R
      rcases (rows_le hR (by decide) R).lt_or_eq with xy|rfl
      · have nx : x≠t := (xy.trans_le (Zle _ hy)).ne
        have xs := Finset.mem_erase.mpr ⟨nx,hx⟩
        by_cases e:y=t
        · have ex : x=v := by
            by_contra hn
            have xlt := (Zz _ hx).1.lt_of_ne (Ne.symm hn)
            have xd := dvd_of_rowOne_dvd hR a1 aa ai tj.2 (RnSerialCalibration.rows2_rows1 hR (e ▸ R))
            have sh := (expand_root hR aa ep vd xlt.le xd id).1
            change l (lowerChart rows α v x)=x at sh
            have p0 := m.lt_iff_lt.mp (ve.trans_lt (xlt.trans_eq sh.symm))
            have ab := m.lt_iff_lt.mp (sh.trans_lt (xy.trans_eq (e.trans ce.symm)))
            have tb' : liftChart rows α (nuVal rows α q) c∈blockJBar rows α q := by change l c∈_; rw [ce]; exact tb
            have cmp := (chart_order_reduction_bar hR aa ep top p0 tb' (bar_inside_core hR aa ep top tb')).2
            have gg : rel2 α (lowerChart rows α v x) c :=
              cmp.2 (by change rows 2 (l (lowerChart rows α v x)) (l c); rwa [sh,ce,←e])
            exact no_proper_rel2_into_succ_multiple ap ab gg
          rw [ex,e,fv,ft]
          have good : v+d∈blockJ rows α q := ⟨le_self_add,dB.le.trans tj.1.2⟩
          exact (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai top).2 ⟨good,dvd_add vd dd⟩
        · have ys := Finset.mem_erase.mpr ⟨e,hy⟩
          rw [fy _ xs,fy _ ys]
          have cmp := (common_offset_rows hR aa ep pμ.le top (occurs _ _ xs ys xy)
            (B _ (recover y ys).2).1 (B _ (recover y ys).2).2).2
          rw [(recover x xs).1,(recover y ys).1] at cmp
          exact cmp.1 (G.2.2 x xs y ys R)
      · exact rows_refl hR (by decide) (by decide) _
  have H : BelowAgreement rows α v (c+1) := by
    have b (z : O) (zb : z<c+1) := below (l z) (chart_base_le ..)
      ((m.monotone (Order.le_of_lt_succ zb)).trans_eq ce)
    exact ⟨fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).1,
      fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).2⟩
  obtain ⟨Q,Qle⟩ := project_native_cover_bar hR aa ep top Sclosed
    (fun z hz=>(Sbound z hz).trans_lt (lt_add_one c)) H Zrig
    (fun x hx=>below x (Zz _ hx).1 (Zle x hx)) tcov fv
    (fun x hx=>(fBound x hx).trans (m (lt_add_one c)))
  let f' := pullRelative rows α v f
  have r0 : rhoPin α 0=0 := by simp [rhoPin]
  have f0 : f' 0=0 := relative_project_fixed hR aa ep (by rw [r0]; change f (l 0)=l 0; rw [ve]; exact fv)
  have less : f' c<c := m.lt_iff_lt.mp
    ((Qle _ Sc).trans_lt (fBound _ (by change l c∈Z; rwa [ce])))
  exact less.not_ge (hard f' Q f0)

end LogicUnity.CrossRepo.DotWilkenHeight

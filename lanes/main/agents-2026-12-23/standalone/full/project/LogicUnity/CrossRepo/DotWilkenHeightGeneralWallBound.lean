-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightGeneralWallBound; 112 of 127 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightPowerReturn
import LogicUnity.CrossRepo.DotWilkenHeightRelativeWitness
import LogicUnity.CrossRepo.DotWilkenHeightWidthPrep

/-! # DotWilkenHeightGeneralWallBound

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`power_wall_no_extra_cell`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one Cover rel1 rel2)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnCarlson2016Part1Sec2 (IsRhoClosed)

/-- A genuine relative hard wall stops the native row-two component
before the next grid point, provided all earlier power blocks fit under
its lift. The wall may lie at a nonzero residual coordinate. -/
theorem power_wall_no_extra_cell {rows : Rows} (hR : presents (·≤2) false rows)
    {α η c : O} (aa : α<A) (ep : (ω:O)^α=α)
    (top : (ω:O)^η≤muVal rows α) (cp : 0<c)
    (closed : ∀ a,0<a → a≤c → ¬rel1 α a (c+1))
    (width : ∀ γ : O, (ω:O)^γ < (ω:O)^η →
      nuVal rows α ((ω:O)^η)+nuWidth rows α ((ω:O)^γ) ≤
        liftChart rows α (nuVal rows α ((ω:O)^η)) c) :
    ¬ rows 2 (nuVal rows α ((ω:O)^η))
      (nuVal rows α ((ω:O)^η)+kappaVal rows α*(c/α+1)) := by
  classical
  let q := (ω:O)^η
  let k := kappaVal rows α
  let v := nuVal rows α q
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  have vd := (nuVal_mem_nuSet hR a1 aa ai top).2.1
  let t := v+k*(c/α+1)
  have αl : Order.IsSuccLimit α := by
    rw [←ep]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 ap.ne'
  have cs := αl.add_one_lt (Ordinal.mod_lt c ap.ne')
  have cE : α*(c/α)+c%α=c := Ordinal.div_add_mod c α
  have Llt : l (c+1)<t := by
    have e : l (c+1)=v+k*(c/α)+kappaVal rows (c%α+1) := by
      calc
        l (c+1) = l (α*(c/α)+(c%α+1)) := by rw [←add_assoc,cE]
        _ = _ := lift_mul_add cs
    rw [e]
    change v+k*(c/α)+kappaVal rows (c%α+1)<v+k*(c/α+1)
    rw [mul_add_one,←add_assoc]
    exact (add_lt_add_iff_left _).2 (kappaVal_strictMono hR cs aa)
  intro R
  have Tj := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai top).1 R |>.1
  have Tbar := blockJ_subset_blockJBar hR a1 aa ai top Tj
  have inBar (x : O) (hx : v≤x) (xt : x≤t) : x∈blockJBar rows α q := bar_down Tbar hx xt
  have inside : l (c+1)∈blockJBar rows α q := inBar _ (chart_base_le ..) Llt.le
  obtain ⟨S,S0,Sc,Sbound,Sclosed,hard⟩ := relative_wall_has_anchored_witness_general hR aa ep top cp
    inside closed
  have vL : v<l (c+1) := ve ▸ m (cp.trans (lt_add_one c))
  obtain ⟨Z,Zrig,Zz⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt (c+1) ap.ne') vd
    (X:=S.image l) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨chart_base_le ..,m ((Sbound z hz).trans_lt (lt_add_one c))⟩) vL
  have Zlt (z : O) (hz : z∈Z) : z<l (c+1) := (Zz z hz).2
  obtain ⟨γ,γq,g,G,gv,gIn⟩ := nu_reflects_to_earlier_power hR aa ep top (vL.trans Llt)
    R Z Zrig.base (fun z hz=>⟨(Zz z hz).1,(Zlt z hz).trans Llt⟩)
  let w := nuVal rows α ((ω:O)^γ)
  have γμ := γq.trans_le top
  have wB : v+nuWidth rows α ((ω:O)^γ)≤l c := width γ γq
  let s : O→O := fun z => v+(z-w)
  let f : O→O := s ∘ g
  have root : f v=v := by
    change v+(g v-w)=v
    rw [gv]
    change v+(w-w)=v
    rw [Ordinal.sub_self,add_zero]
  have pIn (y : O) (hy : y∈Z.image g) : y∈blockJBar rows α ((ω:O)^γ) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact gIn z hz
  have subE (y : O) (hy : y∈Z.image g) : w+(y-w)=y := Ordinal.add_sub_cancel_of_le (bar_left (pIn y hy))
  have slt (y : O) (hy : y∈Z.image g) : s y<l c := by
    have rr : y∈Set.Ico w (nuVal rows α ((ω:O)^γ+1)) := by
      have Q := pIn y hy
      unfold blockJBar at Q
      rw [if_pos γμ] at Q
      exact Q
    have W := nuWidth_endpoint hR aa ep γμ
    have a : y-w<nuWidth rows α ((ω:O)^γ) :=
      (add_lt_add_iff_left w).1 ((subE _ hy).trans_lt (rr.2.trans_eq W.symm))
    exact ((add_lt_add_iff_left v).2 a).trans_le wB
  have sC : IsCovering rows (Z.image g) s := by
    have neg (x y : O) (hx : x∈Z.image g) (hy : y∈Z.image g) (xy : x<y) : x-w<y-w :=
      (add_lt_add_iff_left w).1 ((subE _ hx).trans_lt (xy.trans_eq (subE _ hy).symm))
    refine ⟨fun x hx y hy xy=>(add_lt_add_iff_left _).2 (neg _ _ hx hy xy),?_,?_⟩
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep γμ.le top (neg _ _ hx hy xy)
          ((subE _ hy).symm ▸ pIn _ hy) (inBar _ le_self_add ((slt _ hy).trans (m (lt_add_one c)) |>.trans Llt).le)).1
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep γμ.le top (neg _ _ hx hy xy)
          ((subE _ hy).symm ▸ pIn _ hy) (inBar _ le_self_add ((slt _ hy).trans (m (lt_add_one c)) |>.trans Llt).le)).2
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
  have C := G.comp sC
  have H : BelowAgreement rows α v (c+1) := by
    have b (z : O) (zb : z<c+1) := inBar (l z) (chart_base_le ..) ((m zb).trans Llt).le
    exact ⟨fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).1,
      fun x y x0 _ yb=>(chart_order_reduction_bar hR aa ep top x0 (b y yb)
      (bar_inside_core hR aa ep top (b y yb))).2⟩
  obtain ⟨K,Kle⟩ := project_native_cover_bar hR aa ep top Sclosed
    (fun z hz=>(Sbound z hz).trans_lt (lt_add_one c)) H Zrig
    (fun x hx=>inBar x (Zz _ hx).1 ((Zlt _ hx).trans Llt).le) C root
    (fun x hx=>(slt _ (Finset.mem_image_of_mem _ hx)).trans (m (lt_add_one c)))
  let f' := pullRelative rows α v f
  have r0 : rhoPin α 0=0 := by simp [rhoPin]
  have g0 : f' 0=0 := relative_project_fixed hR aa ep (by rw [r0]; change f (l 0)=l 0; rw [ve]; exact root)
  have gsmall : f' c<c := m.lt_iff_lt.mp
    ((Kle _ Sc).trans_lt (slt _ (Finset.mem_image_of_mem _ (Zrig.contain (Finset.mem_image_of_mem _ Sc)))))
  exact gsmall.not_ge (hard f' K g0)

end LogicUnity.CrossRepo.DotWilkenHeight

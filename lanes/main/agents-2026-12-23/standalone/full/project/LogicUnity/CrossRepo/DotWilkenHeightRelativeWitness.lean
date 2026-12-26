-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeWitness; 265 of 289 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset
import LogicUnity.CrossRepo.RnCategoricity

/-! # DotWilkenHeightRelativeWitness

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_anchored_witness_of_native_cut`, `relative_wall_has_anchored_witness_general`,
`relative_wall_has_anchored_witness`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering lemma_2_2_3_f0 fOp_zero)

open Alexander313.Carlson (coreBound IsominimalOrdinalSet isominimal_core_iff_lt Str)

private theorem isominimal_native_noshrink {rows : Rows} (hR : presents (·≤2) false rows)
    {U : Finset O} (M : IsominimalOrdinalSet U) {f : O→O} (F : IsCovering rows U f)
    (target : ∀ x∈U,f x<coreBound) : ∀ x∈U,x≤f x := by
  have uCore (x : O) (hx : x∈U) : x<coreBound :=
    (isominimal_core_iff_lt x).1 ⟨U,hx,M⟩
  have agr := RnAllRowCore313.all_row_coreAgreement hR (by decide) (by decide)
  have cov : Str.IsCovering (Str.ofOrdinals U) Alexander313.Carlson.R1 Alexander313.Carlson.R2 f := by
    refine ⟨F.1,?_,?_⟩
    · intro x hx y hy r
      exact (agr 1 (by decide) _ _ (target x hx)
        (target y hy)).1
        (F.2.1 x hx y hy ((agr 1 (by decide) _ _ (uCore x hx) (uCore y hy)).2 r))
    · intro x hx y hy r
      exact (agr 2 (by decide) _ _ (target x hx)
        (target y hy)).1
        (F.2.2 x hx y hy ((agr 2 (by decide) _ _ (uCore x hx) (uCore y hy)).2 r))
  let B := RnCategoricity.carlsonHierarchy
  let P := Str.ofOrdinals U
  have Pat : P.IsPattern := Str.ofOrdinals_isPattern U
  have cid : RnCategoricity.BCovering B P id :=
    ⟨fun _ _ _ _ h=>h,fun _ _ _ _ h=>h,fun _ _ _ _ h=>h⟩
  have covered : RnCategoricity.BCovered B P := ⟨id,cid⟩
  let g := RnCategoricity.bLeast B Pat covered
  have H : Str.IsIso (Str.ofOrdinals U) (Str.ofOrdinals (U.image g)) g :=
    RnCategoricity.bLeast_isIso B Pat covered
  have gid : ∀ x∈U,g x≤x := RnCategoricity.bLeast_le B Pat covered cid
  have eqU := M (U.image g) g H gid
  have gg : ∀ x∈U,g x=x := Alexander313.Carlson.eqOn_of_strictMonoOn_image_eq
    H.2.1 (fun _ _ _ _ h=>h) (by simpa using eqU)
  have gl : ∀ x∈U,g x≤f x := RnCategoricity.bLeast_le B Pat covered cov
  exact fun x hx=>(gg x hx).symm.trans_le (gl x hx)

theorem relative_anchored_witness_of_native_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ c b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pc : 0<c) (mid : liftChart rows α (nuVal rows α ξ) c≤b)
    (bbar : b∈blockJBar rows α ξ)
    (cutLo : lowerChart rows α (nuVal rows α ξ) b=c)
    (noEdge : ∀ x y : O,nuVal rows α ξ<x → x≤b → b<y → ¬rows 1 x y) :
    ∃ T : Finset O, 0∈T ∧ c∈T ∧ (∀ z∈T,z≤c) ∧ IsRhoClosed α (↑T:Set O) ∧
      ∀ g : O→O, IsRhoCovering α (rel1 α) (rel2 α) (↑T:Set O) g →
        g 0=0 → c≤g c := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  let low := lowerChart rows α v
  let p := pin v k
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have va : v<b := (ve.symm.trans_lt (m pc)).trans_le mid
  have bc := bar_inside_core hR aa ep ξμ bbar
  obtain ⟨U,bU,HU⟩ := (isominimal_core_iff_lt b).2 bc
  let Z0 := insert v (U.filter (fun x=>v≤x ∧ x≤b))
  let Z := Z0∪Z0.image p
  let T := Z.image low
  have Zb (z : O) (hz : z∈Z) : v≤z ∧ z≤b := by
    have H (x : O) (hx : x∈Z0) : v≤x ∧ x≤b := by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨le_rfl,va.le⟩
      · exact (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp hz with hz|hz
    · exact H _ hz
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨le_self_add,(pin_le (H _ hx).1).trans (H _ hx).2⟩
  have Zpin (z : O) (hz : z∈Z) : p z∈Z := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have eq : p (p x)=p x := by
        change v+k*slot v k (pin v k x)=v+k*slot v k x
        rw [(pin_coords kp).1]
      rw [eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have Zv : v∈Z := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have Zcut : b∈Z := Finset.mem_union_left _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨bU,va.le,le_rfl⟩))
  have vlo : low v=0 := ve ▸ chart_inverse hR aa ep
  have T0 : 0∈T := vlo ▸ Finset.mem_image_of_mem _ Zv
  have Tc : c∈T := cutLo ▸ Finset.mem_image_of_mem _ Zcut
  have Tle (z : O) (hz : z∈T) : z≤c := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (lower_mono hR aa ep (Zb x hx).1 (Zb x hx).2).trans_eq cutLo
  have closedT : IsRhoClosed α (↑T:Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro z mz
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp mz
    rw [fOp_zero]
    change rhoPin α (low x)∈T
    rw [lower_rhoPin hR aa ep]
    exact Finset.mem_image_of_mem _ (Zpin _ mx)
  refine ⟨T,T0,Tc,Tle,closedT,?_⟩
  intro g G g0
  by_contra! bad
  let f := expandCover rows α v g
  have E := expand_geometry (L:=c+1) hR aa ep (fun z hz=>(Zb z hz).1) Zpin G
  have gBound (z : O) (hz : z∈Z) : g (low z)<c :=
    (G.2.1.1.monotoneOn (Finset.mem_image_of_mem _ hz) Tc (Tle _ (Finset.mem_image_of_mem _ hz))).trans_lt bad
  have fg (z : O) (hz : z∈Z) : f z<b := by
    apply LT.lt.trans_le _ mid
    apply (lower_lift_cut hR aa ep (expand_ge_base rows α v g z)).1
    change low (f z)<c
    rw [show low (f z)=g (low z) from expand_code hR aa ep E hz]
    exact gBound z hz
  have bb : BelowAgreement rows α v (c+1) := by
    have xx (z : O) (hz : z<c+1) : l z∈blockJBar rows α ξ :=
      bar_down bbar (chart_base_le ..) ((m.monotone (Order.le_of_lt_succ hz)).trans mid)
    exact ⟨fun x y q _ yb=>(chart_order_reduction_bar hR aa ep ξμ q (xx y yb)
      (bar_inside_core hR aa ep ξμ (xx y yb))).1,
      fun x y q _ yb=>(chart_order_reduction_bar hR aa ep ξμ q (xx y yb)
      (bar_inside_core hR aa ep ξμ (xx y yb))).2⟩
  have fc := expand_relative_cover_bar hR aa ep ξμ Zv
    (fun z hz=>bar_down bbar (Zb z hz).1 (Zb z hz).2) Zpin
    (fun z hz=>(Tle _ (Finset.mem_image_of_mem _ hz)).trans_lt (lt_add_one c)) bb g0 G
    (fun z hz=>(gBound z hz).trans (lt_add_one c))
    (fun z hz=>bar_down bbar (expand_ge_base rows α v g z) (fg z hz).le)
  have fv : f v=v := by
    apply expand_fixed hR aa ep le_rfl
    have p0 : p v=v := by simp [p,pin,slot]
    change g (low (p v))=low (p v)
    rw [p0,vlo,g0]
  let F : O→O := fun z=>if v≤z ∧ z≤b then f z else z
  have Finside (z : O) (h : v≤z ∧ z≤b) : F z=f z := if_pos h
  have Fearly (z : O) (h : z<v) : F z=z := if_neg fun f=>h.not_ge f.1
  have Flate (z : O) (h : b<z) : F z=z := if_neg fun f=>h.not_ge f.2
  have Fv : F v=v := (Finside v ⟨le_rfl,va.le⟩).trans fv
  have ZU (z : O) (hz : z∈U) (hi : v≤z ∧ z≤b) : z∈Z :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,hi⟩))
  have Fbar (z : O) (hz : z∈U) (hi : v≤z ∧ z≤b) : F z∈blockJBar rows α ξ := by
    rw [Finside _ hi]
    exact bar_down bbar (expand_ge_base rows α v g z) (fg _ (ZU z hz hi)).le
  have blocks (z : O) : z<v ∨ (v≤z ∧ z≤b) ∨ b<z := by
    rcases lt_or_ge z v with h|h
    · exact Or.inl h
    · exact Or.inr ((le_or_gt z b).imp (And.intro h) id)
  have Fcover : IsCovering rows U F := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy xy
      rcases blocks x with xe|xi|xl <;> rcases blocks y with ye|yi|yl
      · rwa [Fearly _ xe,Fearly _ ye]
      · exact (Fearly _ xe).trans_lt (xe.trans_le (bar_left (Fbar y hy yi)))
      · rwa [Fearly _ xe,Flate _ yl]
      · exact False.elim (ye.not_ge (xi.1.trans xy.le))
      · rw [Finside _ xi,Finside _ yi]
        exact fc.1 _ (ZU _ hx xi) _ (ZU _ hy yi) xy
      · rw [Finside _ xi,Flate _ yl]
        exact (fg _ (ZU _ hx xi)).trans yl
      · exact False.elim (ye.not_ge (va.le.trans (xl.le.trans xy.le)))
      · exact False.elim (xl.not_ge (xy.le.trans yi.2))
      · rwa [Flate _ xl,Flate _ yl]
    · intro x hx y hy R
      have xy := rows_le hR (by decide) R
      rcases blocks x with xe|xi|xl <;> rcases blocks y with ye|yi|yl
      · rwa [Fearly _ xe,Fearly _ ye]
      · rw [Fearly _ xe]
        exact (laws hR).trans ((laws hR).between R xe.le yi.1) (bar_rowone hR a1 aa ai ξμ (Fbar y hy yi))
      · rwa [Fearly _ xe,Flate _ yl]
      · exact False.elim (ye.not_ge (xi.1.trans xy))
      · rw [Finside _ xi,Finside _ yi]
        exact fc.2.1 _ (ZU _ hx xi) _ (ZU _ hy yi) R
      · rcases xi.1.lt_or_eq with ex|ex
        · exact False.elim (noEdge x y ex xi.2 yl R)
        · subst x
          rwa [Fv,Flate _ yl]
      · exact False.elim (ye.not_ge (va.le.trans (xl.le.trans xy)))
      · exact False.elim (xl.not_ge (xy.trans yi.2))
      · rwa [Flate _ xl,Flate _ yl]
    · intro x hx y hy R
      have xy := rows_le hR (by decide) R
      rcases blocks x with xe|xi|xl <;> rcases blocks y with ye|yi|yl
      · rwa [Fearly _ xe,Fearly _ ye]
      · exact False.elim (native_no_external_second_bar hR aa ep ξμ xe
          (bar_down bbar yi.1 yi.2) R)
      · rwa [Fearly _ xe,Flate _ yl]
      · exact False.elim (ye.not_ge (xi.1.trans xy))
      · rw [Finside _ xi,Finside _ yi]
        exact fc.2.2 _ (ZU _ hx xi) _ (ZU _ hy yi) R
      · rcases xi.1.lt_or_eq with ex|ex
        · exact False.elim (noEdge x y ex xi.2 yl (rows2_rows1 hR R))
        · subst x
          rwa [Fv,Flate _ yl]
      · exact False.elim (ye.not_ge (va.le.trans (xl.le.trans xy)))
      · exact False.elim (xl.not_ge (xy.trans yi.2))
      · rwa [Flate _ xl,Flate _ yl]
  have isolate : F b<b := (Finside _ ⟨va.le,le_rfl⟩).trans_lt (fg _ Zcut)
  have bounded (x : O) (hx : x∈U) : F x<coreBound := by
    rcases blocks x with early|mid|late
    · exact (Fearly _ early).trans_lt (early.trans (va.trans bc))
    · exact (Finside _ mid).trans_lt ((fg _ (ZU _ hx mid)).trans bc)
    · exact (Flate _ late).trans_lt ((isominimal_core_iff_lt x).1 ⟨U,hx,HU⟩)
  exact isolate.not_ge (isominimal_native_noshrink hR HU Fcover bounded b bU)

theorem relative_wall_has_anchored_witness_general {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ c : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pc : 0<c)
    (inside : liftChart rows α (nuVal rows α ξ) (c+1)∈blockJBar rows α ξ)
    (closed : ∀ a,0<a → a≤c → ¬rel1 α a (c+1)) :
    ∃ T : Finset O, 0∈T ∧ c∈T ∧ (∀ z∈T,z≤c) ∧ IsRhoClosed α (↑T:Set O) ∧
      ∀ g : O→O, IsRhoCovering α (rel1 α) (rel2 α) (↑T:Set O) g →
        g 0=0 → c≤g c := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  let low := lowerChart rows α v
  let p := pin v k
  let γ := c%α
  let b := v+k*(c/α)+lhVal γ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have αl : Order.IsSuccLimit α := by
    rw [←ep]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 ap.ne'
  have γα : γ<α := Ordinal.mod_lt c ap.ne'
  have γS := αl.add_one_lt γα
  have cE : α*(c/α)+γ=c := Ordinal.div_add_mod c α
  have mid : l c≤b := by
    rw [←cE]
    change liftChart rows α v (α*(c/α)+γ)≤v+k*(c/α)+lhVal γ
    rw [lift_mul_add γα]
    exact (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (γα.trans aa))
  have va : v<b := (ve.symm.trans_lt (m pc)).trans_le mid
  have succEq : l (c+1)=b+1 := by
    calc
      l (c+1) = l (α*(c/α)+(γ+1)) := by rw [←add_assoc,cE]
      _ = v+k*(c/α)+kappaVal rows (γ+1) := lift_mul_add γS
      _ = b+1 := by
        rw [kappaVal_succ hR (γS.trans aa),←add_assoc]
  have bbar : b∈blockJBar rows α ξ := bar_down inside va.le ((lt_add_one b).le.trans_eq succEq.symm)
  have bc := bar_inside_core hR aa ep ξμ bbar
  have noEdge (x y : O) (vx : v<x) (xb : x≤b) (byy : b<y) : ¬rows 1 x y := by
    intro e
    have ex := (laws hR).between e (xb.trans_lt ((lt_add_one b).trans_eq succEq.symm)).le
      (succEq.trans_le (Order.add_one_le_of_lt byy))
    have xd := native_source_dvd_of_reach_lift hR aa ep vd vx.le
      (xb.trans_lt ((lt_add_one b).trans_eq succEq.symm)) ex
    have lox := (expand_root hR aa ep vd vx.le xd id).1
    change l (low x)=x at lox
    have code0 := m.lt_iff_lt.mp (ve.trans_lt (vx.trans_eq lox.symm))
    have codeB := Order.le_of_lt_succ ((lower_lift_cut hR aa ep vx.le).2
      (xb.trans_lt ((lt_add_one b).trans_eq succEq.symm)))
    have eq := (chart_order_reduction_bar hR aa ep ξμ code0 inside
      (bar_inside_core hR aa ep ξμ inside)).1
    exact closed _ code0 codeB (eq.2 (by change rows 1 (l (low x)) (l (c+1)); rwa [lox]))
  have lhg : lhVal γ<k := (lt_add_one _).trans_le
    ((kappaVal_succ hR (γS.trans aa)).symm.trans_le (kappaVal_strictMono hR γS aa).le)
  have cutLo : low b=c := by
    have E := chart_coords (v:=v) (q:=c/α) lhg
    change α*slot v k b + kIndex (rem v k b)=c
    rw [E.1,E.2,kIndex_lhVal hR (γα.trans aa),cE]
  exact relative_anchored_witness_of_native_cut hR aa ep ξμ pc mid bbar cutLo noEdge

theorem relative_wall_has_anchored_witness {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ c : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pc : 0<c) (_cd : α∣c)
    (inside : liftChart rows α (nuVal rows α ξ) (c+1)∈blockJBar rows α ξ)
    (closed : ∀ a,0<a → a≤c → ¬rel1 α a (c+1)) :
    ∃ T : Finset O, 0∈T ∧ c∈T ∧ (∀ z∈T,z≤c) ∧ IsRhoClosed α (↑T:Set O) ∧
      ∀ g : O→O, IsRhoCovering α (rel1 α) (rel2 α) (↑T:Set O) g →
        g 0=0 → c≤g c :=
  relative_wall_has_anchored_witness_general hR aa ep ξμ pc inside closed

end LogicUnity.CrossRepo.DotWilkenHeight

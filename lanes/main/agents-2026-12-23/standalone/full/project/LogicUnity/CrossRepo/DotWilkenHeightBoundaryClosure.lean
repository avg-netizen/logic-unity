-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightBoundaryClosure; 150 of 170 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightClosedBoundary
import LogicUnity.CrossRepo.DotWilkenHeightNuUp
import LogicUnity.CrossRepo.DotWilkenHeightTerminalBound

/-! # DotWilkenHeightBoundaryClosure

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nonterminal_chart_no_row_one_exit`, `nonterminal_chart_bounds_relative_component`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_spec rel1_le rel1_refl rel2_le admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_refl rows_le)

open RnCarlson2016BasicLemmasDeferred (rows2_imp_rel2Down)

open Alexander313.Carlson (coreBound)

theorem nonterminal_chart_no_row_one_exit {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α)
    (pa : 0<a) (ha : a≤b)
    (eb : liftChart rows α (nuVal rows α ξ) b=nuVal rows α (ξ+1)) :
    ¬ rel1 α a (b+1) := by
  classical
  let v := nuVal rows α ξ
  let V := nuVal rows α (ξ+1)
  let k := kappaVal rows α
  let L := lh2 rows v
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have m := chart_strictMono (v:=v) hR aa ep
  have va : v<l a := (chart_zero rows hR).symm.trans_lt (m pa)
  have hv := nuVal_mem_nuSet hR a1 aa ai ξμ.le
  have hV := nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt ξμ)
  have Vl := hV.1.2.trans_lt (lhVal_lt_coreBound aa)
  have M := nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ.le
  obtain ⟨q,e⟩ := on_grid kp hv.2.1 M.2.2 M.1
  have Ve : V=L+k := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai ξμ
  have bb : b=α*(q+1) := by
    apply m.injective
    calc
      l b = V := eb
      _ = v+k*(q+1) := Ve.trans (by
        have el : L=v+k*q := e
        rw [el,mul_add_one,add_assoc])
      _ = l (α*(q+1)) := by
        change _=liftChart rows α v (α*(q+1))
        rw [←add_zero (α*(q+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]
  intro r
  have ab : a<b := by
    rcases ha.lt_or_eq with ab|ab
    · exact ab
    · have de : α*q<a := (mul_lt_mul_iff_right₀ ap).2 (lt_add_one q) |>.trans_eq (ab.trans bb).symm
      obtain ⟨d,lo,hi,j,rfl⟩ := rel_strict_mult_cofinal ap (ha.trans_lt (lt_add_one b)) r _ de
      have hi' := hi.trans_eq (ab.trans bb)
      exact False.elim (((mul_lt_mul_iff_right₀ ap).1 lo).not_ge
        (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ ap).1 hi')))
  have al : l a<V := (m ab).trans_eq eb
  have vV : v<V := va.trans al
  have inBar (z : O) (vz : v≤z) (zl : z<V) : z∈blockJBar rows α ξ := by
    unfold blockJBar
    rw [if_pos ξμ]
    exact ⟨vz,zl⟩
  have H : BelowAgreement rows α v (b+1) := by
    have agreed (x y : O) (p : 0<x) (xb : x<b+1) (yb : y<b+1) :
        (rel1 α x y ↔ rows 1 (l x) (l y)) ∧ (rel2 α x y ↔ rows 2 (l x) (l y)) := by
      rcases (Order.le_of_lt_succ yb).lt_or_eq with ylt|ey
      · exact chart_order_reduction_bar hR aa ep ξμ.le p
          (inBar _ (chart_base_le ..) ((m ylt).trans_eq eb)) (((m ylt).trans_eq eb).trans Vl)
      · subst y
        rcases (Order.le_of_lt_succ xb).lt_or_eq with xlt|ex
        · obtain ⟨d,ed,h1,h2⟩ := nonterminal_closed_boundary hR aa ep ξμ p ((m xlt).trans_eq eb)
          have db : d=b := m.injective (ed.trans eb.symm)
          subst d
          rw [show l b=V from eb]
          exact ⟨h1,h2⟩
        · subst x
          exact ⟨iff_of_true (rel1_refl _ _) (rows_refl hR (by decide) (by decide) _),
            iff_of_true (rel2_refl _ _) (rows_refl hR (by decide) (by decide) _)⟩
    exact ⟨fun x y p xp yp=>(agreed x y p xp yp).1,fun x y p xp yp=>(agreed x y p xp yp).2⟩
  have out (x y : O) (xlt : x<v) (ylo : l a≤y) (yh : y<l (b+1)) : ¬rows 2 x y := by
    rcases lt_or_ge y V with le|ge
    · exact native_no_external_second_bar hR aa ep ξμ.le xlt
        (inBar y (va.le.trans ylo) le)
    · exact noRow2Across_lh2_global hR a1 aa ai ξμ.le x (xlt.le.trans M.1) y
        ((lt_add_of_pos_right L kp).trans_le (Ve ▸ ge))
  have P : nativePull rows (l a) (l (b+1)) (fun y z=>k∣y → k∣z) :=
    relative_pull_expands_at_cut hR aa ep ξμ.le pa (ha.trans_lt (lt_add_one b))
      (fun z vz zl=>inBar z vz (zl.trans al)) out H (rel1_spec.1 r).2
      (fun _ _ _ _ _ _ _ _ exactMap _ dy=>(exactMap dy).2.2)
  have N : nativePull rows v V (fun y z=>rows 1 y V → rows 1 z v) := by
    intro X Y XX YY
    let D := insert v Y
    let I := X∪D.filter (· < l a)
    let J := insert V (D.filter (l a ≤ ·))
    have TT (z : O) (hz : z∈D) : v≤z ∧ z<V := by
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact ⟨le_rfl,vV⟩
      · exact YY z h
    have Ix (z : O) (hz : z∈I) : z<l a := by
      rcases Finset.mem_union.mp hz with hx|hy
      · exact (XX z hx).trans va
      · exact (Finset.mem_filter.mp hy).2
    have Varch : V<l (b+1) := (show l b=V from eb).symm.trans_lt (m (lt_add_one b))
    have JY (z : O) (hz : z∈J) : l a≤z ∧ z<l (b+1) := by
      rcases Finset.mem_insert.mp hz with rfl|hy
      · exact ⟨al.le,Varch⟩
      · exact ⟨(Finset.mem_filter.mp hy).2,(TT z (Finset.mem_filter.mp hy).1).2.trans
          (Varch)⟩
    obtain ⟨f,F,sep,fb,sd⟩ := P I J Ix JY
    have g0 := F.2 v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,va⟩))
    have fvJ : V∈J := Finset.mem_insert_self _ _
    have fV : f V<l a := fb V fvJ
    have fD : k∣f V := sd V fvJ hV.2.1
    have vI : v∈I := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,va⟩)
    have vv : v<f V := sep v vI V fvJ
    have p2 : rows 2 v (f V) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ.le).2
      ⟨inBar _ vv.le (fV.trans al),fD⟩
    have IJ (z : O) (hz : z∈X∪Y) : z∈I∪J := by
      rcases Finset.mem_union.mp hz with hx|hy
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · have Dm : z∈D := Finset.mem_insert_of_mem hy
        rcases lt_or_ge z (l a) with lt|ge
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Dm,lt⟩))
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Dm,ge⟩))
    have hf : IsCovering rows (X∪Y) f := F.1.mono_set IJ
    have fX (x : O) (hx : x∈X) : f x=x := F.2 x (Finset.mem_union_left _ hx)
    have fY (y : O) (hy : y∈Y) : v≤f y ∧ f y<f V := by
      have yI := IJ y (Finset.mem_union_right _ hy)
      have nV := (YY y hy).2
      have zlt := F.1.1 y yI V (Finset.mem_union_right _ fvJ) nV
      have mono : StrictMonoOn f (↑(I∪J):Set O) := F.1.1
      have zge := (mono.monotoneOn (show v∈(↑(I∪J):Set O) from Finset.mem_union_left _ vI)
        yI (YY y hy).1)
      rw [g0] at zge
      exact ⟨zge,zlt⟩
    obtain ⟨g,G,gg,gb,gs⟩ := (rows2_imp_rel2Down hR p2).2 X (Y.image f) XX
      (fun z hz=>by obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz; exact fY y hy)
    have fInto : (X∪Y).image f ⊆ X∪Y.image f := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      rcases Finset.mem_union.mp hx with hx|hy
      · rw [fX x hx]
        exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    refine ⟨g ∘ f,⟨hf.comp (G.1.mono_set fInto),fun x hx=>by simp [fX x hx,G.2 x hx]⟩,
      ?_,?_,?_⟩
    · intro x hx y hy
      change x<g (f y)
      exact gg x hx _ (Finset.mem_image_of_mem _ hy)
    · exact fun y hy=>gb _ (Finset.mem_image_of_mem _ hy)
    · intro y hy rr
      exact gs _ (Finset.mem_image_of_mem _ hy) (F.1.2.1 y (IJ y (Finset.mem_union_right _ hy))
        V (Finset.mem_union_right _ fvJ) rr)
  have v₂ : rows 2 v V := ((RnCoreConverse313.clauses hR Vl _).2).2
    (DotWilkenHeightPure.second_pure_iff.2 ⟨vV.le,nu_successor_up hR aa ep ξμ,
      nativePull_iff.1 N⟩)
  exact hV.2.2 _ vV v₂

theorem nonterminal_chart_bounds_relative_component {rows : Rows}
    (hR : presents (·≤2) false rows) {α ξ a b c : O} (aa : α<A)
    (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α) (pa : 0<a)
    (ha : a≤b) (eb : liftChart rows α (nuVal rows α ξ) b=nuVal rows α (ξ+1))
    (r : rel1 α a c) : c≤b := by
  by_contra! big
  exact nonterminal_chart_no_row_one_exit hR aa ep ξμ pa ha eb
    (relative_first_between (ha.trans (lt_add_one b).le) (Order.add_one_le_of_lt big) r)

end LogicUnity.CrossRepo.DotWilkenHeight

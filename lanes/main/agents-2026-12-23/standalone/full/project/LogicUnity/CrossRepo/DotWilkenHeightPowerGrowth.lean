-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPowerGrowth; 175 of 195 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset
import LogicUnity.CrossRepo.DotWilkenHeightNuUp
import LogicUnity.CrossRepo.DotWilkenHeightWidthPrep

/-! # DotWilkenHeightPowerGrowth

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nu_width_strict_power_nonterminal`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_refl)

open RnCarlson2016BasicLemmasDeferred (rows2_imp_rel2Down)

open RnCarlson2016BasicLemmas (SetCoversFixed)

open Alexander313.Carlson (coreBound)

private theorem shifted_rowone_to_cap {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ ζ t d : O} (aa : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal rows α) (ζμ : ζ≤muVal rows α) (td : t<d)
    (lim : Order.IsSuccLimit d)
    (B : ∀ x<d,nuVal rows α ξ+x∈blockJBar rows α ξ ∧ nuVal rows α ζ+x∈blockJBar rows α ζ)
    (r : rows 1 (nuVal rows α ξ+t) (nuVal rows α ξ+d)) :
    rows 1 (nuVal rows α ζ+t) (nuVal rows α ζ+d) := by
  let v := nuVal rows α ξ
  let w := nuVal rows α ζ
  let S := {y : O | ∃ x, t≤x ∧ x<d ∧ y=w+x}
  have ne : S.Nonempty := ⟨w+t,t,le_rfl,td,rfl⟩
  have upper : ∀ y∈S,y≤w+d := by
    rintro _ ⟨x,_,xd,rfl⟩
    exact (add_le_add_iff_left _).2 xd.le
  have bd : BddAbove S := ⟨w+d,upper⟩
  have eq : sSup S=w+d := by
    apply le_antisymm (csSup_le ne upper)
    apply le_of_forall_lt
    intro z zd
    rcases lt_or_ge z w with zw|zw
    · exact (zw.trans_le le_self_add).trans_le (le_csSup bd ⟨t,le_rfl,td,rfl⟩ : w+t≤sSup S)
    · have l : z-w<d := (add_lt_add_iff_left w).1 ((Ordinal.add_sub_cancel_of_le zw).trans_lt zd)
      let x := max t (z-w+1)
      have xd : x<d := max_lt td (lim.add_one_lt l)
      have zx : z<w+x := (Ordinal.add_sub_cancel_of_le zw).symm.trans_lt
        ((add_lt_add_iff_left _).2 ((lt_add_one _).trans_le (le_max_right _ _)))
      exact zx.trans_le (le_csSup bd ⟨x,le_max_left _ _,xd,rfl⟩)
  have rr := RnCarlson2016BasicLemmas.lemma_3_8_2 hR ne bd (by
    rintro _ ⟨x,tx,xd,rfl⟩
    rcases tx.lt_or_eq with l|e
    · exact (common_offset_rows hR aa ep ξμ ζμ l (B x xd).1 (B x xd).2).1.1
        ((laws hR).between r ((add_le_add_iff_left _).2 tx) ((add_le_add_iff_left _).2 xd.le))
    · subst x
      exact rows_refl hR (by decide) (by decide) _)
  rwa [eq] at rr

/-- Carlson Part II Lemma 4.1, nonterminal larger power: the ν-block width
strictly grows with its power exponent, in the actual native rows. -/
theorem nu_width_strict_power_nonterminal {rows : Rows}
    (hR : presents (·≤2) false rows) {α η₁ η₂ : O} (aa : α<A)
    (ep : (ω:O)^α=α) (ee : η₁<η₂) (top : (ω:O)^η₂<muVal rows α) :
    nuWidth rows α ((ω:O)^η₁)<nuWidth rows α ((ω:O)^η₂) := by
  classical
  let p := (ω:O)^η₁
  let q := (ω:O)^η₂
  let v := nuVal rows α q
  let V := nuVal rows α (q+1)
  let d := nuWidth rows α q
  let k := kappaVal rows α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have qp : p<q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ee
  have p0 : 0<p := Ordinal.opow_pos _ Ordinal.omega0_pos
  have qlim : Order.IsSuccLimit q :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (zero_le.trans_lt ee).ne'
  have VEq : v+d=V := nuWidth_endpoint hR aa ep top
  have Dlim := nuWidth_limit hR aa ep top
  obtain ⟨j,Dgrid⟩ := nuWidth_grid hR aa ep top
  have VV := nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt top)
  have Vc := VV.1.2.trans_lt (lhVal_lt_coreBound aa)
  have vV : v<V := (nuVal_lt_nuVal_iff hR a1 aa ai top.le (Order.add_one_le_of_lt top)).2 (lt_add_one _)
  have v0 : 0<v := (zero_lt_one.trans (DotAnswerCoreWall.native_kappa_gt_one hR aa ep)).trans_le
    (nuVal_mem_nuSet hR a1 aa ai top.le).1.1
  by_contra! bad
  have N : nativePull rows v V (fun y z=>rows 1 y V → rows 1 z v) := by
    intro X Y xv yv
    have xs : X.sup id<v := (Finset.sup_lt_iff v0).2 xv
    obtain ⟨σ,σq,xσ⟩ := nu_earlier_above hR aa ep top.le qlim xs
    let τ := σ+p
    have τq : τ<q := Ordinal.isPrincipal_add_omega0_opow η₂ σq qp
    have τμ := τq.trans top
    let u := nuVal rows α τ
    let U := nuVal rows α (τ+1)
    have uU : u<U := (nuVal_lt_nuVal_iff hR a1 aa ai τμ.le (Order.add_one_le_of_lt τμ)).2 (lt_add_one _)
    have Uv : U≤v := (nuVal_le_nuVal_iff hR a1 aa ai (Order.add_one_le_of_lt τq |>.trans top.le) top.le).2
      (Order.add_one_le_of_lt τq)
    have uV : u+d≤U := by
      have le : d≤nuWidth rows α τ := bad.trans_eq (nuWidth_shift hR aa ep p0 τμ).symm
      exact ((add_le_add_iff_left _).2 le).trans_eq (nuWidth_endpoint hR aa ep τμ)
    have xu (x : O) (hx : x∈X) : x<u := ((Finset.le_sup (f:=id) hx).trans_lt xσ).trans_le
      ((nuVal_le_nuVal_iff hR a1 aa ai (σq.trans_le top.le).le τμ.le).2 le_self_add)
    have B (z : O) (zd : z<d) :
        v+z∈blockJBar rows α q ∧ u+z∈blockJBar rows α τ := by
      unfold blockJBar
      rw [if_pos top,if_pos τμ]
      exact ⟨⟨le_self_add,((add_lt_add_iff_left _).2 zd).trans_eq VEq⟩,
        ⟨le_self_add,((add_lt_add_iff_left _).2 zd).trans_le uV⟩⟩
    let s : O→O := fun y=>u+(y-v)
    have diff (y : O) (hy : y∈Y) : y-v<d := (add_lt_add_iff_left v).1
      ((Ordinal.add_sub_cancel_of_le (yv y hy).1).trans_lt ((yv y hy).2.trans_eq VEq.symm))
    have diff_eq (y : O) (hy : y∈Y) : v+(y-v)=y := Ordinal.add_sub_cancel_of_le (yv y hy).1
    have xm (x : O) (hx : x∈Y) (y : O) (hy : y∈Y) (xy : x<y) : x-v<y-v :=
      (add_lt_add_iff_left v).1 ((diff_eq x hx).trans_lt (xy.trans_eq (diff_eq y hy).symm))
    have sC : IsCovering rows Y s := by
      refine ⟨fun x hx y hy lt=>(add_lt_add_iff_left u).2 (xm x hx y hy lt),?_,?_⟩
      · intro x hx y hy rr
        rcases (RnSerialCalibration.rows_le hR (by decide) rr).lt_or_eq with lt|rfl
        · have src := (common_offset_rows hR aa ep top.le τμ.le (xm x hx y hy lt)
            (B _ (diff y hy)).1 (B _ (diff y hy)).2).1
          rw [diff_eq x hx,diff_eq y hy] at src
          exact src.1 rr
        · exact rows_refl hR (by decide) (by decide) _
      · intro x hx y hy rr
        rcases (RnSerialCalibration.rows_le hR (by decide) rr).lt_or_eq with lt|rfl
        · have src := (common_offset_rows hR aa ep top.le τμ.le (xm x hx y hy lt)
            (B _ (diff y hy)).1 (B _ (diff y hy)).2).2
          rw [diff_eq x hx,diff_eq y hy] at src
          exact src.1 rr
        · exact rows_refl hR (by decide) (by decide) _
    have sr (y : O) (hy : y∈Y) (r : rows 1 y V) : rows 1 (s y) (u+d) := by
      rw [←diff_eq y hy,←VEq] at r
      exact shifted_rowone_to_cap hR aa ep top.le τμ.le (diff y hy) Dlim B r
    have slt (y : O) (hy : y∈Y) : s y<u+d := (add_lt_add_iff_left u).2 (diff y hy)
    have fdata : ∃ f : O→O, IsCovering rows Y f ∧
        (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<v) ∧
        ∀ y∈Y,rows 1 y V → rows 1 (f y) v := by
      rcases uV.lt_or_eq with le|eq
      · have Z : u+d∈blockJBar rows α τ := by
          unfold blockJBar
          rw [if_pos τμ]
          exact ⟨le_self_add,le⟩
        have dk : k∣d := by
          change kappaVal rows α ∣ nuWidth rows α ((ω:O)^η₂)
          rw [Dgrid]
          exact dvd_mul_right _ _
        have div : k∣u+d := dvd_add (nuVal_mem_nuSet hR a1 aa ai τμ.le).2.1 dk
        have t2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai τμ.le).2 ⟨Z,div⟩
        obtain ⟨g,⟨G,_⟩,gt,lt,linked⟩ := (rows2_imp_rel2Down hR t2).2 X (Y.image s) xu
          (fun z hz=>by
            obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
            exact ⟨le_self_add,slt y hy⟩)
        refine ⟨g ∘ s,sC.comp (G.mono_set fun _ h=>Finset.mem_union_right _ h),
          fun x hx y hy=>gt x hx _ (Finset.mem_image_of_mem _ hy),
          fun y hy=>(lt _ (Finset.mem_image_of_mem _ hy)).trans (uU.trans_le Uv),?_⟩
        intro y hy rr
        have r1 := linked _ (Finset.mem_image_of_mem _ hy) (sr y hy rr)
        have huu := nuVal_mem_nuSet hR a1 aa ai τμ.le
        have reach := (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai huu.1 huu.2.1 huu.2.2).1
        exact (laws hR).trans r1 ((laws hR).between reach (uU.le.trans Uv)
          (nuVal_mem_nuSet hR a1 aa ai top.le).1.2)
      · refine ⟨s,sC,fun x hx y hy=>(xu x hx).trans_le le_self_add,
          fun y hy=>((slt y hy).trans_eq eq).trans_le Uv,?_⟩
        intro y hy rr
        have r1 := sr y hy rr
        rw [eq] at r1
        have hU := nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt τμ)
        have reach := (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hU.1 hU.2.1 hU.2.2).1
        exact (laws hR).trans r1 ((laws hR).between reach Uv
          (nuVal_mem_nuSet hR a1 aa ai top.le).1.2)
    obtain ⟨f,F,sep,fb,f1⟩ := fdata
    let X' := X.filter fun x=>∃ y∈Y,rows 2 x y
    have X'0 : X'=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx=>by
      obtain ⟨xx,y,hy,r⟩ := Finset.mem_filter.mp hx
      have hy' : y∈blockJBar rows α q := by
        unfold blockJBar
        rw [if_pos top]
        exact yv y hy
      exact native_no_external_second_bar hR aa ep top.le (xv x xx) hy' r
    let Y' := Y.image f
    have C : SetCoversFixed rows X' Y Y' := by
      rw [X'0]
      exact ⟨f,⟨by simpa using F,by simp⟩,rfl⟩
    obtain ⟨h,⟨hc,hx⟩,hm⟩ := RnCarlson2016BasicLemmas.lemma_3_9 hR
      (fun x hx z hz=>by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact sep x hx y hy)
      (fun z hz y hy =>by
        obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hz
        exact (fb y' hy').trans_le (yv y hy).1) C
    have same := Alexander313.Carlson.eqOn_of_strictMonoOn_image_eq
      (fun x hx y hy h=>hc.1 _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy) h)
      F.1 hm
    exact ⟨h,⟨hc,hx⟩,fun x hx y hy=>(sep x hx y hy).trans_eq (same y hy).symm,
      fun y hy=>(same y hy).trans_lt (fb y hy),fun y hy r=>same y hy ▸ f1 y hy r⟩
  have r : rows 2 v V := ((RnCoreConverse313.clauses hR Vc _).2).2
    (DotWilkenHeightPure.second_pure_iff.2 ⟨vV.le,nu_successor_up hR aa ep top,nativePull_iff.1 N⟩)
  exact VV.2.2 _ vV r

end LogicUnity.CrossRepo.DotWilkenHeight

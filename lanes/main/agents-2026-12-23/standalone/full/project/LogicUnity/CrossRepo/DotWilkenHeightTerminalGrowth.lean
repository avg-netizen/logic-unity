-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightTerminalGrowth; 99 of 115 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset
import LogicUnity.CrossRepo.DotWilkenHeightWidthPrep
import LogicUnity.CrossRepo.RnAnswerCoreReduction

/-! # DotWilkenHeightTerminalGrowth

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nu_width_strict_power_terminal`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_refl rows_le)

open RnCarlson2016BasicLemmas (SetCoversFixed)

open Alexander313.Carlson (coreBound)

/-- Terminal case of the native power-width comparison, measured to
the successor of the included native ceiling. -/
theorem nu_width_strict_power_terminal {rows : Rows}
    (hR : presents (·≤2) false rows) {α η₁ η₂ : O} (aa : α<A)
    (ep : (ω:O)^α=α) (ee : η₁<η₂) (top : (ω:O)^η₂=muVal rows α) :
    nuWidth rows α ((ω:O)^η₁)<(lhVal α+1)-nuVal rows α ((ω:O)^η₂) := by
  classical
  let p := (ω:O)^η₁
  let q := (ω:O)^η₂
  let v := nuVal rows α q
  let L := lhVal α
  let d := (L+1)-v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have qp : p<q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ee
  have p0 : 0<p := Ordinal.opow_pos _ Ordinal.omega0_pos
  have qlim : Order.IsSuccLimit q :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (zero_le.trans_lt ee).ne'
  have qm : q=muVal rows α := top
  have hv := nuVal_mem_nuSet hR a1 aa ai qm.le
  have VEq : v+d=L+1 := Ordinal.add_sub_cancel_of_le (hv.1.2.trans (lt_add_one L).le)
  have Lc : L+1<coreBound := by
    have hα1 := RnAnswerCoreReduction.answer_add_lt aa (a1.trans aa)
    have h := kappaVal_lt_coreBound (rows:=rows) hR hα1
    rwa [kappaVal_succ hR hα1] at h
  have v0 : 0<v := (zero_lt_one.trans (DotAnswerCoreWall.native_kappa_gt_one hR aa ep)).trans_le hv.1.1
  by_contra! bad
  have N : nativePull rows v (L+1) (fun _ _=>True) := by
    intro X Y xv yv
    have xs : X.sup id<v := (Finset.sup_lt_iff v0).2 xv
    obtain ⟨σ,σq,xσ⟩ := nu_earlier_above hR aa ep qm.le qlim xs
    let τ := σ+p
    have τq : τ<q := Ordinal.isPrincipal_add_omega0_opow η₂ σq qp
    have τμ := τq.trans_eq qm
    let u := nuVal rows α τ
    let U := nuVal rows α (τ+1)
    have Uv : U≤v := (nuVal_le_nuVal_iff hR a1 aa ai
      (Order.add_one_le_of_lt τμ) qm.le).2 (Order.add_one_le_of_lt τq)
    have uV : u+d≤U := by
      have le : d≤nuWidth rows α τ := bad.trans_eq (nuWidth_shift hR aa ep p0 τμ).symm
      exact ((add_le_add_iff_left _).2 le).trans_eq (nuWidth_endpoint hR aa ep τμ)
    have xu (x : O) (hx : x∈X) : x<u := ((Finset.le_sup (f:=id) hx).trans_lt xσ).trans_le
      ((nuVal_le_nuVal_iff hR a1 aa ai (σq.trans_eq qm).le τμ.le).2 le_self_add)
    have B (z : O) (zd : z<d) :
        v+z∈blockJBar rows α q ∧ u+z∈blockJBar rows α τ := by
      unfold blockJBar
      rw [if_neg (not_lt_of_ge qm.ge),if_pos τμ]
      exact ⟨⟨le_self_add,Order.le_of_lt_succ (((add_lt_add_iff_left _).2 zd).trans_eq VEq)⟩,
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
        rcases (rows_le hR (by decide) rr).lt_or_eq with lt|rfl
        · have src := (common_offset_rows hR aa ep qm.le τμ.le (xm x hx y hy lt)
            (B _ (diff y hy)).1 (B _ (diff y hy)).2).1
          rw [diff_eq x hx,diff_eq y hy] at src
          exact src.1 rr
        · exact rows_refl hR (by decide) (by decide) _
      · intro x hx y hy rr
        rcases (rows_le hR (by decide) rr).lt_or_eq with lt|rfl
        · have src := (common_offset_rows hR aa ep qm.le τμ.le (xm x hx y hy lt)
            (B _ (diff y hy)).1 (B _ (diff y hy)).2).2
          rw [diff_eq x hx,diff_eq y hy] at src
          exact src.1 rr
        · exact rows_refl hR (by decide) (by decide) _
    have sY (y : O) (hy : y∈Y) : s y<v := ((add_lt_add_iff_left u).2 (diff y hy)).trans_le (uV.trans Uv)
    let X' := X.filter fun x=>∃ y∈Y,rows 2 x y
    have X'0 : X'=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx=>by
      obtain ⟨xx,y,hy,r⟩ := Finset.mem_filter.mp hx
      have hy' : y∈blockJBar rows α q := by
        unfold blockJBar
        rw [if_neg (not_lt_of_ge qm.ge)]
        exact ⟨(yv y hy).1,Order.le_of_lt_succ (yv y hy).2⟩
      exact native_no_external_second_bar hR aa ep qm.le (xv x xx) hy' r
    let Y' := Y.image s
    have C : SetCoversFixed rows X' Y Y' := by
      rw [X'0]
      exact ⟨s,⟨by simpa using sC,by simp⟩,rfl⟩
    obtain ⟨h,⟨hc,hx⟩,hm⟩ := RnCarlson2016BasicLemmas.lemma_3_9 hR
      (fun x hx z hz=>by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact (xu x hx).trans_le le_self_add)
      (fun z hz y hy =>by
        obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hz
        exact (sY y' hy').trans_le (yv y hy).1) C
    have same := Alexander313.Carlson.eqOn_of_strictMonoOn_image_eq
      (fun x hx y hy h=>hc.1 _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy) h)
      sC.1 hm
    exact ⟨h,⟨hc,hx⟩,fun x hx y hy=>((xu x hx).trans_le le_self_add).trans_eq (same y hy).symm,
      fun y hy=>(same y hy).trans_lt (sY y hy),fun _ _=>trivial⟩
  have r : rows 1 v (L+1) := ((RnCoreConverse313.clauses hR Lc _).1).2
    ⟨hv.1.2.trans (lt_add_one L).le,
      (DotWilkenHeightPure.pull_one_first (hv.1.2.trans (lt_add_one L).le)).1 (nativePull_iff.1 N)⟩
  exact (lt_add_one L).not_ge ((isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hv.1 hv.2.1 hv.2.2).2 r)

end LogicUnity.CrossRepo.DotWilkenHeight

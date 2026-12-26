-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightWidthPrep; 81 of 99 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag
import LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

/-! # DotWilkenHeightWidthPrep

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nuWidth`, `nuWidth_endpoint`, `nuWidth_shift`, `nu_earlier_above`, `nuWidth_grid`, `nuWidth_limit`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)

open RnCarlsonRow2Recurrence RnKappaRecursion

noncomputable def nuWidth (rows : Rows) (α ξ : O) : O :=
  nuVal rows α (ξ+1)-nuVal rows α ξ

theorem nuWidth_endpoint {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α) :
    nuVal rows α ξ+nuWidth rows α ξ=nuVal rows α (ξ+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  exact Ordinal.add_sub_cancel_of_le ((nuVal_le_nuVal_iff hR a1 aa ai ξμ.le
    (Order.add_one_le_of_lt ξμ)).2 (lt_add_one _).le)

theorem nuWidth_shift {rows : Rows} (hR : presents (·≤2) false rows)
    {α σ η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (p : 0<η) (h : σ+η<muVal rows α) :
    nuWidth rows α (σ+η)=nuWidth rows α η := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have lt : η<muVal rows α := le_add_self.trans_lt h
  have sLt : σ<muVal rows α := le_self_add.trans_lt h
  have mu0 : 0<muVal rows α := p.trans lt
  let δ := η-1
  have e : 1+δ=η := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 p)
  have dμ : δ≤muVal rows α := (le_add_self.trans_eq e).trans lt.le
  have de : δ≤η := le_add_self.trans_eq e
  have deS : δ+1≤η+1 := by
    rw [←Order.succ_eq_add_one,←Order.succ_eq_add_one]
    exact Order.succ_mono de
  have dsμ : δ+1≤muVal rows α := deS.trans (Order.add_one_le_of_lt lt)
  have e0 : η=(0+1)+δ := by simpa only [zero_add] using e.symm
  have e1 : η+1=(0+1)+(δ+1) := by rw [zero_add,←add_assoc,e]
  have es : σ+η=(σ+1)+δ := by rw [add_assoc,e]
  have est : σ+η+1=(σ+1)+(δ+1) := by rw [es,add_assoc]
  have dd : nuVal rows α δ≤nuVal rows α (δ+1) :=
    (nuVal_le_nuVal_iff hR a1 aa ai dμ dsμ).2 (lt_add_one _).le
  have addsub (x : O) : x+nuVal rows α (δ+1)-(x+nuVal rows α δ) =
      nuVal rows α (δ+1)-nuVal rows α δ := by
    let A := nuVal rows α δ
    let B := nuVal rows α (δ+1)
    have Eq : A+(B-A)=B := Ordinal.add_sub_cancel_of_le dd
    change (_+B)-(_+A)=B-A
    calc
      (_+B)-(_+A) = ((x+A)+(B-A))-(x+A) := by rw [add_assoc,Eq]
      _ = B-A := Ordinal.add_sub_cancel _ _
  have eq : nuWidth rows α η=nuVal rows α (δ+1)-nuVal rows α δ := by
    unfold nuWidth
    rw [e1,e0,nuVal_add_succ hR a1 aa ai mu0 dμ,nuVal_add_succ hR a1 aa ai mu0 dsμ]
    exact addsub _
  rw [eq]
  unfold nuWidth
  rw [est,es,nuVal_add_succ hR a1 aa ai sLt dμ,nuVal_add_succ hR a1 aa ai sLt dsμ]
  exact addsub _

theorem nu_earlier_above {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ t : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (lim : Order.IsSuccLimit ξ) (ht : t<nuVal rows α ξ) :
    ∃ σ<ξ,t<nuVal rows α σ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have e := nuVal_isLimit_eq_iSup hR a1 aa ai lim ξμ
  by_contra! no
  exact ht.not_ge (e.trans_le (Ordinal.iSup_le fun x : Set.Iio ξ=>no x.1 x.2))

theorem nuWidth_grid {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α) :
    ∃ q, nuWidth rows α ξ=kappaVal rows α*(q+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have A := nuVal_mem_nuSet hR a1 aa ai ξμ.le
  have L := nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ.le
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨q,e⟩ := on_grid kp A.2.1 L.2.2 L.1
  refine ⟨q,?_⟩
  unfold nuWidth
  rw [nuVal_succ_eq_lh2_add_kappa hR a1 aa ai ξμ,e,add_assoc,←mul_add_one,Ordinal.add_sub_cancel]

theorem nuWidth_limit {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ<muVal rows α) :
    Order.IsSuccLimit (nuWidth rows α ξ) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  obtain ⟨q,e⟩ := nuWidth_grid hR aa ep ξμ
  rw [e]
  have K := (RnCarlsonRecurrence.kappaVal_add_indecomp_iff hR (zero_lt_one.trans a1) aa).2 ai
  obtain ⟨β,e⟩ := RnCarlsonRecurrence.addIndecomp_iff_exists_opow.1 K
  have β0 : β≠0 := by
    intro z
    rw [z,Ordinal.opow_zero] at e
    exact (native_kappa_gt_one hR aa ep).ne e.symm
  rw [e]
  exact Ordinal.isSuccLimit_mul_left (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 β0)
    (zero_le.trans_lt (lt_add_one q))

end LogicUnity.CrossRepo.DotWilkenHeight

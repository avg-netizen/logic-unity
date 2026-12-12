import LogicUnity.CrossRepo.DoubleOmegaAnchorTransfiniteSource

/-! The diagonal source boundary has an exact first admissible source,
the least fixed point of the stage minima. It is a native lower bound
for IV-6, separate from the full all-level ordinal identification. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def twoAnchorStageMinimum (m : O) : O := twoAnchorOrdinalRange m 0

private theorem stage_ranges_antitone (hR : presents (·≤1) true R) :
    Antitone (fun m : O=>Set.range (twoAnchorOrdinalRange m)) := by
  intro j m jm
  induction m using Ordinal.limitRecOn with
  | zero=>
    have eq : j=0 := le_antisymm jm zero_le
    simp [eq]
  | add_one m prev=>
    by_cases eq : j=m+1
    · simp [eq]
    have jM : j≤m := by
      apply Order.le_of_lt_succ
      simpa only [Order.succ_eq_add_one] using lt_of_le_of_ne jm eq
    apply Set.Subset.trans ?_ (prev jM)
    intro a ha
    change a∈Set.range (twoAnchorOrdinalRange (m+1)) at ha
    change a∈Set.range (twoAnchorOrdinalRange m)
    rw [twoAnchorOrdinalRange_add_one,mem_range_deriv (two_anchor_transfinite_source_endpoint hR m).normal] at ha
    exact ⟨a,ha⟩
  | limit m lm prev=>
    by_cases eq : j=m
    · simp [eq]
    intro a h
    exact (range_at_limit_iff lm (fun i _=>(two_anchor_transfinite_source_endpoint hR i).normal)).mp h j
      (lt_of_le_of_ne jm eq)

private theorem stage_min_le (hR : presents (·≤1) true R) {m a : O}
    (H : a∈Set.range (twoAnchorOrdinalRange m)) : twoAnchorStageMinimum m≤a := by
  obtain ⟨i,rfl⟩ := H
  exact (two_anchor_transfinite_source_endpoint hR m).normal.monotone zero_le

theorem isNormal_twoAnchorStageMinimum (hR : presents (·≤1) true R) :
    IsNormal twoAnchorStageMinimum := by
  have mono : Monotone twoAnchorStageMinimum := by
    intro j m jm
    exact stage_min_le hR (stage_ranges_antitone hR jm ⟨0,rfl⟩)
  have above (m : O) : twoAnchorStageMinimum m<twoAnchorStageMinimum (m+1) := by
    let b := twoAnchorStageMinimum (m+1)
    have be : (ω:O)^b=b := (two_anchor_transfinite_source_endpoint hR (m+1)).eps 0
    have fix : twoAnchorOrdinalRange m b=b := by
      have C : b∈Set.range (twoAnchorOrdinalRange (m+1)) := ⟨0,rfl⟩
      rwa [twoAnchorOrdinalRange_add_one,mem_range_deriv
        (two_anchor_transfinite_source_endpoint hR m).normal] at C
    have H := (two_anchor_transfinite_source_endpoint hR m).normal.strictMono (epsilon_pos be)
    change twoAnchorStageMinimum m<twoAnchorOrdinalRange m b at H
    rwa [fix] at H
  have sm : StrictMono twoAnchorStageMinimum := by
    intro j m jm
    exact (above j).trans_le (mono (by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt jm))
  refine (Order.isNormal_iff (f:=twoAnchorStageMinimum)).mpr ⟨sm,?_⟩
  intro m lm a Ha
  have p0 : 0<m := pos_of_ne_zero lm.ne_bot
  letI : Nonempty (Set.Iio m) := ⟨⟨0,p0⟩⟩
  let S : O := ⨆ i : Set.Iio m, twoAnchorStageMinimum i
  have SN : S≤a := Ordinal.iSup_le fun i=>Ha i i.property
  have F (j : Set.Iio m) : twoAnchorOrdinalRange j S=S := by
    have N := (two_anchor_transfinite_source_endpoint hR j).normal
    refine le_antisymm ?_ N.strictMono.le_apply
    change twoAnchorOrdinalRange j (⨆ i : Set.Iio m, twoAnchorStageMinimum i)≤S
    rw [N.map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro k
    have j1 : (j:O)+1<m := by
      rw [←Order.succ_eq_add_one]
      exact lm.isSuccPrelimit.succ_lt j.property
    let l : Set.Iio m := ⟨max k ((j:O)+1),max_lt k.property j1⟩
    have K : (k:O)≤(l:O) := le_max_left _ _
    have JL : (j:O)+1≤(l:O) := le_max_right _ _
    have Rl : twoAnchorStageMinimum l∈Set.range (twoAnchorOrdinalRange ((j:O)+1)) :=
      stage_ranges_antitone hR JL ⟨0,rfl⟩
    have FL : twoAnchorOrdinalRange j (twoAnchorStageMinimum l)=twoAnchorStageMinimum l := by
      rwa [twoAnchorOrdinalRange_add_one,mem_range_deriv N] at Rl
    calc twoAnchorOrdinalRange j (twoAnchorStageMinimum k)
      _≤twoAnchorOrdinalRange j (twoAnchorStageMinimum l) := N.monotone (mono K)
      _=twoAnchorStageMinimum l := FL
      _≤S := Ordinal.le_iSup (fun i : Set.Iio m=>twoAnchorStageMinimum i) l
  have rangeS : S∈Set.range (twoAnchorOrdinalRange m) := by
    rw [twoAnchorOrdinalRange_limit lm,mem_range_derivFamily
      (fun j : Set.Iio m=>(two_anchor_transfinite_source_endpoint hR j).normal)]
    exact F
  exact (stage_min_le hR rangeS).trans SN

noncomputable def twoAnchorDiagonalRange : O→O := deriv twoAnchorStageMinimum

theorem two_anchor_diagonal_range_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopiesOrdinalSource 2 a a) ↔ a∈Set.range twoAnchorDiagonalRange := by
  rw [two_anchor_transfinite_diagonal_iff hR ea,twoAnchorDiagonalRange,
    mem_range_deriv (isNormal_twoAnchorStageMinimum hR)]
  refine ⟨fun H=>le_antisymm (stage_min_le hR H)
    (isNormal_twoAnchorStageMinimum hR).strictMono.le_apply,fun h=>⟨0,h⟩⟩

theorem two_anchor_diagonal_range_epsilon (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^twoAnchorDiagonalRange i=twoAnchorDiagonalRange i := by
  let a := twoAnchorDiagonalRange i
  have fp : twoAnchorStageMinimum a=a := deriv_fp (isNormal_twoAnchorStageMinimum hR) i
  have ep := (two_anchor_transfinite_source_endpoint hR a).eps 0
  change (ω:O)^twoAnchorStageMinimum a=twoAnchorStageMinimum a at ep
  rwa [fp] at ep

noncomputable def twoAnchorDiagonalMinimum : O := nfp twoAnchorStageMinimum 0

theorem twoAnchorDiagonalMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopiesOrdinalSource 2 a a)}
      twoAnchorDiagonalMinimum := by
  let a := twoAnchorDiagonalMinimum
  have N := isNormal_twoAnchorStageMinimum hR
  have F : twoAnchorStageMinimum a=a := nfp_fp N 0
  have e := (two_anchor_transfinite_source_endpoint hR a).eps 0
  change (ω:O)^(twoAnchorStageMinimum a)=twoAnchorStageMinimum a at e
  rw [F] at e
  refine ⟨⟨e,(two_anchor_transfinite_diagonal_iff hR e).mpr ⟨0,F⟩⟩,?_⟩
  rintro b ⟨eb,rb⟩
  exact nfp_le_fp N.monotone zero_le (stage_min_le hR ((two_anchor_transfinite_diagonal_iff hR eb).mp rb))

theorem stage_min_lt_diagonal (hR : presents (·≤1) true R) {m : O}
    (mD : m<twoAnchorDiagonalMinimum) :
    twoAnchorStageMinimum m<twoAnchorDiagonalMinimum := by
  have N := isNormal_twoAnchorStageMinimum hR
  have H := N.strictMono mD
  have F : twoAnchorStageMinimum twoAnchorDiagonalMinimum=twoAnchorDiagonalMinimum := nfp_fp N 0
  rwa [F] at H

theorem twoAnchorDiagonalMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorDiagonalMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have s : a+a<b := principal ab ab
  have mul : a*a=(ω:O)^(a+a) := by rw [opow_add,ep]
  have M : a*a<b := mul ▸ ((isNormal_opow one_lt_omega0).strictMono s).trans_eq eb
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopiesOrdinalSource 2 a a<b := by
    rw [doubleOmegaCopiesOrdinalSource,A2]
    exact principal (principal A A) M
  have lo : a≤doubleOmegaCopiesOrdinalSource 2 a a := by
    rw [doubleOmegaCopiesOrdinalSource,A2]
    exact (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1).le.trans
      (le_self_add.trans le_self_add)
  exact (twoAnchorDiagonalMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.twoAnchorDiagonalMinimum_least
#print axioms LogicUnity.CrossRepo.twoAnchorDiagonalMinimum_le_of_iv6

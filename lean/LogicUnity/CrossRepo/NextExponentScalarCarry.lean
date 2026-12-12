import LogicUnity.CrossRepo.NextExponentScalarChart

/-! Iterate the lower A chart under an arbitrary proper old coefficient
of K_j. The diagonal adds an entire K_2. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem next_second_band_coefficients (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → max q c<a → (R 1 a (nextExponentScalar j q a+doubleOmegaScalar c a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : max q c<a) (ua : u≤a) :
    R 1 a (nextSecondBand j q c u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,nextSecondBand,mul_zero,add_zero]
    exact B₀ ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have F : nextSecondBand j q c (u+1) a=nextSecondBand j q c u a+omegaMultiplePower a 2 := by
      simp only [nextSecondBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact next_second_band_whole hR ji q1 c u hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        ((le_max_right _ _).trans fl.le)) ea (max_lt ca U)
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have lo := nextExponentScalar_low (j:=j) ea (zero_lt_one.trans q1)
    let M := (isNormal_add_right (nextExponentScalar j q a+doubleOmegaScalar c a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H j ju
      exact (ih j ju a ea ca (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans (le_self_add.trans le_self_add)) (M.monotone ju.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le (le_self_add.trans le_self_add))
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xj.le
        ((ih j ju a ea ca (ju.le.trans ua)).mpr (H j ju))

theorem next_inner_anchor_count_carry_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → max q c<x → (R 1 x (nextExponentScalar j q x+doubleOmegaScalar c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max q c<a) :
    R 1 a (nextExponentScalar j q a+doubleOmegaScalar (c+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : nextSecondBand j q c a a=nextExponentScalar j q a+doubleOmegaScalar (c+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [nextSecondBand,W,doubleOmegaScalar,mul_add,mul_one,add_assoc]
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,next_second_band_coefficients hR ji q1 c hf fe B₀ a a ea ca le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

theorem next_inner_anchor_counts (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (nextExponentScalar j q x) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (qa : q<a) (ua : u≤a) :
    R 1 a (nextExponentScalar j q a+doubleOmegaScalar u a) ↔
      a∈Set.range (rangeHierarchy anchorCountCarry f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [rangeHierarchy_zero,doubleOmegaScalar,mul_zero,add_zero]
    exact B ea qa
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchorCountCarry_diagonal hf fe u
    rw [rangeHierarchy_succ]
    exact next_inner_anchor_count_carry_iff hR ji q1 u hu eu
      (fun {x} ex cx=>ih x ex ((le_max_left _ _).trans_lt cx)
        ((le_max_right _ _).trans cx.le)) ea (max_lt qa U)
  | limit u lu ih =>
    rw [epsilon_range_stages_limit anchorCountCarry_diagonal hf lu]
    have alo := nextExponentScalar_low (j:=j) ea (zero_lt_one.trans q1)
    let M := (isNormal_add_right (nextExponentScalar j q a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans
        (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1)))
    constructor
    · intro H v vu
      exact (ih v vu a ea qa (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone vu.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xv.le
        ((ih v vu a ea qa (vu.le.trans ua)).mpr (H v vu))

theorem next_outer_held_carry (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (q1 : 1<q)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (nextExponentScalar j q x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (nextExponentScalar j q a+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal f) := by
  have H := next_inner_anchor_counts hR ji q1 hf fe B a a ea qa le_rfl
  rw [doubleOmegaScalar,doubleOmegaAnchor_mul_source] at H
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  rw [H,heldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply

theorem heldScalarDiagonal_diagonal : DiagonalStep heldScalarDiagonal := by
  constructor
  · intro f _ _
    exact isNormal_deriv _
  · intro f nf fp i
    let a := heldScalarDiagonal f i
    let D (u : O) := rangeHierarchy anchorCountCarry f u 0
    have N : IsNormal D := rangeHierarchy_diag_normal anchorCountCarry_diagonal nf fp
    have F : D a=a := deriv_fp N i
    have pos : 0<D 0 := by
      change 0<rangeHierarchy anchorCountCarry f 0 0
      rwa [rangeHierarchy_zero]
    have ap : 0<a := pos.trans_le (F ▸ N.monotone zero_le)
    have H := (rangeHierarchy_stages anchorCountCarry_diagonal nf fp a).2.2 0 ap 0
    rw [rangeHierarchy_zero] at H
    change f (D a)=D a at H
    rwa [F] at H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.next_outer_held_carry
#print axioms LogicUnity.CrossRepo.heldScalarDiagonal_diagonal

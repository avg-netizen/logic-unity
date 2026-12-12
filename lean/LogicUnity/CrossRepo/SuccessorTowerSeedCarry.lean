import LogicUnity.CrossRepo.SuccessorTowerStackedChart
import LogicUnity.CrossRepo.NextExponentScalarCarry

/-! Calibrate a full K_2 above a held stack. This is the seed
for carrying any finite number of successor levels. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem tower_second_band_coefficients (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → max (max q (SuccessorTowerStack.floor cs)) c<a → (R 1 a ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar c a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : max (max q (SuccessorTowerStack.floor cs)) c<a) (ua : u≤a) :
    R 1 a (towerSecondBand j q cs c u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,towerSecondBand,mul_zero,add_zero]
    exact B₀ ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have F : towerSecondBand j q cs c (u+1) a=towerSecondBand j q cs c u a+omegaMultiplePower a 2 := by
      simp only [towerSecondBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact tower_second_band_whole hR ji qp cs cj ad c u hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        ((le_max_right _ _).trans fl.le)) ea (max_lt ca U)
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have lo : a<nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a :=
      (nextExponentScalar_low (j:=j) ea qp).trans_le le_self_add
    let M := (isNormal_add_right ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar c a)).comp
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

theorem tower_inner_anchor_count_carry_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → max (max q (SuccessorTowerStack.floor cs)) c<x → (R 1 x ((nextExponentScalar j q x+SuccessorTowerStack.eval 0 cs x)+doubleOmegaScalar c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max (max q (SuccessorTowerStack.floor cs)) c<a) :
    R 1 a ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar (c+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : towerSecondBand j q cs c a a=(nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar (c+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [towerSecondBand,W,doubleOmegaScalar,mul_add,mul_one,add_assoc]
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,tower_second_band_coefficients hR ji qp cs cj ad c hf fe B₀ a a ea ca le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

theorem tower_inner_anchor_counts (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → max q (SuccessorTowerStack.floor cs)<x → (R 1 x ((nextExponentScalar j q x+SuccessorTowerStack.eval 0 cs x)) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (qa : max q (SuccessorTowerStack.floor cs)<a) (ua : u≤a) :
    R 1 a ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+doubleOmegaScalar u a) ↔
      a∈Set.range (rangeHierarchy anchorCountCarry f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [rangeHierarchy_zero,doubleOmegaScalar,mul_zero,add_zero]
    exact B ea qa
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchorCountCarry_diagonal hf fe u
    rw [rangeHierarchy_succ]
    exact tower_inner_anchor_count_carry_iff hR ji qp cs cj ad u hu eu
      (fun {x} ex cx=>ih x ex ((le_max_left _ _).trans_lt cx)
        ((le_max_right _ _).trans cx.le)) ea (max_lt qa U)
  | limit u lu ih =>
    rw [epsilon_range_stages_limit anchorCountCarry_diagonal hf lu]
    have alo : a<nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a :=
      (nextExponentScalar_low (j:=j) ea qp).trans_le le_self_add
    let M := (isNormal_add_right ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a))).comp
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

theorem tower_outer_seed_carry (hR : presents (·≤1) true R) {j : ℕ} (ji : 2≤j) {q : O} (qp : 0<q) (cs : List O) (cj : cs.length+2≤j) (ad : TowerFrontAdmits q cs)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → max q (SuccessorTowerStack.floor cs)<x → (R 1 x ((nextExponentScalar j q x+SuccessorTowerStack.eval 0 cs x)) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : max q (SuccessorTowerStack.floor cs)<a) :
    R 1 a ((nextExponentScalar j q a+SuccessorTowerStack.eval 0 cs a)+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal f) := by
  have H := tower_inner_anchor_counts hR ji qp cs cj ad hf fe B a a ea qa le_rfl
  rw [doubleOmegaScalar,doubleOmegaAnchor_mul_source] at H
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  rw [H,heldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.tower_outer_seed_carry

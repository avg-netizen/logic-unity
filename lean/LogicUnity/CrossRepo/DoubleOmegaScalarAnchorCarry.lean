import LogicUnity.CrossRepo.DoubleOmegaScalarSourceChart

/-! Traverse the entire lower double-omega coefficient above an infinite
proper anchor count. At the moving endpoint a, this adds one whole anchor. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem epsilon_range_stages_base {S : (O→O)→O→O}
    (hS : DiagonalStep S) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (u : O) : EpsilonBase (rangeHierarchy S f u) ∧
      ∀ i,(ω:O)^(rangeHierarchy S f u i)=rangeHierarchy S f u i := by
  have H := rangeHierarchy_stages hS hf.normal hf.positive u
  have he (i : O) : (ω:O)^(rangeHierarchy S f u i)=rangeHierarchy S f u i := by
    rcases eq_zero_or_pos u with rfl|up
    · simpa only [rangeHierarchy_zero] using fe i
    · have F := H.2.2 0 up i
      rw [rangeHierarchy_zero] at F
      simpa only [F] using fe (rangeHierarchy S f u i)
  exact ⟨⟨H.1,H.2.1,fun i e=>e ▸ he i⟩,he⟩

theorem epsilon_range_stages_limit {S : (O→O)→O→O}
    (hS : DiagonalStep S) {f : O→O} (hf : EpsilonBase f)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (rangeHierarchy S f u) ↔ ∀ v<u,a∈Set.range (rangeHierarchy S f v) := by
  have H := rangeHierarchy_stages hS hf.normal hf.positive u
  have ub : ¬ BddAbove {z | ∀ v<u,z∈Set.range (rangeHierarchy S f v)} := by
    rintro ⟨b,hb⟩
    let y := rangeHierarchy S f u (Order.succ b)
    have ge : Order.succ b≤y := H.1.strictMono.le_apply
    have mem : y∈{z | ∀ v<u,z∈Set.range (rangeHierarchy S f v)} :=
      fun v vu=>⟨y,H.2.2 v vu (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb mem))
  rw [rangeHierarchy_limit _ _ lim,range_enumOrd ub]
  rfl

theorem scalar_second_band_coefficients (hR : presents (·≤1) true R) {c : O} (cw : ω≤c)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → c<a → (R 1 a (doubleOmegaScalar c a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : c<a) (ua : u≤a) :
    R 1 a (scalarSecondBand c u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,scalarSecondBand,mul_zero,add_zero]
    exact B₀ ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have F : scalarSecondBand c (u+1) a=scalarSecondBand c u a+omegaMultiplePower a 2 := by
      simp only [scalarSecondBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact scalar_second_band_whole hR cw u hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        ((le_max_right _ _).trans fl.le)) ea (max_lt ca U)
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have A : a<doubleOmegaAnchor a :=
      epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    have lo : a<doubleOmegaScalar c a := A.trans_le (by
      simpa only [doubleOmegaScalar,mul_one] using
        mul_le_mul_right (one_lt_omega0.le.trans cw) (doubleOmegaAnchor a))
    let M := (isNormal_add_right (doubleOmegaScalar c a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H j ju
      exact (ih j ju a ea ca (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans le_self_add) (M.monotone ju.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xj.le
        ((ih j ju a ea ca (ju.le.trans ua)).mpr (H j ju))

theorem infinite_anchor_count_carry_iff (hR : presents (·≤1) true R) {c : O} (cw : ω≤c)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → c<x → (R 1 x (doubleOmegaScalar c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : c<a) :
    R 1 a (doubleOmegaScalar (c+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : scalarSecondBand c a a=doubleOmegaScalar (c+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [scalarSecondBand,W,doubleOmegaScalar,mul_add,mul_one]
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,scalar_second_band_coefficients hR cw hf fe B₀ a a ea ca le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.infinite_anchor_count_carry_iff

import LogicUnity.CrossRepo.ThirdDoubleOmegaAnchor

/-! The third-anchor diagonal is a reusable carry, so every
finite anchor count and its first limit has an exact range. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable abbrev anchorBandStages (f : O→O) := rangeHierarchy anchoredDoubleOmegaRange f

theorem anchorBandStages_normal {f : O→O} (hf : EpsilonBase f) (u : O) :
    IsNormal (anchorBandStages f u) :=
  (rangeHierarchy_stages anchoredDoubleOmega_diagonal_step hf.normal hf.positive u).1

theorem anchorBandStages_eps {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i,(ω:O)^(f i)=f i) (u i : O) :
    (ω:O)^(anchorBandStages f u i)=anchorBandStages f u i := by
  rcases eq_zero_or_pos u with rfl|up
  · rw [anchorBandStages,rangeHierarchy_zero]
    exact fe i
  · have H := (rangeHierarchy_stages anchoredDoubleOmega_diagonal_step hf.normal hf.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at H
    change f (anchorBandStages f u i)=anchorBandStages f u i at H
    simpa only [H] using fe (anchorBandStages f u i)

private theorem anchorBandStages_base {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i,(ω:O)^(f i)=f i) (u : O) : EpsilonBase (anchorBandStages f u) :=
  ⟨anchorBandStages_normal hf u,epsilon_pos (anchorBandStages_eps hf fe u 0),
    fun i h=>h ▸ anchorBandStages_eps hf fe u i⟩

private theorem anchor_band_limit_iff {f : O→O} (hf : EpsilonBase f)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (anchorBandStages f u) ↔ ∀ v<u,a∈Set.range (anchorBandStages f v) := by
  have unbd : ¬ BddAbove {z | ∀ v<u,z∈Set.range (anchorBandStages f v)} := by
    rintro ⟨b,hb⟩
    let y := anchorBandStages f u (Order.succ b)
    have ge : Order.succ b≤y := (anchorBandStages_normal hf u).strictMono.le_apply
    have mem : y∈{z | ∀ v<u,z∈Set.range (anchorBandStages f v)} := fun j hj=>
      ⟨y,(rangeHierarchy_stages anchoredDoubleOmega_diagonal_step hf.normal hf.positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb mem))
  rw [anchorBandStages,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ v<u,z∈Set.range (anchorBandStages f v)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

theorem anchor_copies_second_band_coefficients (hR : presents (·≤1) true R) {k : ℕ} (hk : 2≤k)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → (R 1 a (doubleOmegaCopies k a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (anchorCopiesSecondBand k u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,anchorCopiesSecondBand,mul_zero,add_zero]
    exact B₀ ea
  | add_one u ih =>
    have uA : u<a := by
      rw [←Order.succ_eq_add_one] at ua
      exact (Order.lt_succ u).trans_le ua
    have E : anchorCopiesSecondBand k (u+1) a=anchorCopiesSecondBand k u a+omegaMultiplePower a 2 := by
      simp only [anchorCopiesSecondBand,mul_add,mul_one,add_assoc]
    rw [E,anchorBandStages,rangeHierarchy_succ]
    exact anchor_copies_second_band_whole hR hk u (anchorBandStages_base hf fe u) (anchorBandStages_eps hf fe u)
      (fun {x} ex fl=>ih x ex fl.le) ea uA
  | limit u lu ih =>
    rw [anchor_band_limit_iff hf lu]
    have lo : a<doubleOmegaCopies k a := by
      have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
      change a<doubleOmegaAnchor a at A
      have one : (1:O)≤(k:O) := by exact_mod_cast (show 1≤k by omega)
      exact A.trans_le (by simpa only [doubleOmegaCopies,mul_one] using mul_le_mul_right one (doubleOmegaAnchor a))
    let M := (isNormal_add_right (doubleOmegaCopies k a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H j ju
      exact (ih j ju a ea (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans le_self_add) (M.monotone ju.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xj.le
        ((ih j ju a ea (ju.le.trans ua)).mpr (H j ju))

noncomputable def anchorCountCarry (f : O→O) : O→O := deriv (fun u=>anchorBandStages f u 0)

theorem anchorCountCarry_diagonal : DiagonalStep anchorCountCarry := by
  constructor
  · intro f _ _
    exact isNormal_deriv _
  · intro f nf fp i
    let a := anchorCountCarry f i
    let D : O→O := fun u=>anchorBandStages f u 0
    have N : IsNormal D := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step nf fp
    have F : D a=a := deriv_fp N i
    have pos : 0<D 0 := by
      change 0<anchorBandStages f 0 0
      rwa [anchorBandStages,rangeHierarchy_zero]
    have ap : 0<a := pos.trans_le (F ▸ N.monotone zero_le)
    have H := (rangeHierarchy_stages anchoredDoubleOmega_diagonal_step nf fp a).2.2 0 ap 0
    rw [rangeHierarchy_zero] at H
    change f (D a)=D a at H
    rwa [F] at H

theorem anchor_count_carry_iff (hR : presents (·≤1) true R) {k : ℕ} (hk : 2≤k)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → (R 1 x (doubleOmegaCopies k x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies (k+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : anchorCopiesSecondBand k a a=doubleOmegaCopies (k+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [anchorCopiesSecondBand,W,doubleOmegaCopies,Nat.cast_succ,mul_add,mul_one]
  have N : IsNormal (fun u=>anchorBandStages f u 0) :=
    rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,anchor_copies_second_band_coefficients hR hk hf fe B₀ a a ea le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

noncomputable def finiteAnchorCounts : ℕ→O→O
  | 0=>twoAnchorSourcesRange 0
  | n+1=>anchorCountCarry (finiteAnchorCounts n)

theorem finiteAnchorCounts_normal (hR : presents (·≤1) true R) (n : ℕ) :
    IsNormal (finiteAnchorCounts n) := by
  cases n with
  | zero=>exact (two_anchor_sources_endpoint hR 0).normal
  | succ n=>exact isNormal_deriv _

theorem finiteAnchorCounts_eps (hR : presents (·≤1) true R) (n : ℕ) :
    ∀ i, (ω:O)^(finiteAnchorCounts n i)=finiteAnchorCounts n i := by
  induction n with
  | zero=>exact (two_anchor_sources_endpoint hR 0).eps
  | succ n ih=>
    intro i
    have N := finiteAnchorCounts_normal hR n
    have fp := epsilon_pos (ih 0)
    have F := anchorCountCarry_diagonal.2 N fp i
    simpa only [finiteAnchorCounts,F] using ih (anchorCountCarry (finiteAnchorCounts n) i)

theorem finiteAnchorCounts_base (hR : presents (·≤1) true R) (n : ℕ) :
    EpsilonBase (finiteAnchorCounts n) :=
  ⟨finiteAnchorCounts_normal hR n,epsilon_pos (finiteAnchorCounts_eps hR n 0),
    fun i h=>h ▸ finiteAnchorCounts_eps hR n i⟩

theorem finite_anchor_count_iff (hR : presents (·≤1) true R) (n : ℕ) :
    ∀ {a : O}, (ω:O)^a=a →
      (R 1 a (doubleOmegaCopies (n+2) a) ↔ a∈Set.range (finiteAnchorCounts n)) := by
  induction n with
  | zero=>
    intro a ea
    simpa [doubleOmegaCopiesSource,finiteAnchorCounts] using
      (two_anchor_sources_endpoint hR 0).base ea (epsilon_pos ea)
  | succ n prev=>
    intro a ea
    exact anchor_count_carry_iff hR (by omega : 2≤n+2) (finiteAnchorCounts_base hR n)
      (finiteAnchorCounts_eps hR n) (fun e=>prev e) ea

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_anchor_count_iff

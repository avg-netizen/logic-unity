import LogicUnity.CrossRepo.ThirdExponentHeldScalarChart
import LogicUnity.CrossRepo.NextExponentScalarCarry

/-! Iterate the lower A chart with a proper K_2 coefficient held
beneath a later leading exponent. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem third_held_second_band_coefficients (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j) {q : O} (qp : 0<q) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → max q c<a → (R 1 a ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+doubleOmegaScalar c a) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ca : max q c<a) (ua : u≤a) :
    R 1 a (thirdHeldSecondBand j q c u a) ↔ a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,thirdHeldSecondBand,mul_zero,add_zero]
    exact B₀ ea ca
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have F : thirdHeldSecondBand j q c (u+1) a=thirdHeldSecondBand j q c u a+omegaMultiplePower a 2 := by
      simp only [thirdHeldSecondBand,mul_add,mul_one,add_assoc]
    rw [F,anchorBandStages,rangeHierarchy_succ]
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
    exact third_held_second_band_whole hR ji qp c u hu eu
      (fun {x} ex fl=>ih x ex ((le_max_left _ _).trans_lt fl)
        ((le_max_right _ _).trans fl.le)) ea (max_lt ca U)
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have lo : a<multipleSuccessorPower a 2 j+nextExponentScalar 2 q a :=
      (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j).trans_le le_self_add
    let M := (isNormal_add_right ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+doubleOmegaScalar c a)).comp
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

theorem third_held_inner_anchor_count_carry_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j) {q : O} (qp : 0<q) (c : O)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {x : O}, (ω:O)^x=x → max q c<x → (R 1 x ((multipleSuccessorPower x 2 j+nextExponentScalar 2 q x)+doubleOmegaScalar c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max q c<a) :
    R 1 a ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+doubleOmegaScalar (c+1) a) ↔ a∈Set.range (anchorCountCarry f) := by
  have E : thirdHeldSecondBand j q c a a=(multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+doubleOmegaScalar (c+1) a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    simp only [thirdHeldSecondBand,W,doubleOmegaScalar,mul_add,mul_one,add_assoc]
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [←E,third_held_second_band_coefficients hR ji qp c hf fe B₀ a a ea ca le_rfl,
    anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun H=>⟨0,H⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (zero_le : (0:O) ≤ i)).trans_eq e)
    N.strictMono.le_apply

theorem third_held_inner_anchor_counts (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j) {q : O} (qp : 0<q)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x ((multipleSuccessorPower x 2 j+nextExponentScalar 2 q x)) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (qa : q<a) (ua : u≤a) :
    R 1 a ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+doubleOmegaScalar u a) ↔
      a∈Set.range (rangeHierarchy anchorCountCarry f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [rangeHierarchy_zero,doubleOmegaScalar,mul_zero,add_zero]
    exact B ea qa
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base anchorCountCarry_diagonal hf fe u
    rw [rangeHierarchy_succ]
    exact third_held_inner_anchor_count_carry_iff hR ji qp u hu eu
      (fun {x} ex cx=>ih x ex ((le_max_left _ _).trans_lt cx)
        ((le_max_right _ _).trans cx.le)) ea (max_lt qa U)
  | limit u lu ih =>
    rw [epsilon_range_stages_limit anchorCountCarry_diagonal hf lu]
    have alo : a<multipleSuccessorPower a 2 j+nextExponentScalar 2 q a :=
      (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j).trans_le le_self_add
    let M := (isNormal_add_right ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a))).comp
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

theorem third_held_outer_carry (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j) {q : O} (qp : 0<q)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x ((multipleSuccessorPower x 2 j+nextExponentScalar 2 q x)) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a ((multipleSuccessorPower a 2 j+nextExponentScalar 2 q a)+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal f) := by
  have H := third_held_inner_anchor_counts hR ji qp hf fe B a a ea qa le_rfl
  rw [doubleOmegaScalar,doubleOmegaAnchor_mul_source] at H
  have N := rangeHierarchy_diag_normal anchorCountCarry_diagonal hf.normal hf.positive
  rw [H,heldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages anchorCountCarry_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply


theorem third_held_scalar_counts (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 j+multipleSuccessorPower x 2 2) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (multipleSuccessorPower a 2 j+nextExponentScalar 2 (1+u) a) ↔
      a∈Set.range (rangeHierarchy heldScalarDiagonal f u) := by
  have one_lt_at {u l : O} (L : IsSuccLimit l) (U : u<l) : 1+u<l := by
    by_cases W : ω≤u
    · rwa [one_add_of_omega0_le W]
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
      have E : (1:O)+(n:O)=((n+1:ℕ):O) := by exact_mod_cast Nat.add_comm 1 n
      rw [E]
      exact (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_isSuccLimit L)
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [add_zero,rangeHierarchy_zero,nextExponentScalar,mul_one]
    exact base ea
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have Q := one_lt_at (epsilon_is_limit ea) U
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base heldScalarDiagonal_diagonal hf fe u
    rw [←add_assoc,rangeHierarchy_succ]
    have H := third_held_outer_carry hR ji (zero_lt_one.trans_le (show (1:O)≤1+u from le_self_add)) hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤1+u).trans cx.le)) ea Q
    simpa only [nextExponentScalar,mul_add,mul_one,add_assoc] using H
  | limit u lu ih =>
    rw [epsilon_range_stages_limit heldScalarDiagonal_diagonal hf lu,
      one_add_of_omega0_le (omega0_le_of_isSuccLimit lu)]
    have alo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    let M := (isNormal_add_right (multipleSuccessorPower a 2 j)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans
        (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 2)))
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone (one_lt_at lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea (vu.le.trans ua)).mpr (H v vu))

noncomputable def nextHeldScalarDiagonal (f : O→O) : O→O :=
  deriv (fun u=>rangeHierarchy heldScalarDiagonal f u 0)

theorem third_held_scalar_diagonal_iff (hR : presents (·≤1) true R) {j : ℕ} (ji : 3≤j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 j+multipleSuccessorPower x 2 2) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 j+multipleSuccessorPower a 2 3) ↔
      a∈Set.range (nextHeldScalarDiagonal f) := by
  have H := third_held_scalar_counts hR ji hf fe base a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,nextExponentScalar_diagonal,show (2:ℕ)+1=3 by decide] at H
  have N := rangeHierarchy_diag_normal heldScalarDiagonal_diagonal hf.normal hf.positive
  rw [H,nextHeldScalarDiagonal,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (rangeHierarchy_stages heldScalarDiagonal_diagonal hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E) N.strictMono.le_apply

theorem nextHeldScalarDiagonal_eps {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) (i : O) :
    (ω:O)^(nextHeldScalarDiagonal f i)=nextHeldScalarDiagonal f i := by
  let a := nextHeldScalarDiagonal f i
  have N := rangeHierarchy_diag_normal heldScalarDiagonal_diagonal hf.normal hf.positive
  have F : rangeHierarchy heldScalarDiagonal f a 0=a := deriv_fp N i
  simpa only [F] using (epsilon_range_stages_base heldScalarDiagonal_diagonal hf fe a).2 0

theorem nextHeldScalarDiagonal_base {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i) :
    EpsilonBase (nextHeldScalarDiagonal f) :=
  ⟨isNormal_deriv _,epsilon_pos (nextHeldScalarDiagonal_eps hf fe 0),
    fun a e=>e ▸ nextHeldScalarDiagonal_eps hf fe a⟩

theorem nextHeldScalarDiagonal_diagonal : DiagonalStep nextHeldScalarDiagonal := by
  constructor
  · intro f _ _
    exact isNormal_deriv _
  · intro f nf fp i
    let a := nextHeldScalarDiagonal f i
    let D (u : O) := rangeHierarchy heldScalarDiagonal f u 0
    have N : IsNormal D := rangeHierarchy_diag_normal heldScalarDiagonal_diagonal nf fp
    have F : D a=a := deriv_fp N i
    have pos : 0<D 0 := by
      change 0<rangeHierarchy heldScalarDiagonal f 0 0
      rwa [rangeHierarchy_zero]
    have ap : 0<a := pos.trans_le (F ▸ N.monotone zero_le)
    have H := (rangeHierarchy_stages heldScalarDiagonal_diagonal nf fp a).2.2 0 ap 0
    rw [rangeHierarchy_zero] at H
    change f (D a)=D a at H
    rwa [F] at H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.third_held_scalar_diagonal_iff
#print axioms LogicUnity.CrossRepo.nextHeldScalarDiagonal_diagonal
